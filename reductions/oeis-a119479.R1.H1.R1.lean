import OMAReductions.R_oeis_a119479_R1

/-!
# Consecutive integers with twice a prime number of divisors

A run of four includes two even integers two apart. Ruling out that pair
gives the upper bound. For the lower bound, the triples in OEIS A306879
settle the first two primes, 5 and 7, by direct prime factorizations.
This leaves the existence of a triple for each prime greater than 7.

Triple starts from https://oeis.org/A306879.
-/

namespace OMA.R_oeis_a119479_R1_H1_R1

open OMA.S_oeis_a119479

/-- Attainability for the remaining primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 < p → 3 ∈ runs (2 * p)

/-- Two even integers two apart cannot both have exactly 2p divisors. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, Even n →
    n.divisors.card = 2 * p → (n + 2).divisors.card ≠ 2 * p

lemma countPrimePowerTimesPrime {q r : ℕ} (k : ℕ) (hq : q.Prime) (hr : r.Prime)
    (hne : q ≠ r) : (q ^ k * r).divisors.card = (k + 1) * 2 := by
  have hcop := ((Nat.coprime_primes hq hr).mpr hne).pow_left k
  rw [hcop.card_divisors_mul, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hq, ← ArithmeticFunction.sigma_zero_apply]
  have hr1 := ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hr
  simpa using congrArg ((k + 1) * ·) hr1

lemma runOfTen : 3 ∈ runs 10 := by
  refine ⟨7939375, by decide, ?_⟩
  intro i hi
  interval_cases i
  · exact countPrimePowerTimesPrime (q := 5) (r := 12703) 4 (by norm_num) (by norm_num) (by decide)
  · exact countPrimePowerTimesPrime (q := 2) (r := 496211) 4 (by norm_num) (by norm_num) (by decide)
  · exact countPrimePowerTimesPrime (q := 3) (r := 98017) 4 (by norm_num) (by norm_num) (by decide)

set_option maxRecDepth 16000 in
lemma runOfFourteen : 3 ∈ runs 14 := by
  refine ⟨76571890623, by decide, ?_⟩
  intro i hi
  interval_cases i
  · exact countPrimePowerTimesPrime (q := 3) (r := 105036887) 6 (by norm_num) (by norm_num) (by decide)
  · exact countPrimePowerTimesPrime (q := 2) (r := 1196435791) 6 (by norm_num) (by norm_num) (by decide)
  · exact countPrimePowerTimesPrime (q := 5) (r := 4900601) 6 (by norm_num) (by norm_num) (by decide)

lemma length_le_three (h : H2) {p L : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hL : L ∈ runs (2 * p)) : L ≤ 3 := by
  obtain ⟨m, _, ht⟩ := hL
  by_contra! hL
  by_cases hm : Even m
  · exact h p hp hp3 m hm (by simpa using ht 0 (by omega)) (ht 2 (by omega))
  · have hm1 : Even (m + 1) := by
      simp only [Nat.even_iff] at hm ⊢
      omega
    exact h p hp hp3 (m + 1) hm1 (ht 1 (by omega)) (by
      simpa only [Nat.add_assoc] using ht 3 (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a119479_R1.H1 := by
  intro htrip hpair p hp hp3
  refine ⟨?_, fun _ hL => length_le_three hpair hp hp3 hL⟩
  by_cases hlarge : 7 < p
  · exact htrip p hp hlarge
  · have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    rcases (show p = 5 ∨ p = 7 by omega) with rfl | rfl
    · exact runOfTen
    · exact runOfFourteen

end OMA.R_oeis_a119479_R1_H1_R1
