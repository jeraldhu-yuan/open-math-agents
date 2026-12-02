import OMAReductions.R_oeis_a119479_R1_H1_R1
import Mathlib

/-!
# The upper bound for runs with exactly 2p divisors

Düntsch and Eggleton proved the upper bound of three in
*Equidivisible consecutive integers* (1990). See also Dziubenko and Letsko,
https://arxiv.org/abs/1811.05127, Section 2.

Among four consecutive integers are two even numbers two apart. Their only
possible residues modulo 16 would be 0 and 2. The latter is twice an odd
prime power. Reduction modulo 3 rules out every odd prime base except 3;
the lifting-the-exponent formula at 2 deals with that last base.
-/

namespace OMA.A119479EvenPair

lemma primePartCount {q k u : ℕ} (hq : q.Prime) (hu : ¬ q ∣ u) :
    (q ^ k * u).divisors.card = (k + 1) * u.divisors.card := by
  rw [((hq.coprime_iff_not_dvd.mpr hu).pow_left k).card_divisors_mul,
    ← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hq]

lemma primeCount {n p : ℕ} (hp : p.Prime) (hc : n.divisors.card = p) :
    ∃ q : ℕ, q.Prime ∧ n = q ^ (p - 1) := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hc
    have := hp.pos
    omega
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at hc
    have := hp.two_le
    omega
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime hn1
  have hqn : q ∣ n := Nat.minFac_dvd n
  obtain ⟨k, u, hu, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.ne_one
  have hk : k ≠ 0 := by
    rintro rfl
    simp at he
    exact hu (he ▸ hqn)
  rw [he, primePartCount hq hu] at hc
  have hd : k + 1 ∣ p := ⟨_, hc.symm⟩
  have hkp : k + 1 = p := ((Nat.dvd_prime hp).mp hd).resolve_left (by omega)
  have huc : u.divisors.card = 1 := by
    rw [hkp] at hc
    have := hp.pos
    nlinarith only [hc, this, Nat.zero_le u.divisors.card]
  have hu1 := (Nat.divisors_card_eq_one_iff u).mp huc
  refine ⟨q, hq, ?_⟩
  have : p - 1 = k := by omega
  simp [he, hu1, this]

/-- The odd part is a prime power when the 2-adic valuation is one.
At higher valuations only one odd prime, to the first power, can remain. -/
lemma evenShape {p n : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hn : Even n)
    (hc : n.divisors.card = 2 * p) :
    (∃ q : ℕ, q.Prime ∧ Odd q ∧ n = 2 * q ^ (p - 1)) ∨
    (∃ k u : ℕ, n = 2 ^ k * u ∧ p - 1 ≤ k ∧
      (u = 1 ∨ (k = p - 1 ∧ u.Prime))) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨k, u, hu, he⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have h2 : ¬ 2 ∣ u := fun hd => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hd)
  have hcount := hc
  rw [he, primePartCount Nat.prime_two h2] at hcount
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at he
    exact (Nat.not_even_iff_odd.mpr hu) (he ▸ hn)
  by_cases hk : k = 1
  · subst k
    have huc : u.divisors.card = p := by omega
    obtain ⟨q, hq, hqu⟩ := primeCount hp huc
    have hqo : Odd q := hq.odd_of_ne_two (by
      rintro rfl
      have : 2 ∣ (2 : ℕ) ^ (p - 1) := dvd_pow_self 2 (by omega)
      exact h2 (hqu ▸ this))
    exact Or.inl ⟨q, hq, hqo, by simpa [hqu] using he⟩
  · have hpd : p ∣ (k + 1) * u.divisors.card := by rw [hcount]; exact dvd_mul_left _ _
    have hkpd : p ∣ k + 1 := (hp.dvd_mul.mp hpd).resolve_right (by
      intro hd
      have hu0 : 0 < u.divisors.card := by
        by_contra! h
        simp [show u.divisors.card = 0 by omega] at hcount
        omega
      have huge := Nat.le_of_dvd hu0 hd
      have hk3 : 3 ≤ k + 1 := by omega
      have := Nat.mul_le_mul hk3 huge
      omega)
    have hkp := Nat.le_of_dvd (Nat.succ_pos k) hkpd
    have hu2 : u.divisors.card ≤ 2 := by
      by_contra! h
      have : p * 3 ≤ 2 * p := (Nat.mul_le_mul hkp (show 3 ≤ u.divisors.card by omega)).trans_eq hcount
      omega
    refine Or.inr ⟨k, u, he, by omega, ?_⟩
    rcases (show u.divisors.card = 1 ∨ u.divisors.card = 2 by
      by_cases h : u.divisors.card = 0
      · simp [h] at hcount
        omega
      · omega) with hu1 | hut
    · exact Or.inl ((Nat.divisors_card_eq_one_iff u).mp hu1)
    · obtain ⟨q, hq, hqu⟩ := primeCount Nat.prime_two hut
      simp at hqu
      rw [hut] at hcount
      exact Or.inr ⟨by omega, hqu ▸ hq⟩

lemma evenExponent {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : Even (p - 1) := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨t, by omega⟩

lemma powEvenMod {q d e : ℕ} (hs : q ^ 2 ≡ 1 [MOD d]) (he : Even e) :
    q ^ e ≡ 1 [MOD d] := by
  obtain ⟨k, hk⟩ := he
  rw [show e = 2 * k by omega, pow_mul]
  simpa using hs.pow k

lemma twicePowResidue {q e : ℕ} (hq : Odd q) (he : Even e) :
    (2 * q ^ e) % 16 = 2 := by
  have hs : q ^ 2 ≡ 1 [MOD 8] := by
    change q ^ 2 % 8 = 1
    rw [Nat.pow_mod]
    have hodd := Nat.odd_iff.mp hq
    have hbound := Nat.mod_lt q (by decide : 0 < 8)
    interval_cases h : q % 8 <;> first | rfl | omega
  have he1 := powEvenMod hs he
  change q ^ e % 8 = 1 at he1
  omega

lemma highResidue {k u : ℕ} (hk : 4 ≤ k) : (2 ^ k * u) % 16 = 0 := by
  exact Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 hk).trans (dvd_mul_right _ _))

lemma fewEvenClasses {p n : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hn : Even n)
    (ht : n.divisors.card = 2 * p) : n % 16 = 0 ∨ n % 16 = 2 := by
  rcases evenShape hp hp3 hn ht with ⟨q, _, hq, rfl⟩ | ⟨k, u, rfl, hk, _⟩
  · exact Or.inr (twicePowResidue hq (evenExponent hp hp3))
  · have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact Or.inl (highResidue (by omega))

lemma primePowModThree {q e : ℕ} (hq : q.Prime) (hne : q ≠ 3) (he : Even e) :
    q ^ e % 3 = 1 := by
  have hnd : ¬ 3 ∣ q := by
    intro hd
    rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
  apply powEvenMod (d := 3) _ he
  change q ^ 2 % 3 = 1
  rw [Nat.pow_mod]
  have hbound := Nat.mod_lt q (by decide : 0 < 3)
  interval_cases h : q % 3 <;> first | rfl | omega

lemma twiceLePowTwo (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      rw [pow_succ]
      have h : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k + 1 by omega)
      omega

/-- The 2-adic valuation of twice one less than a power of three is too small
for the second even number, apart from two exponents checked directly. -/
lemma baseThreeExcluded {p k u : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk : p - 1 ≤ k) (hcnt : (2 ^ k * u).divisors.card = 2 * p)
    (he : 2 ^ k * u + 2 = 2 * 3 ^ (p - 1)) : False := by
  by_cases hsmall : p < 11
  · have hcases : p = 5 ∨ p = 7 := by
      interval_cases p <;> first | decide | norm_num at hp
    rcases hcases with rfl | rfl
    · norm_num at he
      have hx : 2 ^ k * u = 160 := by omega
      rw [hx] at hcnt
      exact (by decide : (160 : ℕ).divisors.card ≠ 2 * 5) hcnt
    · norm_num at he
      have hx : 2 ^ k * u = 1456 := by omega
      rw [hx] at hcnt
      change ((2 : ℕ) ^ 4 * 91).divisors.card = 2 * 7 at hcnt
      rw [primePartCount Nat.prime_two (by decide)] at hcnt
      exact (by decide : (4 + 1) * (91 : ℕ).divisors.card ≠ 2 * 7) hcnt
  · let e := p - 1
    have hE : 10 ≤ e := by dsimp [e]; omega
    have hpow : 1 < 3 ^ e := Nat.one_lt_pow (by omega) (by decide)
    have hx : 2 ^ k * u = 2 * (3 ^ e - 1) := by change _ + 2 = 2 * 3 ^ e at he; omega
    have hx0 : 2 * (3 ^ e - 1) ≠ 0 := by omega
    have hd : 2 ^ k ∣ 2 * (3 ^ e - 1) := ⟨u, hx.symm⟩
    have hval := (padicValNat_dvd_iff_le (p := 2) hx0).mp hd
    rw [padicValNat.mul (by decide) (by omega), padicValNat_self] at hval
    have hlte := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide)
      (show e ≠ 0 by omega) (evenExponent hp hp3)
    have hv4 : padicValNat 2 4 = 2 := padicValNat.prime_pow (p := 2) 2
    have hv2 : padicValNat 2 2 = 1 := padicValNat_self
    change padicValNat 2 (3 ^ e - 1) + 1 = padicValNat 2 4 + padicValNat 2 2 + padicValNat 2 e at hlte
    rw [hv4, hv2] at hlte
    have hvalbound := (twiceLePowTwo (padicValNat 2 e)).trans
      (Nat.le_of_dvd (by omega : 0 < e) (pow_padicValNat_dvd (p := 2)))
    change e ≤ k at hk
    omega

/-- From exponent two onward, twice a power of three exceeds three times
the corresponding power of two by more than two. -/
lemma powerGap (e : ℕ) (he : 2 ≤ e) : 3 * 2 ^ e + 2 < 2 * 3 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e _ ih =>
    simp only [pow_succ]
    omega

lemma incompatibleShapes {p q k u : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hq : q.Prime) (ho : Odd q) (hk : p - 1 ≤ k)
    (hu : u = 1 ∨ (k = p - 1 ∧ u.Prime))
    (hcnt : (2 ^ k * u).divisors.card = 2 * p)
    (he : 2 ^ k * u + 2 = 2 * q ^ (p - 1)) : False := by
  by_cases hq3 : q = 3
  · subst q
    exact baseThreeExcluded hp hp3 hk hcnt he
  · have hres := primePowModThree hq hq3 (evenExponent hp hp3)
    have hd : 3 ∣ 2 ^ k * u := by omega
    have h3 : Nat.Prime 3 := by decide
    have h3u : 3 ∣ u := (h3.dvd_mul.mp hd).resolve_left (by
      intro h
      exact (by decide : ¬ 3 ∣ 2) (h3.dvd_of_dvd_pow h))
    rcases hu with rfl | ⟨rfl, hu⟩
    · omega
    · have hu3 : u = 3 := ((Nat.dvd_prime hu).mp h3u).resolve_left (by decide) |>.symm
      subst u
      have hq2 := hq.two_le
      have hodd := Nat.odd_iff.mp ho
      have hle := Nat.pow_le_pow_left (show 3 ≤ q by omega) (p - 1)
      have hgap := powerGap (p - 1) (by omega)
      omega

lemma noEvenPair {p n : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hn : Even n)
    (h0 : n.divisors.card = 2 * p) (h2 : (n + 2).divisors.card = 2 * p) : False := by
  have hn2 : Even (n + 2) := hn.add (by decide)
  have hp5 : 5 ≤ p := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hr0 := fewEvenClasses hp hp3 hn h0
  have hr2 := fewEvenClasses hp hp3 hn2 h2
  have hr : n % 16 = 0 ∧ (n + 2) % 16 = 2 := by omega
  rcases evenShape hp hp3 hn h0 with ⟨q, _, ho, he⟩ | ⟨k, u, he, hk, hu⟩
  · have h := twicePowResidue ho (evenExponent hp hp3)
    omega
  · rcases evenShape hp hp3 hn2 h2 with ⟨q, hq, ho, hqeq⟩ | ⟨l, v, hv, hl, _⟩
    · exact incompatibleShapes hp hp3 hq ho hk hu (he ▸ h0) (he ▸ hqeq)
    · have := highResidue (u := v) (show 4 ≤ l by omega)
      omega

end OMA.A119479EvenPair

theorem OMA.solution : OMA.R_oeis_a119479_R1_H1_R1.H2 := by
  intro p hp hp3 n hn h0 h2
  exact OMA.A119479EvenPair.noEvenPair hp hp3 hn h0 h2
