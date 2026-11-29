import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H3.R3 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H3
-- Credit: @Nutcasey

/-!
# Simple-prime supply and the dyadic cost of repeated shifts

Let `U` be the product of the odd parts of the pure core-sink successors.
Let `B = 1 + 2^a` be the binary seed and `A` the product of simple primes
supplied by the seed or repeated shifts. Write `K` for the sum of the dyadic
valuations of the repeated shifts. The unitary balance gives `B * U < 2^K * A`.

The original uniform bound follows from a bound on `K` and a bound on `A/B`
whenever the pure-sink set is nonempty. The exact sink valuation ledger and
joint core divisibility are from PianothShaveck’s merged sibling reduction (#47715).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R3

open Finset
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

private theorem sinkProduct_pos (T : Finset ℕ) : 0 < (∏ p ∈ T, ordCompl[2] (p + 1)) :=
  Finset.prod_pos fun p _ => Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)

private theorem sink_witness {T : Finset ℕ} {q : ℕ} (hq : q ∈ (∏ p ∈ T, ordCompl[2] (p + 1)).primeFactors) :
    ∃ p ∈ T, q ∈ (ordCompl[2] (p + 1)).primeFactors := by
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
  change q ∣ ∏ p ∈ T, ordCompl[2] (p + 1) at hd
  obtain ⟨p, hps, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  exact ⟨p, hps, Nat.mem_primeFactors.mpr
    ⟨hp, hdiv, (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne'⟩⟩

private theorem sink_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (hsimple : T ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hq : q ≠ 2) :
    (∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q) +
      (∏ p ∈ T, ordCompl[2] (p + 1)).factorization q = n.factorization q := by
  obtain ⟨hnpos, hbal⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hbal
  have h := congrArg (fun m : ℕ => m.factorization q) hbal
  change (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)).factorization q =
    (2 * n).factorization q at h
  rw [Nat.factorization_prod_apply (g := fun r => 1 + r ^ n.factorization r) (fun r _ => by positivity),
    Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq, zero_add] at h
  have hs : T ⊆ n.primeFactors := fun p hp =>
    (Finset.mem_filter.mp (hsimple hp)).1
  rw [← h, ← Finset.sum_sdiff (f := fun r => (1 + r ^ n.factorization r).factorization q) hs]
  apply congrArg ((∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q) + ·)
  rw [Nat.factorization_prod_apply (fun p _ => (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne')]
  apply Finset.sum_congr rfl
  intro p hp
  have hval := (Finset.mem_filter.mp (hsimple hp)).2.2
  simp [Nat.factorization_ordCompl, Finsupp.erase_ne hq, hval, add_comm]

/-- Individual sink divisibilities combine without exceeding any core valuation. -/
private theorem sinkProduct_dvd_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (hsimple : T ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    (∀ p ∈ T, ordCompl[2] (p + 1) ∣ c) → (∏ p ∈ T, ordCompl[2] (p + 1)) ∣ c := by
  intro R c hdiv
  apply (Nat.factorization_le_iff_dvd (sinkProduct_pos T).ne' (core_odd (n := n)).pos.ne').mp
  intro q
  by_cases hq : q ∈ (∏ p ∈ T, ordCompl[2] (p + 1)).primeFactors
  · obtain ⟨p, hp, hqp⟩ := sink_witness hq
    have hd := (Nat.dvd_of_mem_primeFactors hqp).trans (hdiv p hp)
    have hcpos : 0 < c := core_odd.pos
    have hqc := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hqp, hd, hcpos.ne'⟩
    change q ∈ (∏ r ∈ R, r ^ n.factorization r).primeFactors at hqc
    rw [primeFactors_ppart (Finset.filter_subset _ _)] at hqc
    have hq2 := (Finset.mem_filter.mp hqc).2.1
    have h := sink_balance hn hsimple hq2
    have hc : c.factorization q = n.factorization q := by
      dsimp only [c, R]
      rw [factorization_core, if_pos hqc]
    change _ ≤ c.factorization q
    rw [hc, ← h]
    exact Nat.le_add_left _ _
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hq
    simp [hq]

private theorem simple_shift_product_lt {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ}
    (hs : S ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (h2 : 2 ∈ n.primeFactors) (hne : ((n.primeFactors \ S).erase 2).Nonempty) :
    (1 + 2 ^ n.factorization 2) * (∏ p ∈ S, (p + 1)) <
      2 ^ (n.factorization 2 + 1) * ∏ p ∈ S, p := by
  obtain ⟨hnpos, hbalance⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hbalance
  have hpf : S ⊆ n.primeFactors := hs.trans (filter_subset _ _)
  have h2out : 2 ∈ n.primeFactors \ S := mem_sdiff.mpr
    ⟨h2, fun h => (mem_filter.mp (hs h)).2.1 rfl⟩
  let den := ∏ p ∈ (n.primeFactors \ S).erase 2, p ^ n.factorization p
  let num := ∏ p ∈ (n.primeFactors \ S).erase 2, (1 + p ^ n.factorization p)
  let Q := ∏ p ∈ S, (p + 1)
  let P := ∏ p ∈ S, p
  let b := 2 ^ n.factorization 2
  have hlt : den < num :=
    Finset.prod_lt_prod_of_nonempty
      (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors
        (mem_sdiff.mp (mem_of_mem_erase hp)).1).pos _)
      (fun p _ => by omega) hne
  have hshift : (1 + b) * num * Q = 2 * n := by
    rw [← hbalance, ← Finset.prod_sdiff hpf]
    have heq : Q = ∏ p ∈ S, (1 + p ^ n.factorization p) :=
      prod_congr rfl fun p hp => by rw [(mem_filter.mp (hs hp)).2.2, pow_one, add_comm]
    rw [heq]
    congr 1
    exact mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2out
  have hbase : b * den * P = n := by
    rw [← prod_primeFactors_pow_self hnpos.ne', ← Finset.prod_sdiff hpf]
    have heq : P = ∏ p ∈ S, p ^ n.factorization p :=
      prod_congr rfl fun p hp => by rw [(mem_filter.mp (hs hp)).2.2, pow_one]
    rw [heq]
    congr 1
    exact mul_prod_erase _ (fun p => p ^ n.factorization p) h2out
  rw [pow_succ]
  apply Nat.lt_of_mul_lt_mul_left (a := den)
  change den * ((1 + b) * Q) < den * (b * 2 * P)
  calc
    _ = (1 + b) * Q * den := by ring
    _ < (1 + b) * Q * num :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos (by positivity) (prod_pos fun p _ => by omega))
    _ = (1 + b) * num * Q := by ring
    _ = 2 * n := hshift
    _ = _ := by rw [← hbase]; ring

private theorem pure_sink_root_supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S T : Finset ℕ}
    (hs : S ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (ht : T ⊆ S) (h2 : 2 ∈ n.primeFactors) (hne : ((n.primeFactors \ S).erase 2).Nonempty)
    (hdisj : ∀ q ∈ S, ¬ q ∣ ∏ p ∈ T, ordCompl[2] (p + 1)) :
    let A := Nat.gcd (∏ p ∈ S, p) (∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p))
    let J := ∑ p ∈ S, (p + 1).factorization 2
    (1 + 2 ^ n.factorization 2) * (2 ^ J * ∏ p ∈ T, ordCompl[2] (p + 1)) <
      2 ^ (n.factorization 2 + 1) * A := by
  intro A J
  let P := ∏ p ∈ S, p
  let C := ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p)
  let X := ∏ p ∈ S \ T, ordCompl[2] (p + 1)
  let U := ∏ p ∈ T, ordCompl[2] (p + 1)
  have hp0 : 0 < P := prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (hs hp)).1).pos
  have hc0 : 0 < C := prod_pos fun p _ => by omega
  have hx0 : 0 < X := sinkProduct_pos _
  have hpf : S ⊆ n.primeFactors := hs.trans (filter_subset _ _)
  have hparts : (n.primeFactors \ S) ∪ (S \ T) = n.primeFactors \ T := by
    ext p
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (⟨hp, hpS⟩ | ⟨hpS, hpT⟩)
      · exact ⟨hp, fun hpT => hpS (ht hpT)⟩
      · exact ⟨hpf hpS, hpT⟩
    · intro ⟨hp, hpT⟩
      by_cases hpS : p ∈ S
      · exact Or.inr ⟨hpS, hpT⟩
      · exact Or.inl ⟨hp, hpS⟩
  have hsep : Disjoint (n.primeFactors \ S) (S \ T) :=
    disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  have hval : ∀ q ∈ S, 1 ≤ (C * X).factorization q := by
    intro q hq
    have hq2 := (mem_filter.mp (hs hq)).2.1
    have hq1 := (mem_filter.mp (hs hq)).2.2
    have hsum := sink_balance hn (ht.trans hs) hq2
    have hzero : U.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (hdisj q hq)
    have hC : C.factorization q =
        ∑ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p).factorization q :=
      Nat.factorization_prod_apply (fun p _ => by positivity)
    have hX : X.factorization q =
        ∑ p ∈ S \ T, (1 + p ^ n.factorization p).factorization q := by
      rw [Nat.factorization_prod_apply (fun p _ => (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne')]
      exact sum_congr rfl fun p hp => by
        rw [Nat.factorization_ordCompl, Finsupp.erase_ne hq2,
          (mem_filter.mp (hs (mem_sdiff.mp hp).1)).2.2, pow_one, add_comm]
    change _ + U.factorization q = _ at hsum
    rw [← hparts, sum_union hsep, ← hC, ← hX, hzero, hq1] at hsum
    rw [Nat.factorization_mul hc0.ne' hx0.ne', Finsupp.add_apply]
    omega
  have hP : P.factorization = (∏ p ∈ S, p ^ n.factorization p).factorization := by
    congr 1
    exact prod_congr rfl fun p hp => by rw [(mem_filter.mp (hs hp)).2.2, pow_one]
  have hdvd : P ∣ C * X := by
    refine (Nat.factorization_le_iff_dvd hp0.ne' (Nat.mul_pos hc0 hx0).ne').mp fun q => ?_
    rw [hP, factorization_ppart hpf]
    by_cases hq : q ∈ S
    · simpa [hq, (mem_filter.mp (hs hq)).2.2] using hval q hq
    · simp [hq]
  have hdvd' : P ∣ A * X :=
    (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hdvd).trans
      (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right P X))
  have hbound := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left C hp0) hx0) hdvd'
  have hsplit : 2 ^ J * (X * U) = ∏ p ∈ S, (p + 1) := by
    rw [show X * U = ∏ p ∈ S, ordCompl[2] (p + 1) from Finset.prod_sdiff ht]
    unfold J
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact prod_congr rfl fun p _ => Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hlt := simple_shift_product_lt hn hs h2 hne
  rw [← hsplit] at hlt
  let B := 1 + 2 ^ n.factorization 2
  let D := 2 ^ (n.factorization 2 + 1)
  have hmul : P * (B * (2 ^ J * U)) ≤ A * (B * (2 ^ J * (X * U))) := by
    calc
      _ ≤ (A * X) * (B * (2 ^ J * U)) := Nat.mul_le_mul_right _ hbound
      _ = _ := by ring
  have hA : 0 < A := Nat.gcd_pos_of_pos_left C hp0
  apply Nat.lt_of_mul_lt_mul_left (a := P)
  calc
    _ ≤ A * (B * (2 ^ J * (X * U))) := hmul
    _ < A * (D * P) := Nat.mul_lt_mul_of_pos_left hlt hA
    _ = _ := by ring

private theorem canonical_pure_sink_root_supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 4 ≤ n.factorization 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    let U := ∏ p ∈ T, ordCompl[2] (p + 1)
    let J := ∑ p ∈ S, (p + 1).factorization 2
    let A := Nat.gcd (∏ p ∈ S, p) (∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p))
    let K := ∑ r ∈ R, (1 + r ^ n.factorization r).factorization 2
    R.Nonempty → U ∣ c ∧ J + K = n.factorization 2 + 1 ∧
      (1 + 2 ^ n.factorization 2) * U < 2 ^ K * A := by
  intro S R c T U J A K hR
  have ht : T ⊆ S := filter_subset _ _
  have hU : U ∣ c :=
    sinkProduct_dvd_core hn ht fun p hp => (mem_filter.mp hp).2.2
  have hn0 := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega), hn0⟩
  have hrn : ((n.primeFactors \ S).erase 2).Nonempty := by
    obtain ⟨r, hr⟩ := hR
    obtain ⟨hrp, hr2, hre⟩ := mem_filter.mp hr
    exact ⟨r, mem_erase.mpr ⟨hr2, mem_sdiff.mpr
      ⟨hrp, fun hrs => hre (mem_filter.mp hrs).2.2⟩⟩⟩
  have hdisj : ∀ q ∈ S, ¬q ∣ U := by
    intro q hq hdiv
    obtain ⟨hqp, _, hq1⟩ := mem_filter.mp hq
    have hc0 := (core_odd (n := n)).pos.ne'
    have hmem : q ∈ c.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hqp, hdiv.trans hU, hc0⟩
    change q ∈ (∏ p ∈ R, p ^ n.factorization p).primeFactors at hmem
    rw [primeFactors_ppart (filter_subset _ _)] at hmem
    exact (mem_filter.mp hmem).2.2 hq1
  obtain ⟨_, heq⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hn0] at heq
  have hval := congrArg (fun v : ℕ => v.factorization 2) heq
  have hpart : n.primeFactors.erase 2 = S ∪ R := by
    ext p
    simp only [S, R, mem_erase, mem_union, mem_filter]
    tauto
  have hsep : Disjoint S R := disjoint_left.mpr fun _ hS hR =>
    (mem_filter.mp hR).2.2 (mem_filter.mp hS).2.2
  have hB : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have heven : Even (2 ^ n.factorization 2) :=
      Nat.even_pow.mpr ⟨even_two, by omega⟩
    exact (odd_one.add_even heven).not_two_dvd_nat
  rw [Nat.factorization_prod_apply (fun p _ => by positivity), Nat.factorization_mul (by decide) hn0,
    Finsupp.add_apply, Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ h2, hB, zero_add,
    hpart, sum_union hsep] at hval
  have hJ : (∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2) = J :=
    sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one, add_comm]
  rw [hJ] at hval
  change J + K = 1 + n.factorization 2 at hval
  have hJK : J + K = n.factorization 2 + 1 := by omega
  have h := pure_sink_root_supply hn (S := S) (T := T) (Subset.refl _) ht h2 hrn hdisj
  change (1 + 2 ^ n.factorization 2) * (2 ^ J * U) < 2 ^ (n.factorization 2 + 1) * A at h
  refine ⟨hU, hJK, Nat.lt_of_mul_lt_mul_left (a := 2 ^ J) ?_⟩
  calc
    _ = (1 + 2 ^ n.factorization 2) * (2 ^ J * U) := by ring
    _ < 2 ^ (n.factorization 2 + 1) * A := h
    _ = _ := by rw [← mul_assoc, ← pow_add, hJK]

/-- Bound the dyadic valuations spent by repeated odd prime powers when a pure sink exists. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 → T.Nonempty →
      (∑ r ∈ R, (1 + r ^ n.factorization r).factorization 2) ≤ C

/-- Bound the supply of simple primes from the seed and repeated shifts relative to the seed. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 → T.Nonempty →
      Nat.gcd (∏ p ∈ S, p) (∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p)) ≤
        C * (1 + 2 ^ n.factorization 2)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2.H3 := by
  classical
  rintro ⟨C, hC⟩ ⟨L, hL⟩ _ _
  refine ⟨max 1 (2 ^ C * L), fun n hn => ?_⟩
  intro S R c hSc hR ha
  let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
  let U := ∏ p ∈ T, ordCompl[2] (p + 1)
  let A := Nat.gcd (∏ p ∈ S, p) (∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p))
  let K := ∑ r ∈ R, (1 + r ^ n.factorization r).factorization 2
  let B := 1 + 2 ^ n.factorization 2
  change Nat.gcd c U ≤ max 1 (2 ^ C * L)
  obtain ⟨hdiv, _, hsupply⟩ := canonical_pure_sink_root_supply hn ha hR
  change U ∣ c at hdiv
  change B * U < 2 ^ K * A at hsupply
  rw [Nat.gcd_eq_right hdiv]
  by_cases hT : T.Nonempty
  · have hk : K ≤ C := hC n hn hSc hR ha hT
    have ha' : A ≤ L * B := hL n hn hSc hR ha hT
    have hprod : 2 ^ K * A ≤ (2 ^ C * L) * B := by
      rw [mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) ha'
    have hlt : U < 2 ^ C * L := Nat.lt_of_mul_lt_mul_left
      (hsupply.trans_le (by simpa only [mul_comm (2 ^ C * L) B] using hprod))
    exact hlt.le.trans (le_max_right _ _)
  · have hempty : T = ∅ := not_nonempty_iff_eq_empty.mp hT
    simp only [U, hempty, prod_empty]
    exact le_max_left _ _

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R3
