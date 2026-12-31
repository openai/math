module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Coordinate
import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial

/-!
# Finite-level annulus subrings

`stage p I n` is the closure of Laurent polynomials in T (used at high
level n, when T is invertible). They form an increasing sequence with
union dense in the cyclotomic invariant ring.
-/

public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open FF FF.B Filter

variable [Theory] (p : ℕ) [hp : Fact p.Prime] (I : Region) [Good I]

def stage (n : ℕ) : Subalgebra ℚ_[p] (A p I) :=
  (Algebra.adjoin ℚ_[p] {T p I n, Ring.inverse (T p I n)}).topologicalClosure

lemma stage_closed (n : ℕ) : IsClosed (stage p I n : Set (A p I)) := isClosed_closure

instance (n : ℕ) : CompleteSpace (stage p I n) :=
  (stage_closed p I n).completeSpace_coe

lemma T_mem (n) : T p I n ∈ stage p I n :=
  subset_closure (Algebra.subset_adjoin (Set.mem_insert ..))

lemma Ti_mem (n) : Ring.inverse (T p I n) ∈ stage p I n :=
  subset_closure (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))

lemma Y_mem (n) : Y p I n ∈ stage p I n := by
  rw [← one_add_T]
  exact (stage ..).add_mem (stage ..).one_mem (T_mem _ _ _)

variable {p I} {n : ℕ}

lemma stage_le (R : Subalgebra ℚ_[p] (A p I)) (hc : IsClosed (R : Set (A p I)))
    (ht : T p I n ∈ R) (hi : Ring.inverse (T p I n) ∈ R) :
    stage p I n ≤ R := by
  apply closure_minimal _ hc
  exact Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨ht, Set.singleton_subset_iff.mpr hi⟩)

variable [Estimates]

lemma High.le_fixed (h : High p I n) : stage p I n ≤ fixed p I := by
  have ht : T p I n ∈ fixed p I := (fixed ..).sub_mem (Y_fixed _ _ _) (fixed ..).one_mem
  refine stage_le _ closed_fixed ht fun g ↦ ?_
  let f := MulSemiringAction.toRingHom _ (A p I) g
  change f _ = _
  rw [map_inverse f h.unit, show f _ = T p I n from ht g]

omit [Theory] [Estimates] in
lemma inverse_pow {R : Type*} [CommRing R] {x : R} (hx : IsUnit x) (k : ℕ) :
    Ring.inverse (x ^ k) = Ring.inverse x ^ k :=
  inverse_eq _ (by rw [← mul_pow, Ring.mul_inverse_cancel _ hx, one_pow])

lemma High.le_succ (h : High p I n) : stage p I n ≤ stage p I (n+1) := by
  let R := stage p I (n+1)
  have ht : T p I n ∈ R := by
    rw [T, ← Y_succ]
    exact R.sub_mem (R.pow_mem (Y_mem _ _ _) _) R.one_mem
  have he : ‖T p I n - T p I (n+1) ^ p‖ ≤ (p : ℝ)⁻¹ := by
    have hb := PadicAlg.norm_add_pow_sub_le p
      (show ‖(1 : A p I)‖ ≤ 1 from norm_one.le) h.succ.norm_T.le
    rwa [one_add_T, Y_succ, one_pow, ← sub_sub, one_pow, mul_one] at hb
  refine stage_le _ (stage_closed ..) ht
    (inverse_near_mem R (stage_closed ..) ht (h.succ.unit.pow p) ?_ ?_).2
  · rw [inverse_pow h.succ.unit]
    exact R.pow_mem (Ti_mem _ _ _) _
  · intro s hs
    rw [gauss_pow, h.succ.gauss_T hs, q_succ]
    exact (gauss_le_norm _ hs).trans_lt (he.trans_lt (h s hs))

lemma High.stage_mono (h : High p I n) {m} (le : n ≤ m) :
    stage p I n ≤ stage p I m := by
  induction m, le using Nat.le_induction with
  | base => exact le_rfl
  | succ _ le ih => exact ih.trans (h.mono le).le_succ

lemma High.maps_stage {J : Region} [Good J] (h : High p I n)
    (f : A p I →ₐ[ℚ_[p]] A p J) (hc : Continuous f) {m}
    (hf : f (Y p I n) = Y p J m)
    {x} (hx : x ∈ stage p I n) : f x ∈ stage p J m := by
  have ht : f (T p I n) = T p J m := by rw [T, map_sub, map_one, hf, T]
  refine stage_le ((stage p J m).comap f) ((stage_closed ..).preimage hc) ?_ ?_ hx
  · rw [Subalgebra.mem_comap, ht]
    exact T_mem _ _ _
  · rw [Subalgebra.mem_comap, map_inverse f h.unit, ht]
    exact Ti_mem _ _ _

lemma High.res_stage {J : Region} [Good J] (h : High p I n) (le : J ≤ I)
    {x} (hx : x ∈ stage p I n) : res p _ le x ∈ stage p J n :=
  h.maps_stage _ continuous_res (res_Y ..) hx

section

variable [AxAPI] [TiltDense]

private lemma High.fixed_le (h : High p I n)
    (R : Subalgebra ℚ_[p] (A p I)) (hc : IsClosed (R : Set (A p I)))
    (hr : R ≤ fixed p I) (hall : ∀ m, stage p I (n+m) ≤ R) :
    fixed p I ≤ R := by
  have hy (m) : te p I (E p m) ∈ R := by
    change Y p I m ∈ R
    rw [← Y_add p I m n, Nat.add_comm]
    exact R.pow_mem (hall m (Y_mem _ _ _)) _
  let e := E p n - 1
  have elt : ‖e‖ < 1 := wt_lt ..
  have ef (g : H p) : g • e = e := by unfold e; rw [smul_sub, E_fixed, smul_one]
  obtain ⟨eu, ei⟩ := inverse_near_mem R hc (integral_mem R hc hy elt.le ef) h.unit
    (hall 0 (Ti_mem _ _ _)) (by
      intro s hs
      rw [h.gauss_T hs]
      refine (gauss_le_norm _ hs).trans_lt (lt_of_le_of_lt ?_ (h s hs))
      rw [norm_sub_rev]
      exact T_te ..)
  refine (eq_fixed R hc hr (fun z hz ↦ ?_)).ge
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) elt).const_mul
    ‖z‖).eventually (ge_mem_nhds (show ‖z‖ * 0 < 1 by simp)) |>.exists
  have hzm : te p I (z * e ^ m) ∈ R :=
    integral_mem R hc hy (by rw [norm_mul, norm_pow]; exact hm)
      (fun g ↦ by rw [smul_mul', smul_pow', hz, ef])
  have hh := R.mul_mem hzm (R.pow_mem ei m)
  rwa [map_mul, map_pow, mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ eu, one_pow, mul_one] at hh

lemma High.dense_stage (h : High p I n) {x} (hx : x ∈ fixed p I) :
    x ∈ closure (⋃ m, (stage p I (n+m) : Set (A p I))) := by
  let f m := stage p I (n+m)
  have mono : Monotone f := fun i _ le ↦
    (h.mono (Nat.le_add_right n i)).stage_mono (Nat.add_le_add_left le n)
  rw [← Subalgebra.coe_iSup_of_directed mono.directed_le]
  refine h.fixed_le (iSup f).topologicalClosure isClosed_closure ?_
    (fun m z hz ↦ subset_closure (le_iSup f m hz)) hx
  refine closure_minimal ?_ closed_fixed
  exact iSup_le (fun m ↦ (h.mono (Nat.le_add_right n m)).le_fixed)

end

namespace High

variable (h : High p I n)

@[expose] def mon (k : ℤ) : A p I :=
  (h.unit.unit ^ k).val

lemma mon_nat (k : ℕ) : h.mon k = T p I n ^ k := by simp [mon]
lemma mon_zero : h.mon 0 = 1 := by simp [mon]
lemma mon_one : h.mon 1 = T p I n := by simp [mon]

lemma mon_add (k l : ℤ) : h.mon (k+l) = h.mon k * h.mon l := by
  rw [mon, zpow_add, Units.val_mul]; rfl

lemma mon_neg_nat (k : ℕ) : h.mon (-k) = Ring.inverse (T p I n) ^ k := by
  rw [← inverse_pow h.unit]
  exact (inverse_eq _ (by rw [← h.mon_nat, ← h.mon_add, add_neg_cancel, h.mon_zero])).symm

lemma mon_mem (k : ℤ) : h.mon k ∈ stage p I n := by
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, mon_nat]
    exact (stage ..).pow_mem (T_mem _ _ _) _
  | negSucc k =>
    change h.mon (-(k.succ : ℤ)) ∈ _
    rw [mon_neg_nat]
    exact (stage ..).pow_mem (Ti_mem _ _ _) _

lemma gauss_mon {s} (hs : s ∈ I) (k : ℤ) : gauss s (h.mon k) = q p n s ^ k := by
  have hn (k : ℕ) : gauss s (h.mon k) = q p n s ^ (k : ℤ) := by
    rw [mon_nat, gauss_pow, h.gauss_T hs, zpow_natCast]
  cases k with
  | ofNat k => exact hn k
  | negSucc k =>
    change gauss s (h.mon (-(k.succ : ℤ))) = q p n s ^ (-(k.succ : ℤ))
    rw [zpow_neg, ← hn]
    exact eq_inv_of_mul_eq_one_left (by
      rw [← gauss_mul, ← h.mon_add, neg_add_cancel, h.mon_zero, gauss_one])

lemma res_mon {J : Region} [Good J] (le : J ≤ I) (k : ℤ) :
    res p _ le (h.mon k) = (h.of_le le).mon k := by
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, mon_nat, mon_nat, map_pow, res_T]
  | negSucc k =>
    rw [show Int.negSucc k = -(k.succ : ℤ) from rfl, mon_neg_nat, mon_neg_nat,
      map_pow, map_inverse _ h.unit, res_T]

lemma dense_mon {x} (hx : x ∈ stage p I n) :
    x ∈ closure {y | ∃ c : ℤ →₀ ℚ_[p], ∑ k ∈ c.support, c k • h.mon k = y} := by
  let M : Submonoid (A p I) := {
    carrier := Set.range h.mon
    one_mem' := ⟨_, h.mon_zero⟩
    mul_mem' := by
      rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
      exact ⟨_, h.mon_add k l⟩ }
  change x ∈ closure _ at hx
  refine closure_mono ?_ hx
  intro y hy
  change y ∈ (Algebra.adjoin ℚ_[p] {T p I n, Ring.inverse (T p I n)}).toSubmodule at hy
  rw [Algebra.adjoin_eq_span] at hy
  have hM : Submonoid.closure {T p I n, Ring.inverse (T p I n)} ≤ M := by
    rw [Submonoid.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨_, h.mon_one⟩, ⟨-1, by simpa using h.mon_neg_nat 1⟩⟩
  have hym : y ∈ Submodule.span ℚ_[p] (Set.range h.mon) :=
    Submodule.span_mono hM hy
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp hym

end High

end OAI.ArithmeticGeometry.Langlands.Sen.CC
