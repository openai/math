module

public import OAI.LieTheory.Langlands.SubTor.RootDefs
public import OAI.LieTheory.Langlands.SubTor.TorusClosure
public import OAI.LinearAlgebra.Langlands.Complexif.Linear
import OAI.NumberTheory.Langlands.LieCompact
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Root space decomposition and multiplicity

Use joint eigenspaces of the commuting Hermitian operators `-I • ad x` on
the complexification. The Hilbert norm for these proofs is local, not to be
confused with the norm in `OAI.LinearAlgebra.Langlands.Complexif.Norm` (which is not used here).
-/

open scoped InnerProductSpace
open Complex (I)
open Module

noncomputable section

namespace OAI.LieTheory.Langlands.SubTor

open LinearAlgebra.Langlands NumberTheory.Langlands

open Complexif LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G] (T : SubTor G)

local notation "V" => Complexif (LieAlg G)

private def herm (x y : V) : ℂ :=
  ⟨⟪x.re, y.re⟫_ℝ + ⟪x.im, y.im⟫_ℝ, ⟪x.re, y.im⟫_ℝ - ⟪x.im, y.re⟫_ℝ⟩

@[instance_reducible] private def core : InnerProductSpace.Core ℂ V where
  inner := herm
  conj_inner_symm x y := by
    change starRingEnd ℂ (herm y x) = herm x y
    apply Complex.ext <;> simp [herm, real_inner_comm]
  re_inner_nonneg x := add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  definite x h := by
    have : ⟪x.re, x.re⟫_ℝ + ⟪x.im, x.im⟫_ℝ = 0 := congrArg Complex.re h
    rw [add_eq_zero_iff_of_nonneg real_inner_self_nonneg real_inner_self_nonneg,
      inner_self_eq_zero, inner_self_eq_zero] at this
    exact Complexif.ext this.1 this.2
  add_left x y z := by
    change herm (x + y) z = herm x z + herm y z
    apply Complex.ext <;> simp [herm, inner_add_left] <;> ring
  smul_left x y r := by
    change herm (r • x) y = _ * herm x y
    apply Complex.ext <;> simp [herm, inner_sub_left, inner_add_left, real_inner_smul_left] <;> ring

local instance : NormedAddCommGroup V :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core)

local instance : InnerProductSpace ℂ V := InnerProductSpace.ofCore core.toCore

private lemma incl_inner (x y : LieAlg G) :
    ⟪incl x, incl y⟫_ℂ = ⟪x, y⟫_ℝ := by
  change herm _ _ = _
  apply Complex.ext <;> simp [herm]

private lemma conj_incl (x : LieAlg G) : conj (incl x) = incl x := by ext <;> simp

variable [IsCompactLie G]

private lemma shift (x y z : V) : ⟪⁅x, y⁆, z⟫_ℂ = ⟪x, ⁅conj y, z⁆⟫_ℂ := by
  change herm _ _ = herm _ _
  apply Complex.ext <;> simp only [herm, lie_re, lie_im, conj_re, conj_im, neg_lie, inner_add_left,
    inner_sub_left, inner_add_right, inner_sub_right, inner_neg_right, inner_lie] <;> ring

private lemma skew (x y z : V) : ⟪⁅x, y⁆, z⟫_ℂ = -⟪y, ⁅conj x, z⁆⟫_ℂ := by
  rw [← shift, ← inner_neg_left, lie_skew]

public lemma aux_Ad_fix (t : T.S) (x : T.h) : Ad t.val x.val = x.val :=
  (LieAlg.mem_centralizer_iff.mp (by
    intro s hs
    exact congrArg Subtype.val (mul_comm (⟨s, hs⟩ : T.S) t)) x.val x.prop)

private def D (x : T.h) : End ℂ V where
  toFun v := (-I) • ⁅incl x.val, v⁆
  map_add' _ _ := by rw [lie_add, smul_add]
  map_smul' _ _ := by rw [lie_smul, smul_comm, RingHom.id_apply]

omit [IsCompactLie G] in
private lemma D_apply (x : T.h) (v : V) : T.D x v = (-I) • ⁅incl x.val, v⁆ := rfl

private lemma symm_D (x : T.h) : (T.D x).IsSymmetric := by
  intro v w
  rw [D_apply, D_apply, inner_smul_left, inner_smul_right, skew, conj_incl,
    map_neg, Complex.conj_I]
  ring

private lemma commute_D : Pairwise fun x y ↦ Commute (T.D x) (T.D y) := by
  intro x y _
  refine LinearMap.ext fun v ↦ ?_
  change T.D x (T.D y v) = T.D y (T.D x v)
  simp only [D_apply, lie_smul]
  rw [leibniz_lie, ← incl_lie, T.aux_lie_zero x.prop y.prop, map_zero, zero_lie, zero_add]

omit [IsCompactLie G] in
private lemma rootSpace_eq (a) :
    T.rootSpace a = ⨅ x : T.h, (T.D x).eigenspace ⟪a, x⟫_ℝ := by
  ext v
  rw [mem_rootSpace, Submodule.mem_iInf]
  refine forall_congr' fun x ↦ ?_
  rw [End.mem_eigenspace_iff, D_apply]
  constructor
  · intro h
    rw [h, smul_smul, mul_comm _ I, ← mul_assoc, neg_mul, Complex.I_mul_I,
      neg_neg, one_mul]
  · intro h
    rw [mul_comm _ I, mul_smul, ← h, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

public lemma aux_independent_rootSpace : iSupIndep T.rootSpace := by
  classical
  let f (a x : T.h) : ℂ := ⟪a, x⟫_ℝ
  have hf : Function.Injective f := fun _ _ h ↦
    ext_inner_right ℝ fun x ↦ Complex.ofReal_injective (congrFun h x)
  rw [funext T.rootSpace_eq]
  exact (LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute
    T.symm_D T.commute_D).submodule_iSupIndep.comp hf

public lemma aux_mem_roots {a} : a ∈ T.roots ↔ a ≠ 0 ∧ T.rootSpace a ≠ ⊥ := by
  have h : {a | a ≠ 0 ∧ T.rootSpace a ≠ ⊥}.Finite :=
    (WellFoundedGT.finite_ne_bot_of_iSupIndep T.aux_independent_rootSpace).subset
      fun _ ha ↦ ha.2
  exact Classical.epsilon_spec (show ∃ s : Finset T.h, ∀ a,
    a ∈ s ↔ a ≠ 0 ∧ T.rootSpace a ≠ ⊥ from ⟨h.toFinset, fun _ ↦ h.mem_toFinset⟩) a

public lemma aux_iSup_rootSpace : (⨆ a, T.rootSpace a) = ⊤ := by
  apply top_unique
  rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute T.symm_D T.commute_D]
  refine iSup_le fun f v hv ↦ ?_
  obtain rfl | hv0 := eq_or_ne v 0
  · exact zero_mem _
  rw [Submodule.mem_iInf] at hv
  have hre (x) : ((f x).re : ℂ) = f x :=
    Complex.conj_eq_iff_re.mp <| (T.symm_D x).conj_eigenvalue_eq_self
      (End.hasEigenvalue_of_hasEigenvector ⟨hv x, hv0⟩)
  have he (x) : ⁅incl x.val, v⁆ = (I * f x) • v := by
    rw [mul_smul, ← End.mem_eigenspace_iff.mp (hv x), D_apply, smul_smul, mul_neg,
      Complex.I_mul_I, neg_neg, one_smul]
  let L : T.h →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (f x).re
      map_add' := fun x y ↦ by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_add, hre, hre, hre]
        apply mul_left_cancel₀ Complex.I_ne_zero
        apply smul_left_injective ℂ hv0
        dsimp only
        rw [mul_add, add_smul, ← he, ← he, ← he, Submodule.coe_add, map_add, add_lie]
      map_smul' := fun c x ↦ by
        apply Complex.ofReal_injective
        rw [RingHom.id_apply, smul_eq_mul, Complex.ofReal_mul, hre, hre]
        apply mul_left_cancel₀ Complex.I_ne_zero
        apply smul_left_injective ℂ hv0
        dsimp only
        rw [mul_left_comm I _ (f x), mul_smul _ (_ * _), ← he, ← he,
          Complex.coe_smul, Submodule.coe_smul_of_tower, map_smul, smul_lie] }
  let a := (InnerProductSpace.toDual ℝ T.h).symm L.toContinuousLinearMap
  refine Submodule.mem_iSup_of_mem a (T.mem_rootSpace.mpr fun x ↦ ?_)
  have : ⟪a, x⟫_ℝ = (f x).re := InnerProductSpace.toDual_symm_apply
  rw [this, hre, mul_comm, he]

variable {a b : T.h} {v w : Complexif (LieAlg G)}

omit [IsCompactLie G] in
private lemma conj_root (hv : v ∈ T.rootSpace a) : conj v ∈ T.rootSpace (-a) := by
  refine T.mem_rootSpace.mpr fun x ↦ ?_
  rw [← conj_incl x.val, ← conj_lie, T.mem_rootSpace.mp hv x, map_smulₛₗ, map_mul,
    Complex.conj_I, Complex.conj_ofReal, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul]

omit [IsCompactLie G] in
private lemma lie_root (hv : v ∈ T.rootSpace a) (hw : w ∈ T.rootSpace b) :
    ⁅v, w⁆ ∈ T.rootSpace (a + b) := by
  refine T.mem_rootSpace.mpr fun x ↦ ?_
  rw [leibniz_lie, T.mem_rootSpace.mp hv x, T.mem_rootSpace.mp hw x, smul_lie,
    lie_smul, ← add_smul, ← add_mul, inner_add_left, Complex.ofReal_add]

public lemma aux_exists_root (ha : a ∈ T.roots) : ∃ v ∈ T.rootSpace a, v ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (T.aux_mem_roots.mp ha).2

public lemma aux_root (ha : a ≠ 0) (hv : v ∈ T.rootSpace a) (hv0 : v ≠ 0) :
    a ∈ T.roots :=
  T.aux_mem_roots.mpr ⟨ha, fun h ↦ hv0 (by rwa [h, Submodule.mem_bot] at hv)⟩

public lemma aux_neg_mem_roots : -a ∈ T.roots ↔ a ∈ T.roots := by
  suffices ∀ x ∈ T.roots, -x ∈ T.roots from
    ⟨fun h ↦ neg_neg a ▸ this _ h, this _⟩
  intro x hx
  obtain ⟨v, hv, hv0⟩ := T.aux_exists_root hx
  refine T.aux_root (neg_ne_zero.mpr (T.aux_mem_roots.mp hx).1) (T.conj_root hv)
    (fun h ↦ hv0 ?_)
  rw [← conj_conj v, h, map_zero]

namespace IsMax

variable {T}

public lemma aux_mem_rootSpace_zero (hT : T.IsMax) :
    v ∈ T.rootSpace 0 ↔ v.re ∈ T.h ∧ v.im ∈ T.h := by
  have h (y : LieAlg G) : (∀ x : T.h, ⁅x.val, y⁆ = 0) ↔ y ∈ T.h := by
    refine ⟨fun hy ↦ hT.aux_mem_h_of_fix ?_, fun hy x ↦ T.aux_lie_zero x.prop hy⟩
    intro t
    obtain ⟨x, rfl⟩ := T.exp_surjective t
    rw [T.coe_exp]
    exact Ad_exp_of_commute (hy x)
  rw [← h, ← h, ← forall_and, mem_rootSpace]
  exact forall_congr' fun x ↦ by simp [Complexif.ext_iff]

public lemma aux_of_regular (hT : T.IsMax) {x} (hx : T.Regular x)
    {y : LieAlg G} (hy : ⁅x.val, y⁆ = 0) : y ∈ T.h := by
  suffices incl y ∈ T.rootSpace 0 from (hT.aux_mem_rootSpace_zero.mp this).1
  refine T.mem_rootSpace.mpr fun z ↦ ?_
  rw [inner_zero_left, Complex.ofReal_zero, zero_mul, zero_smul]
  apply ext_inner_right ℂ
  intro w
  rw [inner_zero_left]
  have hw : w ∈ ⨆ a, T.rootSpace a := by rw [T.aux_iSup_rootSpace]; trivial
  refine Submodule.iSup_induction _ (motive := fun w ↦ ⟪_, w⟫_ℂ = 0)
    hw (fun a w hw ↦ ?_) (inner_zero_right _) ?_
  · rw [skew, conj_incl, T.mem_rootSpace.mp hw z, inner_smul_right]
    obtain rfl | hw0 := eq_or_ne w 0
    · simp
    obtain rfl | ha := eq_or_ne a 0
    · simp
    have h : ⟪⁅incl x.val, incl y⁆, w⟫_ℂ = 0 := by
      rw [← incl_lie, hy, map_zero, inner_zero_left]
    have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr (hx a (T.aux_root ha hw hw0)))
      Complex.I_ne_zero
    rw [skew, conj_incl, T.mem_rootSpace.mp hw x, inner_smul_right, neg_eq_zero,
      mul_eq_zero, or_iff_right hn] at h
    rw [h, mul_zero, neg_zero]
  · intro u v h k
    rw [inner_add_right, h, k, add_zero]

private lemma bracket (hT : T.IsMax) (hv : v ∈ T.rootSpace a) (hw : w ∈ T.rootSpace a) :
    ⁅conj v, w⁆ = (-I * ⟪v, w⟫_ℂ) • incl a.val := by
  let d := ⁅conj v, w⁆ - (-I * ⟪v, w⟫_ℂ) • incl a.val
  have hd : d ∈ T.rootSpace 0 := by
    refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
    · simpa using T.lie_root (T.conj_root hv) hw
    · rw [hT.aux_mem_rootSpace_zero, incl_re, incl_im]
      exact ⟨a.prop, zero_mem _⟩
  have he (x : T.h) : ⟪incl x.val, d⟫_ℂ = 0 := by
    unfold d
    rw [inner_sub_right, ← shift, T.mem_rootSpace.mp hv x, inner_smul_left,
      inner_smul_right, incl_inner, real_inner_comm a.val, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    change _ * _ - _ * (⟪a, x⟫_ℝ : ℂ) = _
    ring
  apply sub_eq_zero.mp
  change d = 0
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  obtain ⟨hr, hi⟩ := hT.aux_mem_rootSpace_zero.mp hd
  nth_rw 1 [← d.re_add_im]
  rw [inner_add_left, inner_smul_left, show ⟪incl d.re, d⟫_ℂ = 0 from he ⟨_, hr⟩,
    show ⟪incl d.im, d⟫_ℂ = 0 from he ⟨_, hi⟩, mul_zero, add_zero]

/-- The lowering operator does not kill a weight pairing positively with `a`. -/
private lemma lowering (hT : T.IsMax)
    (hv : v ∈ T.rootSpace a) (hv0 : v ≠ 0)
    (hw : w ∈ T.rootSpace b) (hw0 : w ≠ 0)
    (h : 0 < ⟪b, a⟫_ℝ) : ⁅conj v, w⁆ ≠ 0 := by
  intro hh
  have eq : ⁅conj v, ⁅v, w⁆⁆ = (⟪v, v⟫_ℂ * ⟪b, a⟫_ℝ) • w := by
    rw [leibniz_lie, hh, lie_zero, add_zero, hT.bracket hv hv, smul_lie,
      T.mem_rootSpace.mp hw a, smul_smul]
    congr 1
    linear_combination -⟪v, v⟫_ℂ * ⟪b, a⟫_ℝ * Complex.I_mul_I
  have he := skew v w ⁅v, w⁆
  rw [eq, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at he
  have he' : ‖⁅v, w⁆‖ ^ 2 = -(‖v‖ ^ 2 * ⟪b, a⟫_ℝ * ‖w‖ ^ 2) := by
    apply Complex.ofReal_injective
    push_cast
    exact he
  exact (sq_nonneg ‖⁅v, w⁆‖).not_gt (he'.trans_lt (neg_neg_of_pos (by positivity)))

public lemma aux_sub_root (hT : T.IsMax)
    (ha : a ∈ T.roots) (hb : b ∈ T.roots)
    (hne : b ≠ a) (h : 0 < ⟪b, a⟫_ℝ) : b - a ∈ T.roots := by
  obtain ⟨v, hv, hv0⟩ := T.aux_exists_root ha
  obtain ⟨w, hw, hw0⟩ := T.aux_exists_root hb
  refine T.aux_root (sub_ne_zero.mpr hne) ?_ (hT.lowering hv hv0 hw hw0 h)
  rw [sub_eq_add_neg, add_comm]
  exact T.lie_root (T.conj_root hv) hw

private lemma orth (hT : T.IsMax) (ha : a ∈ T.roots)
    (hv : v ∈ T.rootSpace a) (hv0 : v ≠ 0)
    (hw : w ∈ T.rootSpace a) (h : ⟪v, w⟫_ℂ = 0) : w = 0 := by
  by_contra hw0
  apply hT.lowering hv hv0 hw hw0
    (real_inner_self_pos.mpr (T.aux_mem_roots.mp ha).1)
  rw [hT.bracket hv hw, h, mul_zero, zero_smul]

public lemma aux_finrank_rootSpace (hT : T.IsMax) (ha : a ∈ T.roots) :
    finrank ℂ (T.rootSpace a) = 1 := by
  obtain ⟨v, hv, hv0⟩ := T.aux_exists_root ha
  have : T.rootSpace a = ℂ ∙ v := by
    refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    refine Submodule.mem_span_singleton.mpr ⟨⟪v, w⟫_ℂ / ⟪v, v⟫_ℂ, ?_⟩
    apply sub_eq_zero.mp
    apply hT.orth ha hv hv0 (sub_mem (Submodule.smul_mem _ _ hv) hw)
    rw [inner_sub_right, inner_smul_right,
      div_mul_cancel₀ _ (mt inner_self_eq_zero.mp hv0), sub_self]
  rw [this, finrank_span_singleton hv0]

public lemma aux_no_double (hT : T.IsMax) (ha : a ∈ T.roots) :
    a + a ∉ T.roots := by
  intro hh
  obtain ⟨v, hv, hv0⟩ := T.aux_exists_root ha
  obtain ⟨w, hw, hw0⟩ := T.aux_exists_root hh
  have hp := real_inner_self_pos.mpr (T.aux_mem_roots.mp ha).1
  apply hT.lowering hv hv0 hw hw0 (by rw [inner_add_left]; exact add_pos hp hp)
  refine hT.orth ha hv hv0 ?_ ?_
  · simpa using T.lie_root (T.conj_root hv) hw
  · rw [← shift, lie_self, inner_zero_left]

public lemma aux_triple (hT : T.IsMax) (ha : a ∈ T.roots) :
    ∃ X Y : LieAlg G, ⁅X, Y⁆ = (2 : ℝ) • (T.coroot a).val ∧
      (∀ x : T.h, ⁅x.val, X⁆ = ⟪a, x⟫_ℝ • Y) ∧
      (∀ x : T.h, ⁅x.val, Y⁆ = -⟪a, x⟫_ℝ • X) := by
  have hp := real_inner_self_pos.mpr (T.aux_mem_roots.mp ha).1
  obtain ⟨v, hv, hn⟩ : ∃ v ∈ T.rootSpace a, ‖v‖ ^ 2 = 8 / ⟪a, a⟫_ℝ := by
    obtain ⟨v, hv, hv0⟩ := T.aux_exists_root ha
    let r := Real.sqrt (8 / ⟪a, a⟫_ℝ)
    refine ⟨((r / ‖v‖ : ℝ) : ℂ) • v, Submodule.smul_mem _ _ hv, ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by unfold r; positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv0)]
    exact Real.sq_sqrt (by positivity)
  refine ⟨v.re, -v.im, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have e : ⟪v, v⟫_ℂ = ((8 / ⟪a, a⟫_ℝ : ℝ) : ℂ) := by
      rw [← hn, Complex.ofReal_pow]
      rw [inner_self_eq_norm_sq_to_K]; rfl
    have h := congrArg Complexif.im (hT.bracket hv hv)
    rw [lie_im, conj_re, conj_im, neg_lie, lie_skew, e,
        smul_im, incl_re, incl_im, smul_zero, zero_add,
        Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.neg_im,
        Complex.I_im, Complex.ofReal_re] at h
    rw [lie_neg, coroot, Submodule.coe_smul_of_tower]
    calc
      _ = (-(1 / 2 : ℝ)) • (⁅v.re, v.im⁆ + ⁅v.re, v.im⁆) := by module
      _ = _ := by rw [h]; module
  · simpa using congrArg Complexif.re (T.mem_rootSpace.mp hv x)
  · rw [lie_neg, neg_smul]
    congr 1
    simpa using congrArg Complexif.im (T.mem_rootSpace.mp hv x)

end IsMax

end OAI.LieTheory.Langlands.SubTor
