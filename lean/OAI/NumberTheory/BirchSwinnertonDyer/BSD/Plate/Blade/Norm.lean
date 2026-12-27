module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Finite
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Blades as normed algebra

Pick an ordered Hamel basis of the covectors; equip the total algebra
with the ℓ¹ norm in the resulting monomial basis. In applications only
the finite-dimensional vector topology matters.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Blade

open Module

variable {E : Type} [AddCommGroup E] [Module ℝ E]

section L1
variable {ι : Type} [LinearOrder ι] (b : Basis ι ℂ (Cov E))

private def size (a : Blade E) : ℝ :=
  ∑ s ∈ ((basis b).repr a).support, ‖(basis b).repr a s‖

private lemma size_eq (a : Blade E) (S) (h : ((basis b).repr a).support ⊆ S) :
    size b a = ∑ s ∈ S, ‖(basis b).repr a s‖ :=
  Finset.sum_subset h (by simp)

private lemma size_add (a c) : size b (a+c) ≤ size b a + size b c := by
  let S := ((basis b).repr a).support ∪ ((basis b).repr c).support
  rw [size_eq b a S Finset.subset_union_left,size_eq b c S Finset.subset_union_right,
      size_eq b (a+c) S (by rw [map_add]; exact Finsupp.support_add),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => by rw [map_add,Finsupp.add_apply]; exact norm_add_le _ _

private lemma size_zero : size b 0 = 0 := by simp [size]

private lemma size_smul (z : ℂ) (a) : size b (z • a) = ‖z‖ * size b a := by
  rw [size_eq b (z • a) ((basis b).repr a).support (by
    intro s hs; simp at hs ⊢; exact hs.2)]
  simp [size,Finset.mul_sum]

private lemma size_sum {α : Type} (S : Finset α) (f : α → Blade E) :
    size b (∑ s ∈ S, f s) ≤ ∑ s ∈ S, size b (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [size_zero]
  | @insert s S h p =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (size_add ..).trans (add_le_add le_rfl p)

private lemma size_mono (s) : size b (mono b s) = 1 := by simp [size]

private lemma size_lin (f : Blade E →ₗ[ℂ] Blade E) (r : ℝ)
    (h : ∀ s, size b (f (mono b s)) ≤ r) (a) :
    size b (f a) ≤ size b a * r := by
  let c := (basis b).repr a
  have e : (∑ s ∈ c.support, c s • basis b s) = a := (basis b).linearCombination_repr a
  conv_lhs => rw [← e,map_sum]
  conv_rhs => rw [size,Finset.sum_mul]
  refine (size_sum ..).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [map_smul,size_smul,basis_apply]
  exact mul_le_mul_of_nonneg_left (h s) (norm_nonneg _)

private lemma size_mul (a c) : size b (a*c) ≤ size b a * size b c := by
  refine size_lin b (LinearMap.mulRight ℂ c) _ (fun s => ?_) a
  change size b (mono b s * c) ≤ _
  rw [← mul_one (size b c)]
  refine size_lin b (LinearMap.mulLeft ℂ _) _ (fun t => ?_) c
  change size b (mono b s * mono b t) ≤ _
  by_cases d : Disjoint s t
  · rw [mono_mul _ d,size_smul,size_mono]
    simp
  · rw [mono_mul_zero _ d,size_zero]
    exact zero_le_one

private lemma size_sep (a) (h : size b a = 0) : a = 0 := by
  apply (basis b).repr.injective
  rw [map_zero]
  ext s : 1
  change (basis b).repr a s = 0
  by_contra g
  exact g (norm_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp h s
      (Finsupp.mem_support_iff.mpr g)))

end L1

variable (E)

/-- A submultiplicative algebra norm for the blade algebra. -/
opaque algebraNorm : {p : RingNorm (Blade E) //
    p 1 = 1 ∧ ∀ (z : ℂ) a, p (z • a) = ‖z‖ * p a} := by
  let b := Free.chooseBasis ℂ (Cov E)
  letI : LinearOrder (Free.ChooseBasisIndex ℂ (Cov E)) :=
    IsWellOrder.linearOrder WellOrderingRel
  exact ⟨{
    toFun := size b
    map_zero' := size_zero b
    add_le' := size_add b
    neg' := fun a => by simpa using size_smul b (-1) a
    mul_le' := size_mul b
    eq_zero_of_map_eq_zero' := size_sep b
  }, show size b 1 = 1 by simpa using size_mono b ∅, size_smul b⟩

instance : NormedRing (Blade E) := (algebraNorm E).val.toNormedRing
instance : NormOneClass (Blade E) := ⟨(algebraNorm E).property.1⟩
instance : NormedAlgebra ℂ (Blade E) where
  norm_smul_le z a := ((algebraNorm E).property.2 z a).le

end BSD.Plate.Blade

namespace BSD.Plate.Blade

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Include continuous covectors. -/
@[expose] def ofCL : (E →L[ℝ] ℂ) →L[ℝ] Blade E := LinearMap.toContinuousLinearMap {
  toFun := fun f => of f.toLinearMap
  map_add' _ _ := map_add of _ _
  map_smul' _ _ := of.map_smul_of_tower _ _
}

lemma ofCL_apply (l : E →L[ℝ] ℂ) : ofCL l = of l.toLinearMap := rfl

/-- Pull as continuous linear map. -/
@[expose] def pullCL (f : E →L[ℝ] F) : Blade F →L[ℝ] Blade E :=
  ((pull f.toLinearMap).toLinearMap.restrictScalars ℝ).toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
lemma pullCL_apply (f : E →L[ℝ] F) (a) : pullCL f a = pull f.toLinearMap a := rfl

lemma contDiff_pullCL (n) : ContDiff ℝ n (pullCL (E := E) (F := F)) := by
  rw [contDiff_clm_apply_iff]
  intro a
  simp only [pullCL_apply]
  induction a using Blade.induction with
  | scalar =>
    simp only [map_smul,map_one]
    exact contDiff_const
  | add _ _ p q =>
    simp only [map_add]
    exact p.add q
  | mul l _ p =>
    simp only [map_mul,pull_of]
    refine ContDiff.mul ?_ p
    exact ofCL.contDiff.comp (contDiff_const (c := l.toContinuousLinearMap) |>.clm_comp contDiff_id)

lemma contDiff_pull (n) :
    ContDiff ℝ n (fun p : (E →L[ℝ] F) × Blade F => pull p.1.toLinearMap p.2) :=
  ((contDiff_pullCL n).comp contDiff_fst).clm_apply contDiff_snd

end BSD.Plate.Blade

end OAI.NumberTheory.BirchSwinnertonDyer
