module
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear

open Module

variable {K ι : Type*} [NormedField K]

/-- Coordinate pivot decomposition of `U` with basis rows bounded by one. -/
structure Pivot (U : Submodule K (ι → K)) where
  key : Fin (finrank K U) → ι
  basis : Basis (Fin (finrank K U)) K U
  repr_apply (x : U) (i) : basis.repr x i = x.1 (key i)
  norm_le (i j) : ‖(basis i).1 j‖ ≤ 1

variable [Finite ι]

private lemma maxBasis {E J : Type*} [AddCommGroup E] [Module K E] [Fintype J]
    (p : ι → E) (sp : ⊤ ≤ Submodule.span K (Set.range p)) (e : Basis J K E) :
    ∃ (b : Basis J K E) (f : J → ι), (∀ j, b j = p (f j)) ∧
      ∀ i j, ‖b.repr (p i) j‖ ≤ 1 := by
  classical
  let b₀ := Basis.ofSpan sp
  let c := b₀.reindex (b₀.indexEquiv e)
  have : ∀ j, c j ∈ Set.range p := fun j => by
    rw [show c j = _ from b₀.reindex_apply _ j]
    exact Basis.ofSpan_subset sp (Set.mem_range_self _)
  choose g hg using this
  have : Nonempty (J → ι) := ⟨g⟩
  obtain ⟨f, hf⟩ := Finite.exists_max (fun f : J → ι => ‖e.det (p ∘ f)‖)
  have hp : 0 < ‖e.det (p ∘ f)‖ := by
    refine lt_of_lt_of_le ?_ (hf g)
    rw [show p ∘ g = ⇑c from funext hg]
    exact norm_pos_iff.mpr (e.isUnit_det c).ne_zero
  have hdet : IsUnit (e.det (p ∘ f)) := isUnit_iff_ne_zero.mpr <| norm_pos_iff.mp hp
  obtain ⟨li, span⟩ := e.is_basis_iff_det.mpr hdet
  let b := Basis.mk li span.ge
  refine ⟨b, f, fun j => ?_, fun i j => ?_⟩
  · simp [b]
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_one, ← norm_mul]
    have h := LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update li span.ge j) (p i)
    change _ * b.repr (p i) j = e.det (Function.update _ _ _) at h
    rw [h, show Function.update (p ∘ f) j (p i) = p ∘ Function.update f j i by
      ext k; by_cases hk : k = j <;> simp [hk]]
    exact hf _

lemma pivot_exists (U : Submodule K (ι → K)) : Nonempty (Pivot U) := by
  let p : ι → Dual K U := fun i => (LinearMap.proj i).comp U.subtype
  have sp : ⊤ ≤ Submodule.span K (Set.range p) := by
    intro x _
    by_contra hx
    obtain ⟨a, ha, hz⟩ := Submodule.exists_le_ker_of_notMem hx
    obtain ⟨v, rfl⟩ := (Module.evalEquiv K U).surjective a
    have hv : v = 0 := by
      ext i
      exact hz (Submodule.subset_span (Set.mem_range_self (f := p) i))
    simp [hv] at ha
  obtain ⟨b, f, hb, hbn⟩ := maxBasis p sp (finBasis K U).dualBasis
  let e := Module.evalEquiv K U
  let c := b.dualBasis.map e.symm
  refine ⟨⟨f, c, fun x i => ?_, fun i j => ?_⟩⟩
  · simp only [c, Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, Basis.dualBasis_repr, hb]; rfl
  · change ‖e (c i) (p j)‖ ≤ 1
    simp only [c, Basis.map_apply, LinearEquiv.apply_symm_apply, Basis.dualBasis_apply]
    exact hbn _ _


def pivot (U : Submodule K (ι → K)) : Pivot U := (pivot_exists U).some

namespace Pivot

variable {U : Submodule K (ι → K)} (p : Pivot U)

omit [Finite ι]

lemma basis_key (i j) : (p.basis j).1 (p.key i) = if i = j then 1 else 0 := by
  rw [← repr_apply]
  simp [Finsupp.single_apply, eq_comm]

lemma norm_basis [Fintype ι] (i) : ‖(p.basis i).1‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr (p.norm_le i)

def cols : Matrix ι (Fin (finrank K U)) K := .of fun j i => (p.basis i).1 j

def pick : Matrix (Fin (finrank K U)) ι K := by
  classical
  exact .of fun i j => if p.key i = j then 1 else 0

@[simp] lemma pick_mulVec [Fintype ι] (x : ι → K) : p.pick.mulVec x = x ∘ p.key := by
  classical
  ext; simp [pick, Matrix.mulVec, dotProduct]

lemma cols_mulVec_pick (x : ι → K) (hx : x ∈ U) :
    p.cols.mulVec (x ∘ p.key) = x := by
  have h := p.basis.sum_repr ⟨x,hx⟩
  simp only [repr_apply] at h
  ext j
  simpa [cols, Matrix.mulVec, dotProduct, mul_comm] using congrArg (fun v : U => v.1 j) h

lemma cols_mulVec_mem (x) : p.cols.mulVec x ∈ U := by
  suffices p.cols.mulVec x = (∑ i, x i • p.basis i).1 from this ▸ Subtype.prop _
  ext; simp [cols, Matrix.mulVec, dotProduct, mul_comm]

lemma norm_pick (i j) : ‖p.pick i j‖ ≤ 1 := by
  classical
  by_cases h : p.key i = j <;> simp [pick, h]

lemma pick_mul_cols [Fintype ι] : p.pick * p.cols = 1 := by
  classical
  ext i j
  simp [Matrix.mul_apply, pick, cols, basis_key, Matrix.one_apply]

lemma key_injective : Function.Injective p.key := by
  intro i j h
  by_contra hij
  have := p.basis_key i j
  rw [_root_.ite_eq_right hij, h, p.basis_key, _root_.ite_eq_left rfl] at this
  exact one_ne_zero this

end Pivot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear
