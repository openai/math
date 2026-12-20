module

public import OAI.NumberTheory.BSD.AG.FMat.GramTop
public import OAI.NumberTheory.BSD.AG.Widths.Gram
public import OAI.NumberTheory.BSD.C12.QBasis

@[expose] public section
noncomputable section
open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C13

structure Lamp where
  lam : Axis
  refs : Scope
  lam_notMem : lam ∉ refs
  mark : Axis → Fin 4
  surj : ∀ q, ∃ i ∈ refs, mark i = q

namespace Lamp

variable (l : Lamp)

def scope : Scope := {l.lam} ∪ l.refs

def vec (s : ℍ) (i : Axis) : ℍ :=
  if i = l.lam then s else if i ∈ l.refs then qb (l.mark i) else 0

/-- Gram evaluation. -/
def g (s : ℍ) : Width →ₗ[ℝ] ℝ := gram (l.vec s)

lemma lam_mem : l.lam ∈ l.scope := by simp [scope]

lemma refs_sub : l.refs ⊆ l.scope := Finset.subset_union_right

@[simp] lemma vec_lam (s : ℍ) : l.vec s l.lam = s := by simp [vec]

lemma vec_ref (s : ℍ) {i : Axis} (hi : i ∈ l.refs) : l.vec s i = qb (l.mark i) := by
  have : i ≠ l.lam := by rintro rfl; exact l.lam_notMem hi
  simp [vec, this, hi]

lemma vec_of_notMem (s : ℍ) {i : Axis} (hi : i ∉ l.scope) : l.vec s i = 0 := by
  simp only [scope, Finset.mem_union, Finset.mem_singleton, not_or] at hi
  simp [vec, hi]

lemma g_of_refs (s t : ℍ) {W : Width} (hW : W.In l.refs) : l.g s W = l.g t W := by
  apply gram_congr hW
  intro i hi
  rw [l.vec_ref s hi, l.vec_ref t hi]

lemma g_restrict (s : ℍ) (W : Width) :
    l.g s (W.restrict l.scope l.scope) = l.g s W :=
  gram_restrict_of_zero W (fun _ => l.vec_of_notMem s)

lemma g_outer_row (s : ℍ) (i : Axis) :
    l.g s (FMat.outer i.row) = ‖l.vec s i‖ ^ 2 :=
  gram_outer_row ..

@[simp] lemma g_outer_lam (s : ℍ) : l.g s (FMat.outer l.lam.row) = ‖s‖ ^ 2 := by
  rw [l.g_outer_row, l.vec_lam]

lemma g_outer_ref (s : ℍ) {i : Axis} (hi : i ∈ l.refs) :
    l.g s (FMat.outer i.row) = 1 := by
  rw [l.g_outer_row, l.vec_ref s hi, qb.norm_eq_one, one_pow]

lemma g_crossW_row (s : ℍ) (i j : Axis) :
    l.g s (crossW i.row j.row) = 2 * ⟪l.vec s i, l.vec s j⟫ :=
  gram_crossW_row ..

lemma continuous_vec : Continuous l.vec := by
  refine continuous_pi fun i => ?_
  unfold vec
  by_cases h : i = l.lam
  · simpa only [ite_eq_left h] using (continuous_id' : Continuous (fun s : ℍ => s))
  · simp only [ite_eq_right h]
    exact continuous_const

lemma continuous_g (W : Width) : Continuous (fun s => l.g s W) :=
  (continuous_gram W).comp l.continuous_vec

end Lamp
end OAI.NumberTheory.BSD.C13
