module

public import OAI.NumberTheory.BSD.AG.Widths.Basic

/-!
# Linear projection to real widths
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

/-- Entrywise part of the projection (before symmetrizing). -/
def projectEntry (i j : Axis) : ℂ →ₗ[ℝ] ℂ :=
  if i.color = j.color ∧ (i = j ∨ (i.div ∧ j.div)) then
    if i.color = .E then Complex.ofRealAm.toLinearMap.comp Complex.reLm else .id
  else 0

def projectEntries : Width →ₗ[ℝ] Width where
  toFun W := {
    mat := Matrix.of fun i j => projectEntry i j (W i j)
    finite' := by
      obtain ⟨s, t, hs, ht⟩ := W.finite'
      exact ⟨s, t,
        fun i j hi => by simp [hs hi],
        fun i j hj => by simp [ht hj]⟩
  }
  map_add' V W := by
    ext1 i j
    exact map_add (projectEntry i j) (V i j) (W i j)
  map_smul' r W := by
    ext1 i j
    exact map_smul (projectEntry i j) r (W i j)

/-- The real-linear projection to `RealWidth`. Restrict to the allowed
blocks, take real parts where needed, symmetrize. -/
def projectWidth : Width →ₗ[ℝ] Width where
  toFun W := (2 : ℝ)⁻¹ • (projectEntries W + star (projectEntries W))
  map_add' V W := by
    rw [map_add, star_add, add_add_add_comm]
    exact smul_add (2 : ℝ)⁻¹ (_ : Width) _
  map_smul' r W := by
    rw [map_smul, star_smul, star_trivial, ← smul_add r (_ : Width)]
    exact smul_comm (2 : ℝ)⁻¹ r (_ : Width)

lemma projectWidth_def (W : Width) :
    projectWidth W = (2 : ℝ)⁻¹ • (projectEntries W + star (projectEntries W)) :=
  rfl

lemma projectWidth_apply (W : Width) (i j : Axis) :
    projectWidth W i j =
      (2 : ℝ)⁻¹ • (projectEntry i j (W i j) + star (projectEntry j i (W j i))) :=
  rfl

lemma projectWidth_zero (W : Width) {i j : Axis}
    (h : ¬ (i.color = j.color ∧ (i = j ∨ (i.div ∧ j.div)))) :
    projectWidth W i j = 0 := by
  have h' : ¬ (j.color = i.color ∧ (j = i ∨ (j.div ∧ i.div))) := by
    rw [eq_comm (a := j.color), eq_comm (a := j), and_comm (a := j.div = true)]
    exact h
  rw [projectWidth_apply, projectEntry, ite_eq_right h, projectEntry, ite_eq_right h']
  simp

lemma realWidth_projectWidth (W : Width) : RealWidth (projectWidth W) where
  cross := by intro i j ne; exact projectWidth_zero W fun h => ne h.1
  ordinary := by
    intro i j hi ne
    refine projectWidth_zero W ?_
    simp [hi, ne]
  herm := by rw [projectWidth_def, star_smul, star_trivial, star_add, star_star, add_comm]
  real := by
    intro i j hi
    by_cases h : i.color = j.color ∧ (i = j ∨ (i.div ∧ j.div))
    · have hj := h.1.symm.trans hi
      have h' : j.color = i.color ∧ (j = i ∨ (j.div ∧ i.div)) := by
        rw [eq_comm (a := j.color), eq_comm (a := j), and_comm (a := j.div = true)]
        exact h
      rw [projectWidth_apply, projectEntry, ite_eq_left h, ite_eq_left hi, projectEntry, ite_eq_left h', ite_eq_left hj]
      simp
    rw [projectWidth_zero W h]
    rfl

lemma RealWidth.projectEntries_eq {W : Width} (h : RealWidth W) : projectEntries W = W := by
  ext1 i j
  change projectEntry i j (W i j) = W i j
  by_cases he : W i j = 0
  · rw [he, map_zero]
  have hji : W j i ≠ 0 := by
    intro hj
    apply he
    calc
      W i j = star (W j i) := by
        change W i j = (star W) i j
        rw [h.herm]
      _ = 0 := by rw [hj, star_zero]
  have key : i.color = j.color ∧ (i = j ∨ (i.div ∧ j.div)) := by
    refine ⟨Classical.byContradiction fun hc => he (h.cross hc), ?_⟩
    by_cases hij : i = j
    · exact .inl hij
    right
    constructor
    · exact Bool.eq_true_of_not_eq_false fun hi => he (h.ordinary hi hij)
    · exact Bool.eq_true_of_not_eq_false fun hj => hji (h.ordinary hj (Ne.symm hij))
  rw [projectEntry, ite_eq_left key]
  split
  · rename_i hi
    exact Complex.ext rfl (h.real hi).symm
  · rfl

lemma RealWidth.projectWidth_eq {W : Width} (h : RealWidth W) : projectWidth W = W := by
  rw [projectWidth_def, h.projectEntries_eq, h.herm, ← two_smul ℝ, inv_smul_smul₀]
  norm_num

@[simp] lemma projectWidth_projectWidth (W : Width) :
    projectWidth (projectWidth W) = projectWidth W :=
  (realWidth_projectWidth W).projectWidth_eq

end OAI.NumberTheory.BSD
