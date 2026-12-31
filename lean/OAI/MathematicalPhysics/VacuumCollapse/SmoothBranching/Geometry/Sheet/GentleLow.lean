module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleTransfer

/-!
# Local version of weak comparison for labels

Here the comparisons can be just in a neighborhood of the sheet
(and the model ray in question); we require neither a shell nor that
all backward rays stay in the comparison region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
@[expose] public section
noncomputable section

open Bichar Set Filter Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- A window with labels. -/
structure LabelWindow (h : Hy Sheet) (g : Hy Met) (c : Hy Corr) (τ : Hy ℝ)
    (h₀ : Sheet) (g₀ : Met) (U : Set (V 4)) : Prop where
  labeling : ∃ P ξ, h₀.Labeling g₀ P ξ
  window : Window g c τ g₀ h₀ U
  tracks : Tracks 1 (h.corrected c) τ h₀

/-- Windows around every time center. -/
structure Low (h : Hy Sheet) (g : Hy Met) (c : Hy Corr) : Prop where
  target : Ev (∃ P ξ, h.Labeling g P ξ ∧ c.shift P = c)
  freeze : ∀ τ : Hy ℝ, ∃ h₀ g₀ U, LabelWindow h g c τ h₀ g₀ U

class GentleLowAPI : Prop where
  /-- For bounded periods it suffices to give one window. -/
  low {h : Hy Sheet} {g : Hy Met} {c : Hy Corr}
      {τ : Hy ℝ} {h₀ : Sheet} {g₀ : Met} {U} (hw : LabelWindow h g c τ h₀ g₀ U)
      (ht : ∃ B : ℝ, Ev (∃ P ≤ B, ∃ ξ, h.Labeling g P ξ ∧ c.shift P = c)) :
    Low h g c

  /-- Near starts in basin: approach and label conclusions.
  Here the negative `R` argument of `Tail` just switches off the `short`
  field (shell empty), as we have no shell information. -/
  local_tail {h : Hy Sheet} {g : Hy Met} {c : Hy Corr} (H : Low h g c)
      {τ : Hy ℝ} {h₀ : Sheet} {g₀ : Met} {U} (hw : LabelWindow h g c τ h₀ g₀ U)
      {s : Hy ℝ} {e : Hy Phase} {s₀ : ℝ} {e₀ : Phase}
      (ha : RayHere h₀ g₀ U s₀ e₀) (hs : Near (𝓝 s₀) (s - τ)) (he : Near (𝓝 e₀) e) :
    Ev (h.Approaches g s e) ∧ Tail (-1) h g c τ h₀ g₀ s e s₀ e₀

  /-- An eternal future spent infinitesimally close forces
  membership in the lifted sheet. -/
  sticks {h : Hy Sheet} {g : Hy Met} {c : Hy Corr} (H : Low h g c)
      {s : Hy ℝ} {e : Hy Phase}
      (lives : Ev (∀ t ≥ s, Lives g s e t))
      (near : ∀ t : Hy ℝ, Ev (s ≤ t) → Near (𝓝 0) (h.defect t (pRay g s e t))) :
    Ev (h.defect s (normed e) = 0)

namespace LabelWindow
export GentleLowAPI (low)
end LabelWindow

namespace Low
export GentleLowAPI (local_tail sticks)
end Low

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
