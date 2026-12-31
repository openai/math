module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleTransfer

/-!
# More on arena windows
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false
@[expose] public section
noncomputable section

open Bichar Set Filter Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

class DiskPastAPI : Prop where
  /-- In a disk with outflow rim, continuation to earlier times. -/
  disk_past {g : Met} {R : ℝ} (H : Setup g 0 R)
      {s : ℝ} {e : Phase} (hr : rad e.1 ≤ R) (hp : e.2 ≠ 0) {t} (ht : t ≤ s) :
    Through g (shell 0 R) s e t

  /-- If there is a limit to forward existence through the disk,
  the ray reaches the rim there. -/
  disk_exit {g : Met} {R : ℝ} (H : Setup g 0 R)
      {s : ℝ} {e : Phase} (hr : rad e.1 ≤ R) (hp : e.2 ≠ 0)
      (ht : ∃ t ≥ s, ¬ Through g (shell 0 R) s e t) :
    ∃ T ≥ s, Through g (shell 0 R) s e T ∧ rad (ray g s e T).1 = R ∧
      ∀ u > T, ¬ Through g (shell 0 R) s e u

namespace Setup
export DiskPastAPI (disk_past disk_exit)
end Setup

namespace Sheet

class ArenaWindowAPI : Prop where
  /-- If target period is limited, a single window around the
  initial center suffices. -/
  recenter {R : ℝ} {h : Hy Sheet} {g : Hy Met} {c : Hy Corr}
      {τ : Hy ℝ} {h₀ : Sheet} {g₀ : Met}
      (hw : ArenaWindow R h g c τ h₀ g₀)
      (ht : ∃ C : ℝ, Ev (∃ P ≤ C, h.Valid g ∧ h.Periodic g P ∧ c.shift P = c))
      (τ' : Hy ℝ) :
    ∃ a : ℝ, ArenaWindow R h g c τ' (h₀.shift a) (Bichar.shift a g₀)

  /-- Constant family. -/
  fixed {h : Sheet} {g : Met} {P R ξ : ℝ} (H : h.Arena g P R ξ) :
    ArenaWindow R h g Corr.unit 0 h g

namespace ArenaWindow
export ArenaWindowAPI (recenter)
end ArenaWindow

namespace Arena
export ArenaWindowAPI (fixed)
end Arena

end Sheet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
