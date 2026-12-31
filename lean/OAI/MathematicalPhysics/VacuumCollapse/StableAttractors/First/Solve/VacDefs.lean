module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Damp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Params

/-!
# Vacuum smoothing criterion

Solver input and output vocabulary for [V] C4; vacuum means no gas,
still allowing stress on the cap. See `Vac`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

open Red

/-- Disk of solutions to `T=0`, continuous, with fixed-order regularity and
reduction conditions (`Dock`, `Safe`). Plus linear solvability (low level)
for smooth targets. Input to smoothing; will require also `Damps` on the disk.

`e`, `d`: cap thresholds as in `Anchor`. Cell stress can be a command
(with narrow support, threshold `lip`). -/
structure Rough (p k : ℕ) (e d : ℝ) (x : X 4 → Cell) (bg : X 4 → Met) : Prop where
  gap : e < lip
  cont : Gear.ContinuousOn k (fuel p) x cube
  cont_bg : Gear.ContinuousOn k (fuel p) bg cube
  each (t) : t ∈ cube →
    let a : Anchor := ⟨e, d, bg t⟩
    Gear.Has k (fuel p) (x t) ∧
    Temp (x t).g ∧
    (x t).Allowed true lip ∧
    T a.ref (x t) = 0 ∧
    (∃ K, Dock p k a K) ∧
    (∃ K, Safe k a.ref (x t).g K) ∧
    ∀ f : Met, f.Symm → Gear.C ⊤ f → Gear.Periodic k f →
      ∃ h, Cell.Allowed true lip h ∧ Gear.Has k 30 h ∧ dT a.ref (x t) h = f

/-- Disk of solutions now as frames (actual cap stress, wider support, threshold `e`).
Higher but finite regularity `H`; Lipschitz disk at fixed order `n`. Still with
reduction conditions, and linear solvability for conserved targets at level `n`. -/
structure SmoothDisk (n H k : ℕ) (e d : ℝ) (y : X 4 → Frame) : Prop where
  lip_est : ∃ C : ℝ, ∀ t ∈ cube, ∀ t' ∈ cube,
    Gear.norm k n (y t - y t') ≤ C * ‖t - t'‖
  each (t) : t ∈ cube →
    Gear.Has k H (y t) ∧
    Temp (y t).g ∧
    (y t).Allowed true e ∧
    (y t).err = 0 ∧
    (∃ bg : Met,
      let a : Anchor := ⟨e, d, bg⟩
      (∃ K, Dock H k a K) ∧ (∃ K, Safe k a.ref (y t).g K)) ∧
    ∀ f : Met, f.Symm → Gear.Has k n f → D (y t).g f = 0 →
      ∃ h : Frame, h.Allowed true e ∧ Gear.Has k n h ∧ (y t).derr h = (f, 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
