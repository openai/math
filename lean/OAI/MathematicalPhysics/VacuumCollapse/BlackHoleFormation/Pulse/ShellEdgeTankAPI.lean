module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ShellEdgeTank
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectTemplate

/-!
# Interface for the edge data at the end of a tank
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false
noncomputable section

namespace Edge
open SmoothBranching

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Optics

def patterns {N : ℕ} (S : ℝ × V N → Slice) : Patterns N where
  f z := (S z.1).edge z.2
  A z := (S z.1).address z.2

def _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank.patterns (T : Tank) (a : V 3) (f : Front) (C : Param → Chest) :
    Patterns 3 :=
  Edge.patterns fun p => T.slice a f (C p)

class TankAPI : Prop where
  reg {k : ℕ} (hk : 9 ≤ k) {Z : ℝ} (hZ : 5 ≤ Z)
    {T : Tank} {i : Inlet} {C : Param → Chest} (hr : T.Runs k Z i C)
    {w : V 3 → ℝ} (hw : ∀ n, rad n = 1 → 0 < w n ∧ ContDiffAt ℝ 9 w n)
    {δ : ℝ} {a : V 3}
    (hs : T.Rides Z δ a (.seed w) C) :
      (T.patterns a (.seed w) C).Reg

  /-- Edge stability on perturbing the family in the compact tank,
  under interior field and incoming front convergence. -/
  stable {k : ℕ} {Z : ℝ} (hZ : 5 ≤ Z)
    {T : Tank} {i : Inlet} {C : Param → Chest} (hr : T.Runs k Z i C)
    {w : V 3 → ℝ} (hw : ∀ n, rad n = 1 → 0 < w n)
    {δ : ℝ} {a : V 3}
    (hs : T.Rides Z δ a (.seed w) C)
    {ι : Type} {l : Filter ι} {ws : ι → V 3 → ℝ} {Cs : ι → Param → Chest}
    (hedge : ∀ n, rad n = 1 → TendsCAt 9 l ws w n)
    (hu : ∀ p ∈ params, ∀ z ∈ (T.box Z).set, 0 < z.w →
      TendsCAt 9 l (fun j y => (Cs j y.1).u y.2) (fun y => (C y.1).u y.2) (p,z))
    {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ j in l,
        T.Rides Z δ a (.seed (ws j)) (Cs j) ∧
        (T.patterns a (.seed (ws j)) (Cs j)).Close (T.patterns a (.seed w) C) ε

end Edge

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
