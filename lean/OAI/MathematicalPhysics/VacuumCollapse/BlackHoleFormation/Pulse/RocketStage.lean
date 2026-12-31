module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Join
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Cell

/-!
# Stages and reachability

A stage covers an entire prefix of a pulse experiment starting with its
interface to the old solution. We concatenate actual stages to actual
short pulses and quiet intervals. Passing to smooth limits at seams
*between* pulses suffices, so we express the iteration property as
`Series` at such quiet cuts. No single coordinate system is tasked with
holding a uniform limit across pulses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri Block Edge
open scoped Topology

/-- Stationary near the corner, with incoming datum throughout the face. -/
def Cargo.face (c : Cargo) : Face where
  mass _ := c.ε
  third := 0
  psi := c.inlet.left

/-- Affine dependence in the amplitude parameter. -/
def Block.Cue.IsAffine (d : Cue Param) : Prop := ∀ (b : ℝ) y z,
  d.S (b,y) z = d.S (0,y) z + b * (d.S (1,y) z - d.S (0,y) z)

/-- Fix the auxiliary parameters of a cue. -/
def Block.Cue.atChoice {E : Type} (d : Cue (Param × E)) (u : E) : Cue Param :=
  d.reindex (fun p => (p,u))

namespace Rocket

structure Stage where
  cargo : Cargo
  cue : Cue Param
  cell : Cell Param
  face : Param → Face
  front : Param → Front

structure Stage.Valid (s : Stage) (B : Set Cargo) (k : ℕ) (K : Set Param := params) : Prop where
  mem : s.cargo ∈ B
  good : s.cargo.Good k
  composed : s.cargo.Composed
  start : s.cue.start = (1, 0)
  plays : s.cell.Valid k K s.cue (fun _ => s.cargo.face) s.face
  small : s.cell.Small s.cue
  rides : s.cell.Rides s.cue K (fun _ => Front.seed s.cargo.edge) s.front

/-- A quiet cut reachable as a smooth limit, for a class `B` of cargos.
There is no convergence requirement on the cargos, top functions,
advanced-time lengths etc.; only the output face and front need to
converge. -/
structure Series (B : Set Cargo) (K : Set Param) (k : ℕ) (a : Shift) (W : ℝ)
    (x : Param → Face) (f : Param → Front) (s : ℕ → Stage) : Prop where
  valid : ∀ᶠ i in atTop, (s i).Valid B k K ∧
    (s i).cue.finish = a ∧ (s i).cell.top (s i).cue.T = W
  approx : Face.Approximates k K W a atTop (fun i => (s i).face) x
  front : ∀ p ∈ K, Front.Tends k atTop (fun i => (s i).front) f p

/-- Exact identities tracked when adding a cue d with the energy
of j. No convergence. -/
structure Stage.Changes (s t : Stage) (K : Set Param) (d j : Cue Param) : Prop where
  cargo : t.cargo = s.cargo
  cue : t.cue = s.cue.concat d
  mass : ∀ᶠ p in 𝓝ˢ K, ∀ u : Q, u ≠ 0 →
    (t.face p).mass u = ((s.face p).jump j p).mass u

end Rocket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
