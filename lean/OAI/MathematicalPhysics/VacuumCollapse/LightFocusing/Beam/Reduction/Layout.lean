module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.AxisOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs

/-!
# Fibers in the evolution system

Coframe and Lorentz connection increments are denoted `e` and `a`.
The spatial part of `e` is weighted in the state by a first-order operator.
We use a covariant exterior derivative `D` against the fixed background
spin connection, omitting the temporal derivative.
Components are in an auxiliary orthonormal spatial basis.
See `Stat.Rf.Sys` for the slot convention.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE

abbrev Leg := Frm (V 4)
abbrev Spin := Frm LorAlg
abbrev LegSp := Sp3 (V 4)
abbrev SpinSp := MaxA
abbrev State := LegSp × SpinSp

/-- Input (a, D e). -/
abbrev In₀ := Spin × Two (V 4)
/-- Input (e, D a). -/
abbrev In₁ := Leg × Two LorAlg
/-- Output for torsion equation. -/
abbrev Out₁ := Two (V 4)
/-- Output for Maxwell extraction and damping addition. -/
abbrev Out₀ := SpinSp × HP

abbrev I := Idx State

/-- The index set `L` is for a trivial bundle receiving the order −1 slot
(the coframe increment). -/
abbrev layout (L : Type) [Fintype L] : Stat.Rf.Indices where
  L := L
  U₀ := Idx In₀
  U₁ := Idx In₁
  V₀ := Idx Out₀
  V₁ := Idx Out₁
  Damp := Bool
  Energy := (Bool ⊕ Bool) × I
  Diss := Bool × I

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
