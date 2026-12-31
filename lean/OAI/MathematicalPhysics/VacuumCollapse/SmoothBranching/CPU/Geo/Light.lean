module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.FullBVP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeVoltage

/-!
# Full crossing ready for kernel processing

Bundles a `FullBVP` (see Ci2) with more specific data identifying
the duration, voltage and optical endpoint charts. All refer to the
same *clean* metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section

open Pass Ultra Param Code Bichar

local notation "ly" => Budget.level YY

/-- Optical on a fixed patch. -/
def Optic (g : Hy Met) (f : Hy Face) : Prop :=
  ∃ ρ : Hy ℝ, Std YY ρ ∧ Ev (0 < ρ ∧ ∀ x, ‖x - f.center‖ ≤ ρ → Optical g f.phase x)

/-- A successful crossing. No requirement of being on a marked wire,
nor of integral slip. -/
structure Bright [Scale] [Built] (n : Hy Node) (g : Hy Met) (δ : Hy ℝ)
    (b : Hy Bow) : Prop where
  mem : Ev (n ∈ circuit.nodes)
  metric : Ev (b.g = g)
  src : SharpFace b.src
  dst : SharpFace b.dst
  opt_src : Optic g b.src
  opt_dst : Optic g b.dst
  delta : δ ≺[ly] 1
  duration : b.r 0 - b.l 0 - t * L ≲[ly] 1
  full : FullBVP b δ (hh ^ (t * bridgeRate n))
  inner : Bow.Inner b 0.1289
  ratio : Bow.Ratio b

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
