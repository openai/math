module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Channels

/-!
# Constraint changes on a tube (EAux)

For repairing the auxiliary wave one treats the change of operator on
general test fields as a small forcing. All changes are computed on the
phase circle, using shifted waveforms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Tube

set_option autoImplicit false

@[expose] public noncomputable section

open ER

variable (g : Tube)

/-- Multiply the ambient acceleration equation by depth times this
factor to set up a linearization on the tube. -/
def ν (x : X 4) : ℝ :=
  g.base.normFactor g.base.G (g.emb x)

variable (s : Span)

/-- Write a periodic amplitude for the constraint variable as a single
covector field in the ambient chart. -/
def putC (v : X 4 × ℝ → X 4) (ψ : ℝ) (y : X 4) : X 4 :=
  let x := g.back y
  v (x, x 0 / s.lam + ψ)

/-- Change in tension (constraint itself). -/
def tension (Q : Fields) (z : X 4 × ℝ) : X 4 :=
  let ψ := z.2 - z.1 0 / s.lam
  (g.base.frozen.C (g.base.G + g.wave s Q ψ) -
    g.base.frozen.C g.base.G) (g.emb z.1)

/-- Negative change in the constraint-wave operator, applied to a test field.
Scaled by depth and the host factor `ν`. -/
def opDiff (Q : Fields) (v : X 4 × ℝ → X 4) (z : X 4 × ℝ) : X 4 :=
  let ψ := z.2 - z.1 0 / s.lam
  let r := g.putC s v ψ
  (s.d (z.1 3) * g.ν z.1) •
    ((g.base.Q g.base.G r - g.base.Q (g.base.G + g.wave s Q ψ) r) (g.emb z.1))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Tube
