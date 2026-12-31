module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterLabel
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.DeriveFintype

/-!
# Helicity amplitudes at a port

We choose sign convention so that rotating polarization by a right-handed
angle θ about the propagation direction acts by exp(2iθ) on the positive
helicity basis tensor (e₁ - i e₂)⊗(e₁ - i e₂). The negative basis is
its conjugate. Amplitudes at positive frequency are two independent
complex numbers.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency.types false in
inductive Hel
  | pos
  | neg
deriving DecidableEq, Inhabited, Fintype

def Hel.flip : Hel → Hel
  | .pos => .neg
  | .neg => .pos

abbrev Amp := Hel → ℂ

namespace Tx

/-- Central weight of positive-frequency wire transmission at each
helicity, **not** including the time gain. -/
def coeff (m : Tx) (h : Hel) : ℂ :=
  let z : ℂ := ⟨m.R 0 0, m.R 1 0⟩
  (if h = .pos then z else star z)^2 / Real.sqrt m.A.det

def send (m : Tx) (f : X 3 → Amp) (y : X 3) : Amp :=
  fun h => m.coeff h * f (m.back y) h

end Tx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
