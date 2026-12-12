module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Depth
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds

/-!
# Depth lower bounds during pulse propagation

Basic interface objects:

* `Depth.Supports`: holdings supply depth lower bounds.
* `Params.seedBase`: depth to be assumed on the input.
* `Params.seedDep`: resulting depth at all the main nodes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

/-- Cell holdings are reflected in a depth model. -/
def Probes.Depth.Supports {E : Type} (d : Probes.Depth q E) (V : View Plane E) : Prop :=
  ∀ {K : Cell} {x}, V.center.HoldsOn K x → d.Has (d.ι x) K.support

namespace Resonance.Params

variable (p : Params q)

/-- Probe-depth target for the pulse input. -/
def seedBase (P : Plane) : ℝ :=
  if 1 + p.eta / 4 ≤ P 0 ∧ P 0 ≤ q - p.eta / 4 then p.c * p.psi (P 0)
  else 0

/-- Probe-depth target at every node of degree `i`. -/
def seedDep (i : ℕ) (P : Plane) : ℝ :=
  if 1 + p.eta / 2 ≤ P 0 / i ∧ P 0 / i ≤ q - p.eta / 2 then p.c * i * p.psi (P 0 / i)
  else 0

end Resonance.Params
end OAI.NumberTheory.ExtendedRiemannHypothesis
