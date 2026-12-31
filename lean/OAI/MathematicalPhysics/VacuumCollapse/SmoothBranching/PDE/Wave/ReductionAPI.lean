module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic

/-!
# Interface for the first-order symmetric reduction of a wave equation

The quasilinear wave theory is obtained via a reduction to a symmetric
hyperbolic system. This file gives the interface for that reduction step.
We encode a wave unknown and its gradient as a state `(u,w)`. The state
satisfies a symmetric system with a fixed inner product. The purpose of
encoding the gradient (rather than taking the coordinate derivatives
themselves) is precisely to have this *constant* inner product. Fiberwise
smoothness of all changes of state is important for Sobolev estimates.
In addition to the state, both equations allow external fields ("parameters").

Given initial data for the wave equation, one can take the corresponding
state as initial data for the symmetric system. For obtaining wave solutions
it's crucial that solving the system does not lose the gradient constraint:
`Reduction.recover`.

No Sobolev estimates are needed in
the reduction proof itself.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave

set_option autoImplicit false
noncomputable section

open Set
open scoped ContDiff

variable {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Displacement and encoded gradient. -/
abbrev State (E : Type) := E × (Fin 4 → E)

/-- External fields for the symmetric system: wave external fields, their
gradients, and target residual. -/
def pack (p : V 4 → P) (r : V 4 → E) (x : V 4) : State P × E :=
  ((p x, grad p x), r x)

/-- Data and properties of the symmetric reduction of the wave equation. -/
structure Reduction (W : Wave P E) where
  S : SymSystem (State P × E) (State E)
  dom : ∀ p v, (p, v) ∈ S.dom ↔ (p.1.1, v.1) ∈ W.dom
  /-- Encode the gradient given parameter and displacement. -/
  enc : (P × E) × (Fin 4 → E) → Fin 4 → E
  dec : (P × E) × (Fin 4 → E) → Fin 4 → E
  enc_smooth : ContDiffOn ℝ ∞ enc (W.dom ×ˢ univ)
  dec_smooth : ContDiffOn ℝ ∞ dec (W.dom ×ˢ univ)
  dec_enc (z : P × E) (hz : z ∈ W.dom) (d : Fin 4 → E) :
    dec (z, enc (z, d)) = d
  enc_dec (z : P × E) (hz : z ∈ W.dom) (w : Fin 4 → E) :
    enc (z, dec (z, w)) = w
  /-- Lift a residual error into the symmetric system. -/
  lift : P × E → E →L[ℝ] State E
  lift_smooth : ContDiffOn ℝ ∞ lift W.dom
  /-- Residual identity for a trial solution of the wave equation. -/
  resid {p : V 4 → P} {u : V 4 → E} (r : V 4 → E) {x : V 4}
    (hp : ContDiffAt ℝ 1 p x) (hu : ContDiffAt ℝ 2 u x)
    (hx : (p x, u x) ∈ W.dom) :
    S.resid (pack p r) (fun y => (u y, enc ((p y, u y), grad u y))) x =
      lift (p x, u x) (W.resid p u x - r x)
  /-- With initial gradient constraint, a solution of the symmetric system
  recovers a solution of the wave equation. -/
  recover {a b τ : ℝ} (hτ : τ ∈ Ioo a b) {p : V 4 → P} {r : V 4 → E}
    {v : V 4 → State E} (hp : ContDiffOn ℝ 1 p (slab (Ioo a b)))
    (hv : ContDiffOn ℝ 2 v (slab (Ioo a b))) (hpp : PerOn (Ioo a b) p)
    (hvp : PerOn (Ioo a b) v) (hr : ContinuousOn r (slab (Ioo a b)))
    (hw : ∀ x ∈ slab (Ioo a b), (p x, (v x).1) ∈ W.dom)
    (hd : ∀ x : V 4, x 0 = τ → ∀ i : Fin 3,
      dec ((p x, (v x).1), (v x).2) i.succ = pd i.succ (fun y => (v y).1) x)
    (hres : EqOn (S.resid (pack p r) v) 0 (slab (Ioo a b))) :
    EqOn (fun x => dec ((p x, (v x).1), (v x).2)) (grad (fun y => (v y).1))
      (slab (Ioo a b)) ∧
    EqOn (W.resid p (fun y => (v y).1)) r (slab (Ioo a b))

class ReductionAPI : Prop where
  exists_reduction {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Wave P E) : Nonempty (Reduction W)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave
