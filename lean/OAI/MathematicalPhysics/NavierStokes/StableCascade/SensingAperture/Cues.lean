module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SimultaneousObservation.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Basic


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Aperture label coordinates and triplet requests for both sorts of markers. -/
structure Cues (C : SimultaneousObservation.Params) where
  /-- Cell length divided by aperture unit. -/
  H : 𝓡
  /-- Anisotropy matrix with determinant one (includes rotation,
  slot to CO axes). -/
  axes : AsymptoticMatrix3
  /-- Receiving marker. -/
  rx : Ultra C.Row → AsymptoticVector3
  /-- Sending marker. -/
  tx : Ultra C.ColIx → AsymptoticVector3
  /-- Triplets that are required to calibrate to rank three. -/
  rx3 : (Fin 3 → Ultra C.Row) → Prop
  tx3 : (Fin 3 → Ultra C.ColIx) → Prop

namespace Cues
variable {C : SimultaneousObservation.Params} (c : Cues C)

abbrev lin : AsymptoticMatrix3 := c.H • c.axes

/-- Cell offset to label. -/
def label (z u : AsymptoticVector3) : AsymptoticVector3 := z + c.lin *ᵥ u

/-- Matrix of the affine packet booking in aperture coordinates. -/
def frame (l : Lease) (z : AsymptoticVector3) (t : 𝓡) : AsymptoticMatrix3 := l.jac z t * c.lin

def point (l : Lease) (z : AsymptoticVector3) (t : 𝓡) (u : AsymptoticVector3) : AsymptoticVector3 :=
  l.place z t (c.label z u)

lemma point_eq (l : Lease) (z : AsymptoticVector3) (t : 𝓡) (u : AsymptoticVector3) :
    c.point l z t u = l.X t z + c.frame l z t *ᵥ u := by
  simp only [point, Lease.place, label, add_sub_cancel_left, Matrix.mulVec_mulVec, frame]

variable [Params] [FarApart]

structure Caps : Prop where
  lower : V (-0.66667) ≤ ‖c.H‖
  upper : ‖c.H‖ ≤ V (-0.66666)
  det : c.axes.det = 1
  norm : ‖c.axes‖ ≤ Q 2
  ni_rx : NearlyInternal c.rx
  ni_tx : NearlyInternal c.tx
  domain_rx : ∀ i, c.rx i ∈ a.domain
  domain_tx : ∀ j, c.tx j ∈ a.domain
  apart : ∀ i j, Q (-2) ≤ ‖c.rx i - c.tx j‖

end Cues

/-!
## Clustered marker layouts

The aperture labels of the packets form interpolation clusters (IV §CA.1).
Here is what we need from the marker layout besides the basic
`SensingAperture.Cues.Caps`.

Use cubic tensor-product interpolation nodes with a common pitch
(up to an axis sign for convenience in the dyadic packing).
There is one cluster at each point in a less fine `MaterialKernel.Grid`.
We commit one triple of markers per node.
-/

namespace Cues

abbrev Node := Fin 3 → Fin 4

variable [Params]

abbrev spacing : 𝓡 := cpowN (-0.665 * vp)

def step : AsymptoticVector3 := ![spacing, spacing, -spacing]

def node (x : AsymptoticVector3) (q : Node) : AsymptoticVector3 := x + fun i => step i * (q i).val

variable [FarApart]

/-- Grid and marker clusters, for one side of the rank test. -/
structure Arrayed {I : ℕ → Type}
    (site : Ultra I → AsymptoticVector3) (triple : (Fin 3 → Ultra I) → Prop) (sign : 𝓡) where
  grid : MaterialKernel.Grid
  pick : Node → Fin 3 → AsymptoticVector3 → Ultra I
  ni : ∀ q j, NearlyInternal (pick q j ∘ grid.loc)
  valid : grid.Valid a sign
  chosen : ∀ q, ∀ x ∈ grid.sites, triple (fun j => pick q j x)
  close : ∀ q j, ∀ x ∈ grid.sites, ‖site (pick q j x) - node x q‖ ≤ V (-0.666)

structure Clustered {C : SimultaneousObservation.Params} (c : Cues C) : Prop extends c.Caps where
  receiver : Nonempty (Arrayed c.rx c.rx3 1)
  emitter : Nonempty (Arrayed c.tx c.tx3 (-1))

end Cues
end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
