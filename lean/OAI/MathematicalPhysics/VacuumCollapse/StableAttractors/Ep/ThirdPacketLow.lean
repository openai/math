module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

/-!
# Low projection and polynomial extension (EPacket)

Recall that frames are in aligned coordinates centered spatially at
`Cyl.focus`. Allow an origin for compatibility with the centering
at printing. By `pole` we refer to the central spatial ray state.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Packet PS Source

variable [Epoch]

/-- Scope for P packets. -/
def pScope : Scope := ⟨K, p⟩

/-- Scope for Q probes. -/
def qScope : Scope := ⟨K, q⟩

namespace FVec

/-- Phase evaluation at coordinates centered at an event. -/
def testAt (o : X 4) (u : Stage) : Z4 :=
  (o + X.cons 0 (u.1 - Cyl.focus), (Source.lift u).2)

/-- Given a principal phase and Weyl order-zero term, project their low
coefficients. On Weyl matrix we read first column only; this is
sufficient on `Glass.pol` matrices. -/
def project (o : X 4) (p₀ : Z4 → ℝ)
    (b : Z4 → Matrix (Fin 2) (Fin 2) ℝ) : FVec :=
  let z := b (testAt o pole)
  .record ⟨Source.read cfg (fun u => -p₀ (testAt o u)), z 1 0 / 2⟩ (z 0 0)

/-- Low coefficients of back action. -/
def back (G : Glass) (W : Change) (o : X 4) : FVec :=
  project o (G.phase W) (G.sub W)

variable (F : FVec)

/-- Triangular polynomial field; see also `Source.write`. -/
def field (c x : X 3) : X 3 :=
  let y := x - c
  X.cons (F.frame.1.slope * y 0 + F.frame.1.graph (X.tail y))
    (F.frame.1.angular (X.tail y))

def phase (c : X 3) (z : Z3) : ℝ := z.2 ⬝ᵥ F.field c z.1

def left (c x : X 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Glass.pol (F .scalar - (jac (F.field c) x).tr / 2) (F .spin)

/-- Left symbol of the low frame at field center c (usually focus or 0).
Quantizes minus Lie derivative on half-densities + spin and scalar.
Here h=1. -/
def lo (c : X 3) (z : Z3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I * (F.phase c z : ℂ)) • 1 + cx (F.left c z.1)

end FVec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
