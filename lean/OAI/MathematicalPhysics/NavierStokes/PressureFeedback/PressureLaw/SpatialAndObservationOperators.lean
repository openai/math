module

public import OAI.Analysis.AsymptoticField.SpatialIntegral.Change
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.LocalPressureToolbox

/-!
# Spatial and observation operators

This gives formulas in labels (for both shots and vie): Piola divergence,
its horizontal implementation on reduced tensors, observations for
reduced commands, and the residual form of the reduced dynamics.

Also the spatial gate operator used to pass from one station to another.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

namespace Shot

variable (s : Shot)

def grad (f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ((s x).F⁻¹)ᵀ *ᵥ cgrad univ f x

def jac (f : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  jacobianWithin univ f x * (s x).F⁻¹

/-- Physical row divergence, in Piola form. -/
def div (S : AsymptoticVector3 → AsymptoticMatrix3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (s.density x)⁻¹ • ∑ i, dirDerivWithin univ (asymptoticUnitVec i)
    (fun y => s.density y • (S y * ((s y).F⁻¹)ᵀ).col i) x

/-- Horizontal derivative implementation, for reduced stresses. -/
def divT (W : AsymptoticVector3 → AsymptoticMatrix3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  let flux i y := s.density y • (W y * (s y).L.G).col i
  (s.density x)⁻¹ • (dirDerivWithin univ (asymptoticUnitVec 0)
    (flux 0) x + dirDerivWithin univ (asymptoticUnitVec 1) (flux 1) x)

/-- Physical gradient paired with a reduced stress. -/
def watch (W : AsymptoticVector3 → AsymptoticMatrix3)
    (z : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : 𝓡 :=
  let test i := (W x * (s x).L.G).col i ⬝ᵥ dirDerivWithin univ (asymptoticUnitVec i) z x
  test 0 + test 1

/-- The instantaneous reduced command associated to a direction. -/
def lead (u : AsymptoticVector3 → AsymptoticVector3)
    (c : AsymptoticVector3 → Duo) (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  (s x).L.attack (u x) (c x)

variable (Ω : Set AsymptoticVector3)

section
variable {E : Type} [NormedAddCommGroup E]

/-- Transport out of labels along Y. -/
def push (f : AsymptoticVector3 → E) : AsymptoticVector3 → E :=
  chartPush Ω s.Y f

variable {E₀ : ℕ → Type} [Model E E₀] [NormedSpace 𝓡 E]

/-- Physical volume integral, computed in labels. -/
def vol (f : AsymptoticVector3 → E) : E :=
  spaceIntegral (Ω.indicator fun x => s.density x • f x)
end

def leray (m : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  NearlyInternal.cLeray (s.push Ω m) (s.Y x)

/-- Transfer: remove the principal order-zero action on vertical oscillations. -/
def tr (m : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  s.leray Ω m x - (s x).L.proj *ᵥ m x

end Shot

namespace Vie

variable (g : Vie)

def grad (f : FieldOn 𝓡) (p : Event) : AsymptoticVector3 :=
  (g.shot p.1).grad (slice f p.1) p.2

def jac (f : FieldOn AsymptoticVector3) (p : Event) : AsymptoticMatrix3 :=
  (g.shot p.1).jac (slice f p.1) p.2

def div (f : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticVector3 :=
  (g.shot p.1).div (slice f p.1) p.2

def divT (f : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticVector3 :=
  (g.shot p.1).divT (slice f p.1) p.2

def watch (W : FieldOn AsymptoticMatrix3) (z : FieldOn AsymptoticVector3) (p : Event) : 𝓡 :=
  (g.shot p.1).watch (slice W p.1) (slice z p.1) p.2

/-- Test a response. -/
def listen (a e : 𝓡) (W : FieldOn AsymptoticMatrix3)
    (z : FieldOn AsymptoticVector3) : AsymptoticVector3 → 𝓡 :=
  interval a e (g.watch W z)

/-- Observation using a sensor-side program (with anchor e). -/
def readout (a e : 𝓡) (u : AsymptoticVector3 → AsymptoticVector3)
    (c : FieldOn Duo) (z : FieldOn AsymptoticVector3) : AsymptoticVector3 → 𝓡 :=
  g.listen a e (g.L.cmd e u c) z

def force (v : FieldOn AsymptoticVector3)
    (W : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticVector3 :=
  g.B p *ᵥ v p - g.divT W p

variable (Ω : Set AsymptoticVector3)

def leray (m : FieldOn AsymptoticVector3) (p : Event) : AsymptoticVector3 :=
  (g.shot p.1).leray Ω (slice m p.1) p.2

def tr (m : FieldOn AsymptoticVector3) (p : Event) : AsymptoticVector3 :=
  (g.shot p.1).tr Ω (slice m p.1) p.2

/-- Reduced velocity from incident Q and reduced state m. -/
def vo (Q m : FieldOn AsymptoticVector3) : FieldOn AsymptoticVector3 :=
  Q + g.tr Ω m

variable (a : 𝓡)

/-- Reduced vacuum displacement to be read. -/
def response (Q m : FieldOn AsymptoticVector3) : FieldOn AsymptoticVector3 :=
  g.L.bay a (g.vo Ω Q m)

/-- Primitive residual of the state equation. -/
def residue (Q m : FieldOn AsymptoticVector3)
    (W : FieldOn AsymptoticMatrix3) : FieldOn AsymptoticVector3 :=
  m - g.L.passive a (g.force (g.vo Ω Q m) W)

end Vie

/-- Iterated commutation on fields by a scalar multiplier w. -/
def ad {X E F : Type} [SMul 𝓡 E] [SMul 𝓡 F] [Sub F]
    (w : X → 𝓡) (T : (X → E) → X → F) : ℕ → (X → E) → X → F
  | 0 => T
  | j + 1 => fun f x => w x • ad w T j f x - ad w T j (fun y => w y • f y) x

namespace Shot

variable (s : Shot) (Ω : Set AsymptoticVector3)

/-- Raw transmission from channel R to channel W (both reduced tensor
coefficients). -/
def raw (R W : AsymptoticVector3 → AsymptoticMatrix3)
    (f : AsymptoticVector3 → 𝓡) : AsymptoticVector3 → 𝓡 :=
  s.watch W (s.tr Ω (-s.divT (fun x => f x • R x)))

/-- Same with commutation. -/
def gateTensor (R W : AsymptoticVector3 → AsymptoticMatrix3) (n : AsymptoticVector3)
    (j : ℕ) : (AsymptoticVector3 → 𝓡) → AsymptoticVector3 → 𝓡 :=
  ad (fun x => n ⬝ᵥ s.Y x) (s.raw Ω R W) j

/-- Gate from direction u to direction v. -/
def gate (u v : AsymptoticVector3 → AsymptoticVector3)
    (c d : AsymptoticVector3 → Duo) (n : AsymptoticVector3) (j : ℕ) :
    (AsymptoticVector3 → 𝓡) → AsymptoticVector3 → 𝓡 :=
  s.gateTensor Ω (s.lead u c) (s.lead v d) n j

end Shot

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
