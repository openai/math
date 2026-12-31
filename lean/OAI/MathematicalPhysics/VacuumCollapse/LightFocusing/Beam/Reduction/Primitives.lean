module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.PhaseAPI

/-!
# Gauges and wave lifts

The arguments `m` (coframe matrix) and `ξ` (spatial frequency) are in auxiliary frames.

* The coframe time-component symbol and torsion feedback both
  use a complex spatial vector taking `ξ` to `2i |ξ|`. None of its
  transverse freedom affects the diagonal coframe block, by the
  Cartan contraction identity. It is chosen to allow a pure TT wave lift.
* On the connection we use CEFE feedback, with damping frequency `i |ξ|`.

Matrix formulas for the slot principal symbols and wave components
document conventions (in particular factors of i).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Stat.Rf
open SmoothBranching.Micro (eucl)
open SmoothBranching.Stat.Rf.F (size normal)
local notation "ii" => Complex.I

/-! ## Gauges -/

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G]

/-- Evaluate an affine family at i times a damping scale r. -/
def dampAt (r : ℝ) (f : ℝ → E → G) : MatC E G :=
  mtx (f 0) + ii • (mtx (f r) - mtx (f 0))

end

/-- Spatial vector sending ξ to `s` and reading the time component on TT.
Designed so (1, minus this) is in the internal time-normal plane. -/
def legVector (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) : V 3 :=
  let d := (pull₁ m (join 0 n)) 0 - s/t;
  -tail (push m⁻¹ (join (m⁻¹ 0 0)⁻¹ (d • n)))

def legVec (m : Mat 4 4) (ξ : V 3) :=
  legVector m (size m true ξ) (normal m true ξ)

irreducible_def timeLeg (m : Mat 4 4) (ξ : V 3) : MatC LegSp (V 4) :=
  dampAt (2 * eucl ξ) (fun s => contract3 (legVec m ξ s))

irreducible_def twist (m : Mat 4 4) (ξ : V 3) : MatC LegSp LegSp :=
  dampAt (2 * eucl ξ) (fun s b => -cross3 (legVec m ξ s) b)

irreducible_def plug (m : Mat 4 4) (ξ : V 3) : MatC (V 4) LegSp :=
  dampAt (2 * eucl ξ) (fun s => long3 (legVec m ξ s))

irreducible_def timeSpin (m : Mat 4 4) (ξ : V 3) : MatC SpinSp LorAlg :=
  dampAt (eucl ξ) (Tfb m (size m true ξ) (normal m true ξ))

irreducible_def addition (m : Mat 4 4) (ξ : V 3) : MatC HP SpinSp :=
  dampAt (eucl ξ) (Afb m (size m true ξ) (normal m true ξ))

/-! ## Principal symbols of slots -/

section

variable (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G]

def inLeft : MatC E (E × G) := mtx (·,0)
def inRight : MatC G (E × G) := mtx (0,·)
def mFst : MatC (E × G) E := mtx Prod.fst
def mSnd : MatC (E × G) G := mtx Prod.snd
def temporal : MatC E (Frm E) := mtx (join · 0)
def spatial : MatC (Sp3 E) (Frm E) := mtx (join 0)
def symD (ξ : V 3) : MatC (Frm E) (Two E) := ii • mtx (wedgeK (join 0 ξ))

end

section

variable (m : Mat 4 4) (ξ : V 3)

def topLeg : MatC State Leg :=
  (eucl ξ)⁻¹ • ((temporal _ * timeLeg m ξ + spatial _) * mFst LegSp SpinSp)

def topSpin : MatC State Spin :=
  (temporal _ * timeSpin m ξ + spatial _) * mSnd LegSp SpinSp

def topU₀ : MatC State In₀ :=
  inLeft Spin Out₁ * topSpin m ξ + inRight Spin Out₁ * (symD _ ξ * topLeg m ξ)

def topU₁ : MatC State In₁ :=
  inRight Leg (Two LorAlg) * (symD _ ξ * topSpin m ξ)

def topV₁ : MatC Out₁ State :=
  eucl ξ • (inLeft LegSp SpinSp * (twist m ξ * mSnd LegSp LegSp - mFst LegSp LegSp))

def topV₀ : MatC Out₀ State :=
  inRight LegSp SpinSp * (addition m ξ * mSnd SpinSp HP - mFst SpinSp HP)

end

/-! ## Waves -/

section

variable (m : Mat 4 4) (σ : Bool) (ξ : V 3)

/-- Wave leg (half metric TT, undifferentiated). -/
def pwLeg (v : Pol) : Leg := polForm m (normal m σ ξ) v

/-- Wave connection (without i). -/
def pwSpin (v : Pol) : Spin :=
  waveA m (size m σ ξ) (normal m σ ξ) v

/-- State of a pure wave. -/
def song (v : Pol) : CV State :=
  enc (eucl ξ • tail (pwLeg m σ ξ v),0) +
  ii • enc (0,tail (pwSpin m σ ξ v))

/-- Wave polarization lifted into state. -/
def sing : MatC Pol State := cols (song m σ ξ)

def readTT : SpinSp → Pol :=
  left m (size m σ ξ) (normal m σ ξ)

/-- Left TT reading of state. -/
def listen : MatC State Pol :=
  (-ii) • (mtx (readTT m σ ξ) * mSnd LegSp SpinSp)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
