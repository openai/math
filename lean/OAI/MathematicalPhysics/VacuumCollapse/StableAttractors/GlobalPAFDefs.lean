module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Asymptotically flat constraint data

The data space in Theorems A and B (Chapter 1). All fields are taken as
actual functions in the fixed Cartesian coordinates on `X 3`.
We require the continuous representatives; at the levels in the
theorems they are much more regular.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace AFWeight

/-- Entry zero is the ball; the remaining entries are the annuli. -/
def radius : ℕ → ℝ
  | 0 => 1
  | i + 1 => 2 ^ i

def ball : Set (X 3) := {x | len x < 2}

def annulus : Set (X 3) := {x | 1/2 < len x ∧ len x < 2}

def zone : ℕ → Set (X 3)
  | 0 => ball
  | _ + 1 => annulus

/-- Field in the rescaled coordinates with the scalar weight included. -/
def piece (δ : ℝ) (f : X 3 → E) (i : ℕ) (x : X 3) : E :=
  (radius i ^ (-δ)) • f (radius i • x)

def pieceNorm (j : ℕ) (δ : ℝ) (f : X 3 → E) (i : ℕ) : ℝ :=
  hNorm j (piece δ f i) (zone i)

end AFWeight

open AFWeight

/-- Membership in the weighted Sobolev space. `δ` denotes the growth (so
negative weights prescribe decay). We use `hNorm` for ordinary Sobolev norms,
including on finite-dimensional vector targets. For a tuple this is
equivalent to the sum of the corresponding component norms by
finite-dimensional norm comparison. -/
structure WMem (j : ℕ) (δ : ℝ) (f : X 3 → E) : Prop where
  zonal (i : ℕ) : HOn j (piece δ f i) (zone i)
  summable : Summable fun i => pieceNorm j δ f i ^ 2

def WNorm (j : ℕ) (δ : ℝ) (f : X 3 → E) : ℝ :=
  Real.sqrt (∑' i, pieceNorm j δ f i ^ 2)

/-- Candidate asymptotically flat datum: (h,k) and the mass parameter.
See `Valid` for membership in the constraint space. -/
structure AFData where
  data : CData (X 3)
  mass : ℝ

namespace AFData

/-- Our fixed smooth profile for the mass tail (equal to inverse radius
outside radius 2). -/
def g1 (x : X 3) : ℝ :=
  Real.smoothTransition (len x - 1) / len x

def rem (d : AFData) (x : X 3) : Mat 3 :=
  d.data.1 x - (1 + 2 * d.mass * g1 x) • Mat.one 3

/-- Membership in the level-`J` asymptotically flat constraint space.
No bound or sign restriction on the mass. -/
structure Valid (d : AFData) (J : ℕ) : Prop where
  remMem : WMem J (-3/2) d.rem
  kMem : WMem (J-1) (-5/2) d.data.2
  pos (x) : (d.data.1 x).PosDef
  symm (x) : (d.data.2 x).Symm
  constraints (x) : ConstraintsAt 0 d.data.1 d.data.2 x

def Smooth (d : AFData) : Prop := ∀ J, d.Valid J

/-- Distance inducing the data topology. -/
def gap (J : ℕ) (d d' : AFData) : ℝ :=
  |d.mass - d'.mass| +
    WNorm J (-3/2) (d.rem - d'.rem) +
    WNorm (J-1) (-5/2) (d.data.2 - d'.data.2)

/-- Uniform comparison, in particular a certificate of completeness. -/
def Comparable (d : AFData) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x v : X 3,
    c * len v ^ 2 ≤ (d.data.1 x).bil v v ∧
    c * (d.data.1 x).bil v v ≤ len v ^ 2

def massFlux (d : AFData) (r : ℝ) (n : X 3) : ℝ :=
  r ^ 2 / 4 * ∑ i, ∑ j,
    n i * (pd j d.data.1 (r • n) i j - pd i d.data.1 (r • n) j j)

/-- Uniform (stronger than mean) limit for the ADM mass integrand.
This is normalized so that averaging on the Euclidean unit sphere
corresponds to integrating with factor `1/(16π)` and area form on
the sphere of radius `r`. We also assert uniform decay of `r² k`,
so ADM momentum vanishes. -/
def ADM (d : AFData) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → ∀ n : X 3, len n = 1 →
    |d.massFlux r n - d.mass| < ε ∧ r ^ 2 * ‖d.data.2 (r • n)‖ < ε

/-- Common open-set conclusions for the asymptotically flat theorems.
`hits` implies nonemptiness; density is asserted even with mass fixed.
Openness is relative only to the constraint space. -/
structure Basin (J : ℕ) (U : Set AFData) : Prop where
  valid : ∀ d ∈ U, d.Valid J
  positive : ∀ d ∈ U, 0 < d.mass
  comparable : ∀ d ∈ U, d.Comparable
  adm : ∀ d ∈ U, d.ADM
  openRel : ∀ d ∈ U, ∃ ε : ℝ, 0 < ε ∧
    ∀ d' : AFData, d'.Valid J → gap J d d' < ε → d' ∈ U
  hits : ∀ m : ℝ, 0 < m → ∃ d ∈ U, d.mass = m ∧ d.Smooth
  dense : ∀ d ∈ U, ∀ ε : ℝ, 0 < ε →
    ∃ d' ∈ U, d'.mass = d.mass ∧ d'.Smooth ∧ gap J d d' < ε

end AFData

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
