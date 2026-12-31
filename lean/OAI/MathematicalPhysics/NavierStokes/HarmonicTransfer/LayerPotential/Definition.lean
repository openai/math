module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerPotential
open Analysis.AsymptoticField Set
open scoped Matrix

variable [Scale]

/-- Kernel `-1/|x|`. -/
def P (x : AsymptoticVector3) : 𝓡 := -(clen x)⁻¹

def massFn (u v : 𝓡) : 𝓡 := 2 / (csqrt (u ^ 2 + v ^ 2 + 1)) ^ 3

def massBox (w : 𝓡 × 𝓡) : 𝓡 := intervalIntegral
    (-w.1) w.1 fun u => intervalIntegral (-w.2) w.2 (massFn u)

/-- Normalization via plane integral (`4π`; we don't need that identity). -/
def mass : 𝓡 := Filter.limUnder Filter.atTop massBox

abbrev Coord := 𝓡 × 𝓡

def Xdir : Coord := (1, 0)
def Adir : Coord := (0, 1)

/-- Area vector, angular tangent cross meridian tangent. -/
def normal (X : Coord → AsymptoticVector3) (z : Coord) : AsymptoticVector3 :=
  dirDerivWithin univ Adir X z ⨯₃ dirDerivWithin univ Xdir X z

def current (X : Coord → AsymptoticVector3) (j : Coord → 𝓡) (z : Coord) : AsymptoticVector3 :=
  dirDerivWithin univ Xdir j z • dirDerivWithin univ Adir X z -
    dirDerivWithin univ Adir j z • dirDerivWithin univ Xdir X z

def vacuum (X : Coord → AsymptoticVector3) : Set AsymptoticVector3 :=
  (range X)ᶜ

/-- Double periodicity. -/
def Per {Y : Type} (L : Coord) (f : Coord → Y) : Prop :=
  ∀ d : Coord, d = (L.1, 0) ∨ d = (0, L.2) → ∀ z, f (z + d) = f z

def boxSet (a b : Coord) : Set Coord := uIcc a.1 b.1 ×ˢ uIcc a.2 b.2

def half (L : Coord) : Coord := (L.1 / 2, L.2 / 2)

def cell (L : Coord) : Set Coord := boxSet (-half L) (half L)

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

def box (a b : Coord) (f : Coord → Y) : Y :=
  intervalIntegral a.1 b.1 fun x => intervalIntegral a.2 b.2 fun y => f (x, y)

/-- Integral over centered period rectangle (no area factor). -/
def tor (L : Coord) (f : Coord → Y) : Y := box (-half L) (half L) f

end

def pf (X : Coord → AsymptoticVector3) (j d : Coord → 𝓡) (p : AsymptoticVector3) (z : Coord) : 𝓡 :=
  d z * P (p - X z) + colForce (p - X z) ⬝ᵥ (j z • normal X z)

def vf (X : Coord → AsymptoticVector3) (j d : Coord → 𝓡)
    (p : AsymptoticVector3) (z : Coord) : AsymptoticVector3 :=
  d z • colForce (p - X z) + colForce (p - X z) ⨯₃ current X j z

/-- Potential with prescribed jump data; `p` is off the surface. -/
def potential (L : Coord) (X : Coord → AsymptoticVector3)
    (j d : Coord → 𝓡) (p : AsymptoticVector3) : 𝓡 :=
  mass⁻¹ • tor L (pf X j d p)

/-- Gradient off the surface, expressed with the less singular kernel. -/
def velocity (L : Coord) (X : Coord → AsymptoticVector3)
    (j d : Coord → 𝓡) (p : AsymptoticVector3) : AsymptoticVector3 :=
  mass⁻¹ • tor L (vf X j d p)

/-- Baseline assumptions. No injectivity. -/
structure Good (L : Coord) (X : Coord → AsymptoticVector3) (j d : Coord → 𝓡) : Prop where
  pos : 0 < L.1 ∧ 0 < L.2
  rx : Regular X
  rj : Regular j
  rd : Regular d
  px : Per L X
  pj : Per L j
  pd : Per L d

/-- Gradient + divergence identities, pulled along P (or use id). -/
structure HarmonicAt {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (P : E → AsymptoticVector3) (φ : E → 𝓡) (v : E → AsymptoticVector3) (x : E) : Prop where
  grad (a : E) : dirDerivWithin univ a φ x = v x ⬝ᵥ dirDerivWithin univ a P x
  symm (a b : E) : dirDerivWithin univ a v x ⬝ᵥ dirDerivWithin univ b P x =
    dirDerivWithin univ b v x ⬝ᵥ dirDerivWithin univ a P x
  cyclic (a b c : E) :
    dirDerivWithin univ a v x ⬝ᵥ dirDerivWithin univ b P x ⨯₃ dirDerivWithin univ c P x +
    dirDerivWithin univ b v x ⬝ᵥ dirDerivWithin univ c P x ⨯₃ dirDerivWithin univ a P x +
    dirDerivWithin univ c v x ⬝ᵥ dirDerivWithin univ a P x ⨯₃ dirDerivWithin univ b P x = 0

end HarmonicTransfer.LayerPotential

end

end OAI.MathematicalPhysics.NavierStokes
