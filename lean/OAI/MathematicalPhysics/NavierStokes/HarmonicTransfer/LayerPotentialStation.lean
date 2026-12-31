module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.Translation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapCollar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Refill


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerPotential
open Analysis.AsymptoticField Set
open Gap (label coord)

variable [Scale] {E Y : Type}

def key (x : E × AsymptoticVector3) : E × Coord :=
  (x.1, label x.2)

def level (h : 𝓡) (x : E × AsymptoticVector3) : E × AsymptoticVector3 :=
  (x.1, coord (label x.2) h)

def Thick (δ : 𝓡) (S : Set (E × AsymptoticVector3)) : Prop :=
  ∀ x ∈ S, ∀ h ∈ uIcc δ (x.2 2), level h x ∈ S

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Continuing spatial data spatially. -/
def extend (δ : 𝓡) (f : AsymptoticVector3 → Y) (p : AsymptoticVector3) : Y :=
  Gap.Translation.tr (fun h => f (coord (label p) h)) δ (p 2 - δ)

/-- Parameterwise continuation. -/
def spread (δ : 𝓡) (f : E × AsymptoticVector3 → Y) (x : E × AsymptoticVector3) : Y :=
  extend δ (fun p => f (x.1, p)) x.2

variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- A continuation region with caps: S source, U extended,
δ the height in the source strip we expand from. -/
structure Zone (δ q : 𝓡) (S U : Set (E × AsymptoticVector3))
    (cap : E × Coord → Set (E × AsymptoticVector3)) :
    Prop where
  small : Gap.Translation.Small q
  source : IsOpen S
  target : IsOpen U
  sub : S ⊆ U
  base : MapsTo (level δ) U S
  thick : Thick δ S
  wide : Thick δ U
  ball : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ U, Metric.closedBall 0 r ⊆ cap (key x)
  far : ∀ x ∈ U, q⁻¹ • (x - level δ x) ∈ cap (key x)

variable {E₀ Y₀ : ℕ → Type} [Model E E₀] [Model Y Y₀]

/-- Uniform bound on a region in heights and parameters, including jets. -/
def Fits (cap : E × Coord → Set (E × AsymptoticVector3))
    (S : Set (E × AsymptoticVector3)) (f : E × AsymptoticVector3 → Y) :
    Prop :=
  RegularOn f S ∧ ∃ A, ∀ x ∈ S, JetBound (cap (key x)) f x A

end HarmonicTransfer.LayerPotential

/-! ## Jump on the frozen meridian

Stationary real operator used for A14–A17. -/

namespace HarmonicTransfer.EmissionCurve.Shoal

open Analysis.AsymptoticField Set
open LayerPotential (Coord)

variable [Scale]

/-- The basic symbol width; allows continuation through all collars here. -/
abbrev base := Real.exp (-0.16)

abbrev Pair (F : Type) := F × F
abbrev Water (R : Type) := R × (Fin 3 → R)

def rad {E : Type} [Norm E] (W : ℝ) : Set E := {v | ‖v‖ ≤ W}

def box (U : Set 𝓡) (X A : ℝ) : Set ((𝓡 × 𝓡) × 𝓡) :=
  (U ×ˢ rad X) ×ˢ rad A

def et : (𝓡 × 𝓡) × 𝓡 := ((1, 0), 0)
def ex : (𝓡 × 𝓡) × 𝓡 := ((0, 1), 0)
def ea : (𝓡 × 𝓡) × 𝓡 := ((0, 0), 1)

/-- Admissible jet test widths. -/
structure Range [Params] (U : Set 𝓡) (X A : ℝ) : Prop where
  zero : 0 ∈ U
  xsmall : base ≤ X
  xlarge : X ≤ span
  asmall : base ≤ A
  alarge : A ≤ 1

/-- Starting height for the Taylor continuation. -/
def start : Side → 𝓡
  | .inner => -cpowN (-0.2)
  | .outer =>  cpowN (-0.2)

variable [EmissionCurve]

/-- Velocity costs this inverse length: min of the spatial widths in physical units. -/
def scale (X A : ℝ) (x : 𝓡) : ℝ := min X (‖r x‖ * A)

def periods : Coord := (per, 2 * cpi)
def boundary (z : Coord) := chart (Gap.coord z 0)
def domain := LayerPotential.vacuum boundary

/-- Positive distance lower bound. -/
structure Clear (p : AsymptoticVector3) (Y : ℝ) : Prop where
  pos : 0 < Y
  away : ∀ z, Y ≤ ‖p - boundary z‖

/-- Physical potential and velocity, off surface, from instantaneous real data. -/
def off (j d : Coord → 𝓡) (p : AsymptoticVector3) : Water 𝓡 :=
  (LayerPotential.potential periods boundary j d p,
    LayerPotential.velocity periods boundary j d p)

/-- Vacuum branches through collar, velocity still in Cartesian components. -/
def bank (s : Side) (j d : Coord → 𝓡) (y : AsymptoticVector3) : Water 𝓡 :=
  (LayerPotential.extend (start s) (fun z => (off j d (chart z)).1) y,
    LayerPotential.extend (start s) (fun z => (off j d (chart z)).2) y)

end HarmonicTransfer.EmissionCurve.Shoal

end

end OAI.MathematicalPhysics.NavierStokes
