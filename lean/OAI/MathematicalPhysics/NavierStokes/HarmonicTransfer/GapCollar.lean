module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotential.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Side
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.Analysis.AsymptoticField.NI
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Core
import OAI.Analysis.AsymptoticField.ISum

/-!
# Vacuum collar interface

For the vacuum regions flanking the layers of Paper II, notably in
the spacing/continuation step A4.9. Two branches of potential and
velocity are continued through a collar, and agree with a single
physical vacuum field off a cut. By default the cut is at the
center of the collar. By `Collar.Valid.refill`, it may be moved anywhere in
the collar (typically, into the final layer). **No classification
of the vacuum gaps is needed.**
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Gap

open Analysis.AsymptoticField Set
open scoped Matrix

variable [Scale]

abbrev Panel := 𝓡 × 𝓡  -- (time, parameter)
/-- A space point with time and parameter. The same type serves in charts and
physical space; there is no requirement to extend the chart equations beyond
the tube. -/
abbrev Spot := Panel × AsymptoticVector3
abbrev Label := 𝓡 × 𝓡  -- meridian coordinate, angular coordinate
abbrev Height := Panel × Label → 𝓡

/-- Potential and velocity per point. No pressure gauge or incident convention. -/
abbrev Water := Spot → 𝓡 × AsymptoticVector3

/-- Vacuum data (physical field, branch fields). -/
abbrev Vacuum := Water × (Side → Water)

/-- Collar, height is coordinate 2. -/
structure Collar where
  base : Set Panel
  per : 𝓡
  center : Height
  width : Height
  chart : Spot → AsymptoticVector3

def label (x : AsymptoticVector3) : Label := (x 0, x 1)
def coord (z : Label) (h : 𝓡) : AsymptoticVector3 := ![z.1, z.2, h]

def slice {E : Type} (f : Spot → E) (p : Panel) (x : AsymptoticVector3) := f (p, x)

def onSide : Side → (cut h : 𝓡) → Prop
  | .inner, cut, h => h < cut
  | .outer, cut, h => cut < h

/-- Regular harmonic data on an open set in physical or chart coordinates.
Area factors and jump conventions as in the `LayerPotential` namespace. -/
structure Fluid (X : Spot → AsymptoticVector3) (S : Set Spot) (v : Water) : Prop where
  reg : RegularOn v S
  harm {p x} : (p, x) ∈ S →
    LayerPotential.HarmonicAt (slice X p) (fun y => (v (p, y)).1) (fun y => (v (p, y)).2) x

/-- Same label, up to (hyper)integer periods. -/
def Like (per : 𝓡) (z w : Label) : Prop :=
  (z.1 - w.1) / per ∈ cInt ∧ (z.2 - w.2) / (2 * cpi) ∈ cInt

namespace Collar
variable (C : Collar)

/-- The joint map of chart to physical space, passing the panel through unchanged. -/
def move (s : Spot) : Spot := (s.1, C.chart s)

/-- The region of responsibility of the collar chart, before quotienting. -/
def tube : Set Spot :=
  {s | s.1 ∈ C.base ∧ |s.2 2 - C.center (s.1, label s.2)| < C.width (s.1, label s.2)}

/-- Physical space over the base, minus the graph of the cut. -/
def outside (cut : Height) : Set Spot :=
  {s | s.1 ∈ C.base ∧ ∀ z, C.chart (s.1, coord z (cut (s.1, z))) ≠ s.2}

structure Level (cut : Height) : Prop where
  ni : NearlyInternalOn cut (C.base ×ˢ univ)
  per {p z w} : p ∈ C.base → Like C.per z w → cut (p, z) = cut (p, w)

/-- A nearly internal graph lying inside the tube. Not assumed differentiable! -/
structure Cut (cut : Height) : Prop extends C.Level cut where
  near {p} : p ∈ C.base → ∀ z, |cut (p, z) - C.center (p, z)| < C.width (p, z)

/-- Geometry requirements for refilling. -/
structure Valid : Prop where
  open_base : OpenRep C.base
  per_pos : 0 < C.per
  center : C.Cut C.center
  width : C.Level C.width
  reg : RegularOn C.chart C.tube
  nonsing {p x} : (p, x) ∈ C.tube → Function.Bijective (fderiv 𝓡 (slice C.chart p) x)
  chart_eq_iff {p x y} : (p, x) ∈ C.tube → (p, y) ∈ C.tube →
    (C.chart (p, x) = C.chart (p, y) ↔ Like C.per (label x) (label y) ∧ x 2 = y 2)

/-- Single physical vacuum outside the cut, both branches on the whole tube;
with identity on the respective sides there. Both potential and velocity
are read in **physical** components even on branches. -/
structure GoodAt (cut : Height) (V : Vacuum) : Prop where
  physical : Fluid Prod.snd (C.outside cut) V.1
  branch (i) : Fluid C.chart C.tube (V.2 i)
  per (i) {p x y} : (p, x) ∈ C.tube → (p, y) ∈ C.tube →
    Like C.per (label x) (label y) → x 2 = y 2 → V.2 i (p, x) = V.2 i (p, y)
  agree {i s} : s ∈ C.tube → onSide i (cut (s.1, label s.2)) (s.2 2) →
    V.1 (C.move s) = V.2 i s

/-- Default configuration (cut at collar center). -/
abbrev Good (V : Vacuum) := C.GoodAt C.center V

/-- A new physical field after changing cut, keeping the branches and the old
values off the tube. Existence by `Collar.Valid.refill`. -/
structure Refilled (V : Vacuum) (cut : Height) (v : Water) : Prop where
  good : C.GoodAt cut (v, V.2)
  far : EqOn v V.1 (C.move '' C.tube)ᶜ

end Collar

/-!
Working on the unwrapped meridian and angle.
-/

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable [ModelVectorSpace E E₀]

theorem eq_of_periodic {p x y : 𝓡} {f : 𝓡 → E} (hp : 0 < p)
    (hf : NearlyInternal f) (h : Function.Periodic f p) (hm : (x - y) / p ∈ cInt) :
    f x = f y := by
  simpa only [div_mul_cancel₀ _ hp.ne', add_sub_cancel] using periodic_cInt hf h hm y

variable {p : 𝓡} {z w : Label}

theorem Like.eq (hw : Like p z w) (hp : 0 < p) {f : Label → E}
    (hf : NearlyInternal f) (h₁ : ∀ x θ, f (x + p, θ) = f (x, θ))
      (h₂ : ∀ x θ, f (x, θ + 2 * cpi) = f (x, θ)) :
    f z = f w :=
  (eq_of_periodic hp (hf.after (NearlyInternalOn.id.prod (.const z.2))) (fun _ => h₁ _ _) hw.1).trans
    (eq_of_periodic two_mul_cpi_pos (hf.after ((NearlyInternalOn.const w.1).prod .id)) (h₂ _) hw.2)

theorem Like.meridian (hp : 0 < p) (x θ : 𝓡) : Like p (x + p, θ) (x, θ) := by
  simp [Like, hp.ne']

theorem Like.turn (p x θ : 𝓡) : Like p (x, θ + 2 * cpi) (x, θ) := by
  simp [Like, two_mul_cpi_pos.ne']

end HarmonicTransfer.Gap

/-!
## The rail collar

A collar around the frozen reference meridian of A14.
-/

namespace HarmonicTransfer.EmissionCurve
open Analysis.AsymptoticField Set
open scoped Matrix

variable [Scale] [EmissionCurve]

def meridian (x h : 𝓡) : 𝓡 × 𝓡 := pos x + h • nu x

def chart (y : AsymptoticVector3) : AsymptoticVector3 :=
  let a := meridian (y 0) (y 2)
  ![a.1 * ccos (y 1), a.1 * csin (y 1), a.2]

abbrev width := cpowN (-0.195)

def collar (B : Set Gap.Panel) : Gap.Collar where
  base := B
  per := per
  center := 0
  width := fun _ => width
  chart s := chart s.2

end HarmonicTransfer.EmissionCurve

end

end OAI.MathematicalPhysics.NavierStokes
