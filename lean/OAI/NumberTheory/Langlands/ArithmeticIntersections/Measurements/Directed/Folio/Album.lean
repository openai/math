module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Skin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BoundCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ScoreCost

/-!
# Modelable flags

For `measurements:D:prices`. We price at any flag approximable by slope flags
of models (after shrinking vertical scale). This includes all admissible flags
of the manuscript; see separate results.

Through the price theorem at multiplier r > 0 we use flags in original units
(scale by r for actual price flags).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

/-- Two-sided proximity of flags through an iso (inclusive, uniform distance). -/
def Near {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] {x y : C}
    (i : IsoA x y) (F : Score (Sb x)) (G : Score (Sb y)) (d : ℝ) : Prop :=
  i.hom.ScoreCost F G d ∧ i.inv.ScoreCost G F d

def shrink (n : ℕ) : ℝ≥0 := (n + 1 : ℝ≥0)⁻¹

variable {R : Arith} [Compatible R]

/-- Generic port flag. -/
abbrev Badge (x : R.Bundle) := Score x.Cut

/-- Slope palette flag. -/
abbrev hue (x : R.Bundle) (c : ℝ≥0) : Badge x := x.hn.scale c

variable (W : Set R.Place)

/-- Flag metadata on ports, tensoring by external addition.
Arrows between marked objects are unchanged. -/
def album : Skin (R.boundCat W) where
  mark := Badge
  blank _ := 0
  unit := 0
  pair := Score.tensor

/-- Category with flags. -/
abbrev library := (album W).cat

/-- A model: another bundle with identification by bounded arrows. -/
abbrev Facsimile (x : R.Bundle) := Model (C := R.boundCat W) x

variable {W}

abbrev bundle (x : library W) : R.Bundle := x.1

abbrev flag (x : library W) : Badge (bundle x) := x.2

/-- Effective flag at color c (use 1 for literal price rules). -/
abbrev accent (x : library W) (c : ℝ≥0) : Badge (bundle x) := (flag x).scale c

variable {x : R.Bundle}

/-- Model of bounded slopes approximates a flag in the uniform distance. -/
structure Models (m : Facsimile W x) (n : ℕ) (F : Badge x) (e : ℝ) : Prop where
  bounded : Bundle.BoundedSlopes m.obj
  near : Near ((R.bound W).gen.iso m.iso) (hue m.obj (shrink n)) F e

def Converges (m : ℕ → Facsimile W x) (F : Badge x) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, Models (m n) n F (e n)

/-- Pricing criterion for flags. -/
def Modelable (W : Set R.Place) (F : Badge x) : Prop :=
  ∃ m : ℕ → Facsimile W x, Converges m F

/-- Domain for generic price wires: bundle has bounded slopes, flag is modelable. -/
def Good (x : library W) : Prop :=
  (bundle x).BoundedSlopes ∧ Modelable W (flag x)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
