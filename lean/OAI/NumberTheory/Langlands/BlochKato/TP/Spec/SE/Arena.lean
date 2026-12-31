module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Momentum geometry for P9 TP spectral extension. We only need pages
inside a canopy with one radial coordinate and tripod coordinates indexed by `ι`.
A position relative to the junction corresponds to some page and a vector
`d` in `Mom ι`. Momentum `ξ` there gives level `⟪d, ξ⟫`.

To cut cells we restrict to coordinate forms `rad` and `rad ± axis_i`.
A normal `Dir` is such a form or its negative. Corresponding position,
as a page-free vector in the canopy, is called its `Key`.

See Synthetic I §48. No use outside the manuscript pure math.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE

open MeasureTheory

abbrev Mom (ι : Type) := EuclideanSpace ℝ (Option ι)

/-- Oriented page. `ray i true` points in the positive i direction. -/
structure Page (ι : Type) where
  ray : ι → Bool → Fin 3
  distinct : ∀ i, Function.Injective (ray i)

/-- Position selector (for facets): sign of radial step, and optionally a
unit step along one ray. -/
structure Key (ι : Type) where
  up : Bool
  ray : Option (ι × Fin 3)

inductive Axis (ι : Type)
 | vert
 /-- `r - w_i` if `pos`, `r + w_i` otherwise. -/
 | side (i : ι) (pos : Bool)

structure Dir (ι : Type) where
  axis : Axis ι
  plus : Bool

variable {ι : Type}

def Axis.upper (d : Axis ι) : Dir ι := ⟨d, true⟩
def Axis.lower (d : Axis ι) : Dir ι := ⟨d, false⟩


instance : Neg (Dir ι) := ⟨fun d => ⟨d.axis, !d.plus⟩⟩

def Dir.key (d : Dir ι) (p : Page ι) : Key ι where
  up := d.plus
  ray := match d.axis with
    | .vert => none
    | .side i pos => some (i, p.ray i (pos ^^ d.plus))

def rad (ξ : Mom ι) : ℝ := ξ none

def Axis.val : Axis ι → Mom ι → ℝ
 | .vert => rad
 | .side i true => fun ξ => rad ξ - ξ (some i)
 | .side i false => fun ξ => rad ξ + ξ (some i)

def Dir.val (d : Dir ι) (ξ : Mom ι) : ℝ :=
  if d.plus then d.axis.val ξ else -d.axis.val ξ

/-- Finite open cell on a page. -/
structure Plot (ι : Type) where
  page : Page ι
  tests : List (Dir ι × ℝ)

def Plot.inside (P : Plot ι) : Set (Mom ι) :=
  {ξ | ∀ d b, (d, b) ∈ P.tests → d.val ξ < b}

def Plot.region (P : Plot ι) (a : ℝ) : Set (Mom ι) :=
  {ξ | a < rad ξ} ∩ P.inside

def Plot.capped (P : Plot ι) (a : ℝ) : Prop :=
  ∃ B, ∀ ξ ∈ P.region a, rad ξ ≤ B

def Plot.mass (P : Plot ι) (μ : Measure (Mom ι)) (a : ℝ) : ℝ :=
  ∫ ξ in P.region a, rad ξ ∂μ

def Plot.fee (P : Plot ι) (μ : Measure (Mom ι)) (a k : ℝ) : ℝ :=
  P.mass μ a + k * μ.real (P.region a)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
