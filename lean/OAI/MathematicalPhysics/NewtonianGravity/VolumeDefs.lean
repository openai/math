module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regular levels: definitions

This file defines conditional Liouville volume as in Paper I §§1.1 & 2.2,
in generality (finite dimensional real vector spaces with Lebesgue measures). We don't use
almost-everywhere choices of conditional measures; `fiberVol` is defined by the coordinate
property `IsFiberVol` as in Paper I, for *each* prescribed value. The definition is totalized;
under the usual space assumptions this property always holds and determines the measure.

* `regFiber f b`: regular part of a level.
* `fiberVol f b`: a measure in the ambient space, carried by `regFiber f b`.
* `Carries`: one-to-one, Borel, measure-preserving passage (abstract notion).
* `PiecewiseCarries`: area-formula property for possibly noninjective sweeps etc.
* `jac`: absolute determinant between two spaces with volumes.

For the ambient and target volumes we use Mathlib's `volume` and assume

    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

in the API. For an empty list of constraints, `Fin 0 → ℝ` works as target.
When there's a domain, restrict the measure to it. If using a constant multiple of the
ambient volume, take the same multiple of `fiberVol` as well.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter MeasureTheory
open scoped ENNReal

section Passages

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A one-to-one measure-preserving Borel passage on the measurable set `s`.
Its range `f '' s` need not be everything.
-/
structure Carries (μ : Measure α) (ν : Measure β) (f : α → β) (s : Set α) : Prop where
  measurableSet : MeasurableSet s
  embedding : MeasurableEmbedding (s.domRestrict f)
  measure_image' : ∀ ⦃t : Set α⦄, t ⊆ s → MeasurableSet t → ν (f '' t) = μ t

/-- Piecewise measure-preserving passage. Includes maps with zero-Jacobian loci mapping a
null set to a null set. Consequently for every `t ⊆ s`, `ν (f '' t) ≤ μ t`, with equality for
measurable `t` where `f` is injective. -/
structure PiecewiseCarries (μ : Measure α) (ν : Measure β) (f : α → β)
    (s : Set α) : Prop where
  measurableSet : MeasurableSet s
  measurable_restrict : Measurable (s.domRestrict f)
  cover : ∃ C : Set (Set α), C.Countable ∧ ⋃₀ C = s ∧
    ∀ t ∈ C, Carries μ ν f t ∨ (MeasurableSet t ∧ μ t = 0 ∧ ν (f '' t) = 0)

end Passages

-- Like Mathlib's Π instance.
instance prod_volume_isAddHaarMeasure {G H : Type*} [AddGroup G] [AddGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [MeasureSpace G] [MeasureSpace H]
    [Measure.IsAddHaarMeasure (volume : Measure G)] [Measure.IsAddHaarMeasure (volume : Measure H)]
    [SFinite (volume : Measure G)] [SFinite (volume : Measure H)]
    [MeasurableAdd G] [MeasurableAdd H] :
    Measure.IsAddHaarMeasure (volume : Measure (G × H)) :=
  inferInstanceAs (Measure.IsAddHaarMeasure
    ((volume : Measure G).prod (volume : Measure H)))

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Points where `f` is locally C¹ and is submersive. -/
@[expose] def regularSet (f : E → B) : Set E :=
  {x | ContDiffAt ℝ 1 f x ∧ Function.Surjective (fderiv ℝ f x)}

/-- Regular points of a prescribed level. No requirement on `b`. Intersect with your domain
when appropriate. -/
@[expose] def regFiber (f : E → B) (b : B) : Set E :=
  {x | x ∈ regularSet f ∧ f x = b}

/-- A chart adapted to `f`, in the direction *from* free coordinates `(b, y)`. -/
structure IsFiberChart (f : E → B)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : OpenPartialHomeomorph (B × Y) E) : Prop where
  contDiffOn : ContDiffOn ℝ 1 e e.source
  contDiffOn_symm : ContDiffOn ℝ 1 e.symm e.target
  eq_fst : ∀ z ∈ e.source, f (e z) = z.1

variable [MeasureSpace E] [MeasureSpace B]

open Classical in
/-- Absolute determinant with respect to the two volumes; zero in unequal dimensions. -/
def jac (L : E →L[ℝ] B) : ℝ :=
  if Function.Bijective L then
    volume.real (L '' Metric.ball 0 1) / volume.real (Metric.ball (0 : E) 1)
  else 0

open Classical in
theorem jac_def (L : E →L[ℝ] B) :
    jac L = if Function.Bijective L then
      volume.real (L '' Metric.ball 0 1) / volume.real (Metric.ball (0 : E) 1) else 0 := by
  unfold jac
  rfl

/-- Characterizing property of volume conditioned on a regular level. In *every* adapted
chart, with coordinates `(f, y)`, this measure is `ρ(b, y) dy`, where `ρ` is the change-of-
variables density for ambient volume in this chart. -/
structure IsFiberVol (f : E → B) (b : B) (μ : Measure E) : Prop where
  ae_mem : ∀ᵐ x ∂μ, x ∈ regFiber f b
  chart {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y]
      [FiniteDimensional ℝ Y] [BorelSpace Y]
      [Measure.IsAddHaarMeasure (volume : Measure Y)]
      {e : OpenPartialHomeomorph (B × Y) E} (he : IsFiberChart f e) :
    Carries (volume.withDensity (fun y ↦ ENNReal.ofReal (jac (fderiv ℝ e (b, y)))))
      μ (fun y ↦ e (b, y)) {y | (b, y) ∈ e.source}

open Classical in
/-- Conditional volume for the regular part of `f = b`.
No domain restriction: use `(fiberVol f b).restrict D` for domain `D`. -/
def fiberVol (f : E → B) (b : B) : Measure E :=
  if h : ∃ μ, IsFiberVol f b μ then h.choose else 0

theorem isFiberVol_of_exists {f : E → B} {b : B} (h : ∃ μ, IsFiberVol f b μ) :
    IsFiberVol f b (fiberVol f b) := by
  rw [fiberVol, dite_eq_left h]
  exact h.choose_spec

end OAI.MathematicalPhysics.NewtonianGravity
