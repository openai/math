module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
import OAI.NumberTheory.Langlands.ERealIntegral

/-! Integrability (upper) of all the expectations. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Analysis.Langlands Langlands

open _root_.MeasureTheory
open Langlands.Tensor (Format)
open scoped Langlands.Ac NNReal

variable {C : Ac.{0}} [Tensor C] {N : Type} {good : C → Prop}
    {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {p : Ω → Price C (RayStar N)}

theorem Price.Regular.upperIntegral (hp : Price.Regular p good) (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B} {L : Type} [Finite L] {F : Format (Book N) L} {s f}
    (h : Allowed good A B F s f) :
    UpperIntegrable (fun w => wExtend ((p w).val A B F s f)) μ := by
  obtain ⟨c, hc⟩ := hp.bounded h
  refine (integrable_const c).upperIntegrable.mono (hp.lsc h).measurable.aemeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  simpa using wExtend_mono (hc w)

theorem Price.Regular.placedIntegral (hp : Price.Regular p good)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B : Ports C} (ha : A.Good good) (hb : B.Good good)
    {S L : Type} [Finite L] {F : Format S L} (a : S → Apt N) {f}
    {x : Config A.pos B.pos S L} (hx : F.LocalSum x.score) (hr : x.Runs A B f) :
    UpperIntegrable (fun w => wExtend ((p w).placed A B F a f x)) μ :=
  hp.upperIntegral μ ⟨ha, hb, hx.map _, hr⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
