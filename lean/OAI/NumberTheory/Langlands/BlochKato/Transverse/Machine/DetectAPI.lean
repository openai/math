module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Machine
public import OAI.Probability.Langlands.PointLift

/-!
# Detector machine API

Take a point lifting L on a finite measure space Ω. Every interrogation
machine gives rise to a localized sensor at each point. The sensors
are ae-measurable, budgeted by the original, and:

* At points answering no (as seen in L), that shift costs zero.
* Probe costs are exactly the given densities, lifted through L.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Machine

open Probability.Langlands

open MeasureTheory Filter Topology

variable {Ω D F : Type} [MeasurableSpace Ω] [AddCommMonoid D] [Lattice F]
variable {A : Motion D F} {g : Sensor A}
variable (M : Machine Ω g) {μ : Measure Ω} (L : PointLift μ)

structure Reads (S : Ω → Sensor A) : Prop where
  meas (x y) : AEMeasurable (fun z => (S z).gap x y) μ
  cost (x y) : ∫⁻ z, (S z).gap x y ∂μ ≤ g.gap x y
  sym {f} (hf : g.Sym f) (z) : (S z).Sym f
  off (z q) (hn : (M.yes q)ᶜ ∈ L z) (x) : (S z).gap x (A.cut (M.test q).val x) = 0
  capture {x y f} (p : M.Probe μ x y f) (z) :
    Tendsto f (L z) (𝓝 ((S z).gap x y))

class API : Prop where
  reads {Ω D F : Type} [MeasurableSpace Ω] [AddCommMonoid D] [Lattice F]
    {A : Motion D F} {g : Sensor A} (M : Machine Ω g)
    {μ : Measure Ω} [IsFiniteMeasure μ] (L : PointLift μ) :
    ∃ S, M.Reads L S

export API (reads)

open scoped ENNReal

variable {M L} {S : Ω → Sensor A}

lemma Reads.const (h : M.Reads L S) {x y} {c : ℝ≥0∞}
    (read : ∀ {s j}, MeasurableSet s → M.carries s j → j ≤ g → j.gap x y = c * μ s)
    (z) : (S z).gap x y = c :=
  tendsto_nhds_unique (h.capture (M.probe_const μ read) z) tendsto_const_nhds

lemma Reads.zero (h : M.Reads L S) {x y} (e : g.gap x y = 0)
    (z) : (S z).gap x y = 0 :=
  h.const (fun _ _ hj => by rw [zero_mul]; exact le_zero_iff.mp ((hj x y).trans_eq e)) z

end OAI.NumberTheory.Langlands.BlochKato.Transverse.Machine
