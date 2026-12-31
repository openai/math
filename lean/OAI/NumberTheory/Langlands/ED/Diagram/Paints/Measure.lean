module

public import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Price
public import OAI.MeasureTheory.Langlands.EventAdditive

/-!
# Sigma-additivity and price measures
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open _root_.MeasureTheory Arith Filter Topology Set

variable {A : Diagram d R.B}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {E F : Set S}
variable [PencilExtension.{0}] [R.Coherent] {s : Scalar R}

namespace Paints

open MeasureTheory.Langlands

variable (pm : A.Paints m) (ha : s.Family univ A)
include pm ha

theorem price_additive (x y) : EventAdditive (A.price m x y) :=
  ⟨fun a b c => pm.price_union ha a b c x y⟩

omit [R.Coherent] in
theorem degree_additive (W) : EventAdditive (fun E => bdeg (A.slice m E W)) :=
  ⟨fun a b c => pm.degree_union ha a b c W⟩

variable {ι : Type*} [Countable ι]

theorem hasSum_price (x y) {E : ι → Set S} (hm : ∀ i, MeasurableSet (E i))
    (hd : Pairwise (Function.onFun Disjoint E)) :
    HasSum (fun i => A.price m x y (E i)) (A.price m x y (⋃ i, E i)) :=
  (pm.price_additive ha x y).hasSum m.law (fun a b => pm.price_small ha a b x y) hm hd

theorem hasSum_degree (W) {E : ι → Set S} (hm : ∀ i, MeasurableSet (E i))
    (hd : Pairwise (Function.onFun Disjoint E)) :
    HasSum (fun i => bdeg (A.slice m (E i) W)) (bdeg (A.slice m (⋃ i, E i) W)) :=
  (pm.degree_additive ha W).hasSum m.law (fun a => pm.degree_small ha W a) hm hd

open scoped ComplexOrder in
theorem exists_measure (x : d → ℂ) :
    ∃ μ : Measure S, IsFiniteMeasure μ ∧ μ ≪ m.law ∧
      ∀ ⦃E⦄, MeasurableSet E → μ.real E = (A.price m x x E).re := by
  have nn E : 0 ≤ (A.price m x x E).re := (pm.price_nonneg ha x E).1
  let μ := Measure.ofMeasurable
    (fun E _ => ENNReal.ofReal (A.price m x x E).re)
    (by rw [(pm.price_additive ha x x).empty]; simp)
    (fun _ hm hd => by
      have hs := Complex.hasSum_re (pm.hasSum_price ha x x hm hd)
      rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => nn _) hs.summable])
  have eq {E} (hE : MeasurableSet E) :
      μ E = ENNReal.ofReal (A.price m x x E).re :=
    Measure.ofMeasurable_apply E hE
  refine ⟨μ, ⟨by rw [eq .univ]; exact ENNReal.ofReal_lt_top⟩, .mk ?_, ?_⟩
  · intro E hE z
    rw [eq hE, price, measureReal_def, z]
    simp
  · intro E hE
    rw [measureReal_def, eq hE, ENNReal.toReal_ofReal (nn E)]

end Paints
end OAI.NumberTheory.Langlands.ED.Diagram
