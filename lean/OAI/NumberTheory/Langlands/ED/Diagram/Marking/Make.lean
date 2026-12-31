module

public import OAI.NumberTheory.Langlands.ED.Diagram.Proj
public import OAI.NumberTheory.Langlands.Meter.Projections.OfProjections

/-!
# Creating elliptic meters from integral projectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}


open MeasureTheory

variable {S : Type*} [MeasurableSpace S]

structure Marking (A : Diagram d R.B) (f : Set S → ∀ W, Mor (A W) (A W))
    (μ : Measure S) : Prop where
  nat {E} : MeasurableSet E → A.Natural A Set.univ (f E)
  compl {E} : MeasurableSet E → f Eᶜ 0 = aid _ - f E 0
  inter {E F} : MeasurableSet E → MeasurableSet F →
    f (E ∩ F) 0 = f E 0 ≫ₐ f F 0
  rank {E} : MeasurableSet E → rk (R.gen.map (f E 0)).range = μ.real E

namespace Marking
variable {A : Diagram d R.B} {μ : Measure S} {f} (h : A.Marking f μ)
include h

theorem projections : Meter.Projections (fun E => R.gen.map (f E 0)) μ where
  compl a := by rw [h.compl a, AF.map_sub, AF.map_aid]
  inter a b := by rw [h.inter a b, AF.map_seq]
  rank := h.rank

variable [IsFiniteMeasure μ]

def meter (h : A.Marking f μ) : A.EMeter S := h.projections.meter

theorem paints (dA : A.Determined) : A.Paints h.meter :=
  fun E hE => ⟨f E, Projects.of_gen dA hE (h.nat hE) (h.projections.proj hE).symm⟩

theorem proj (dA : A.Determined) {E} (hE : MeasurableSet E) (W) :
    A.proj h.meter E W = f E W :=
  (h.paints dA).proj_eq dA hE (h.nat hE) (h.projections.proj hE).symm W

theorem measure : h.meter.measure = μ := rfl

end Marking
end OAI.NumberTheory.Langlands.ED.Diagram
