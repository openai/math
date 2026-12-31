module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart

/-!
# Fresh profiles and charts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G] [LinearOrder ι]

/-- A multi-profile is fresh in epoch j if supported strictly before j. -/
def _root_.OAI.NumberTheory.Langlands.Finsupp.Fresh (f : MP G ι) (j : ι) : Prop :=
  ∀ i ∈ f.support, i < j

/-- A residual chart is fresh in epoch j if its base is. -/
def Chart.Fresh (P : Chart G ι) (j : ι) : Prop :=
  P.base.Fresh j

@[simp] theorem MP.fresh_zero (j : ι) : (0 : MP G ι).Fresh j := by
  simp [Finsupp.Fresh]

@[simp] theorem Pack.fresh_chart (p : Pack) (j : ι) : (p.chart : Chart G ι).Fresh j :=
  MP.fresh_zero j

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Fresh.add {f g : MP G ι} {j : ι}
    (hf : f.Fresh j) (hg : g.Fresh j) : (f + g).Fresh j := by
  intro i hi
  by_cases hi' : i ∈ f.support
  · exact hf i hi'
  apply hg i
  rw [Finsupp.mem_support_iff] at hi hi' ⊢
  simpa [not_not.mp hi'] using hi

theorem Chart.Fresh.cut {P : Chart G ι} {j : ι} (hp : P.Fresh j) {f : MP G ι} (hf : f.Fresh j) :
    (P.cut f).Fresh j :=
  Finsupp.Fresh.add hp hf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
