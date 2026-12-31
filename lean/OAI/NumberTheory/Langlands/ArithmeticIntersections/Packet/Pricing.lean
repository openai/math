module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.FreshChart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots
public import OAI.NumberTheory.Langlands.CutObs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile

/-!
# The stabilization interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Stage

open Langlands

variable (T : Stage G ι S)

/-- Height plus d times relative rank. -/
def cost (j : ι) (Q : Chart G ι) (d : ℝ) (W : Cut S) : ℝ≥0∞ :=
  (T.gauge j).cut W + ENNReal.ofReal (d * (T.slots.obj Q).size W)

/-- Price formula on fresh charts. -/
structure Prices : Prop where
  /-- Price lower bound. -/
  le_cost {j : ι} {Q : Chart G ι} (hQ : Q.Fresh j) {f : Profile G}
      (hf : f.Jordan) {d : ℝ} (hd : 0 ≤ d) {W : Cut S}
      (hW : T.slots.slot Q (.single j f) ≤ W)
      (hW' : W ≤ (T.slots.obj Q).hi) :
    ENNReal.ofReal (T.slots.number f d Q.width) ≤ T.cost j Q d W
  /-- Price attained. -/
  exists_best {j : ι} {Q : Chart G ι} (hQ : Q.Fresh j) {f : Profile G}
      (hf : f.Jordan) {d : ℝ} (hd : 0 ≤ d) :
    ∃ W, T.slots.slot Q (.single j f) ≤ W ∧ W ≤ (T.slots.obj Q).hi ∧
      T.cost j Q d W = ENNReal.ofReal (T.slots.number f d Q.width) ∧
      Supports {Q.wire} W

/-- Output: seam laws, price formula and price limit. -/
structure Priced : Prop extends T.Prices where
  seams : T.slots.Seams
  zoom {j : ι} {P Q : Chart G ι} (hP : P.Fresh j) (hQ : Q.Fresh j)
      (z : TimeGroup G) (he : P.width = TimeGroup.scale z * Q.width) (f : MP G ι) :
    (T.gauge j).cut (T.slots.slot P f) =
      ENNReal.ofReal (TimeGroup.scale z) * (T.gauge j).cut (T.slots.slot Q (f.zoom z))
  tendsto_height {j : ι} {Q : Chart G ι} (hQ : Q.Fresh j) {f : Profile G}
      (hf : f.Jordan) :
    Tendsto (fun d => ENNReal.ofReal (T.slots.number f d Q.width - d * f.mass)) atTop
      (𝓝 ((T.gauge j).cut (T.slots.slot Q (.single j f))))

end Stage

/-- Stabilization theorem (through price/growth/seams).
-/
class Stabilization : Prop where
  priced {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    {S : Space} (T : Stage G ι S) (h : T.Indisc) :
    T.Priced

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
