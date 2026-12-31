module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots
public import OAI.NumberTheory.Langlands.MPZoom

/-!
# Covariance and indiscernibility of menu sizes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι κ υ : Type} {S : RankPP Mat}

namespace Slots

open Langlands

variable (A : Slots G ι S)

/-- Covariance of sizes of finite unions (joins) of rectangles.
Zoom the two sides by `z` and `w`, respectively. -/
def Covariant : Prop :=
  ∀ {P Q P' Q' : Chart G ι},
    P.wire ≠ Q.wire → P'.wire ≠ Q'.wire →
    ∀ (z w : TimeGroup G),
    P.width = scale z * P'.width →
    Q.width = scale w * Q'.width →
    ∀ {κ : Type} [Fintype κ] (X Y : κ → MP G ι),
    (A.box P Q).size (A.menu P Q X Y) =
      (scale z * scale w) * (A.box P' Q').size
        (A.menu P' Q' (fun k => (X k).zoom z) (fun k => (Y k).zoom w))

/-- Indiscernibility of sizes of finite menus. -/
def MenuIndisc [LinearOrder ι] : Prop :=
  ∀ {κ : Type} [LinearOrder κ] [Finite κ]
    {i j : κ → ι}, StrictMono i → StrictMono j →
    ∀ {υ : Type} [Fintype υ] (P Q : Chart G κ) (X Y : υ → MP G κ),
    ((A.reindex i).box P Q).size ((A.reindex i).menu P Q X Y) =
      ((A.reindex j).box P Q).size ((A.reindex j).menu P Q X Y)

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
