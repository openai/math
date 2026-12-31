module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Foil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Triangle

/-!
# Magnified seams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}

/-- Trim a profile by the nominal band mass. -/
def trim (F : MP G ι) (i : ZIdx) : MP G ι :=
  (1 - zMass i / F.mass).toNNReal • F

namespace Slots

variable (A : Slots G ι S) (k : ℕ) (P Q : Chart G ι)

/-- Gauge trim quotient. In use F has mass equal to Q's width. -/
def tab (F : MP G ι) (i : ZIdx) : Ivl S := A.obj (Q.cut (trim F i))

variable [Zoom]

/-- Gauge trim quotient, magnified. -/
abbrev zTab (F : MP G ι) : Ivl (zoom S k) := zIvl k (A.tab Q F)

/-- Chart interval in magnification. -/
abbrev zObj : Ivl (zoom S k) := (A.obj P).map (zStd k)

variable [T2Space G] [SecondCountableTopology G]
variable [ZoomGeometry]

/-- Thin-band seam at an index. -/
def bandObj (i : ZIdx) : Ivl S :=
  (A.box P Q).sub (A.tri P Q ((lens G).f i))

/-- Magnified seam, a subobject of the tensor product.
At k = 1 it has rank (sum of widths) times band mass. -/
def delta : Ivl (zoom S k) :=
  ((A.box P Q).map (zStd k)).sub (zCut k fun i => A.tri P Q ((lens G).f i))

/-- Small slot test on a magnified seam.
At k = 1 both axes give the same result. -/
def deltaSlot (X : MP G ι) : Cut (zoom S k) :=
  (A.delta k P Q).hi ⊓ (A.slotIn P (A.obj Q) X).map (zStd k)

/-- Pitch the seam onto the amplified packet by projecting Q onto the tab. -/
def pitch (F : MP G ι) : Cut (zoom S k) :=
  (A.delta k P Q).ident ≫ₖ
    (A.zObj k Q).wk (A.zTab k Q F) (A.zTab k Q F).ident (A.zObj k P)

/-- Induced action on the seam, for a horizontal arrow from P to P'. -/
def deltaAct (P' : Chart G ι) (a : Cut S) : Cut (zoom S k) :=
  (A.delta k P Q).ident ≫ₖ
    (A.obj P).ampRel (A.obj P') (A.zObj k Q) a

/-- Clip the seam onto the one for `P.cut F`. -/
def clip (F : MP G ι) : Cut (zoom S k) :=
  A.deltaAct k P Q (P.cut F) (A.proj P F)

/-- Comparison from amplified packet to the seam for `P.cut F`.
Used when F has positive mass equal to Q's width and less than P's width.
See P1 stabilization:eq-extension. -/
def stitch (F : MP G ι) : Cut (zoom S 1) :=
  (A.pitch 1 P Q F).rev ≫ₖ A.clip 1 P Q F

/-- Comparison between amplified packets of equal width. -/
def theta (F : MP G ι) : Cut (zoom S 1) :=
  (A.pitch 1 P Q F).rev ≫ₖ A.pitch 1 Q P F

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
