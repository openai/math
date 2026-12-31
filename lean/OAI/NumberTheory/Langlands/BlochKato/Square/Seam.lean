module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Arrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Delta

/-!
# Binary magnified seam

For Papers 1 and 9. Use with disjoint packet pairs at positive widths. As a
subobject always saturated for the full base box denominator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Langlands

open Section Langlands.ArithmeticIntersections.Packet

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space}

/-- Weights of a slot pair. -/
def weight (F : Bool → MP G ι) : Width := fun i => (F i).mass

variable (A : Slots G ι S) (P Q : Post G ι)

/-- Gauge trim tab quotient of P. -/
def tab (F : Bool → MP G ι) (j : ZIdx) : Ivl S :=
  (P.cut (fun i => trim (F i) j)).box A

section

variable [Zoom]

/-- Magnified tab. -/
abbrev zTab (F : Bool → MP G ι) : Ivl (zoom S 2) := zIvl 2 (tab A P F)

/-- Magnified box. -/
abbrev zBox : Ivl (zoom S 2) := (P.box A).map (zStd 2)

end

variable [T2Space G] [SecondCountableTopology G] [ZoomGeometry]

/-- Numerator in a band representative: rectangle of subobjects, hence
denominator is that of the fourfold box. -/
def band (j : ZIdx) : Cut S :=
  (A.box P.h Q.h).rect (A.box P.v Q.v)
    (A.tri P.h Q.h ((lens G).f j))
    (A.tri P.v Q.v ((lens G).f j))

variable [Zoom]

/-- Binary seam, zoom scale 2. -/
def delta : Ivl (zoom S 2) :=
  (zBox A P ⊗ᵥ zBox A Q).sub (zCut 2 (band A P Q))

/-- Small slot on delta. -/
def deltaSlot (i : Bool) (X : MP G ι) : Cut (zoom S 2) :=
  (delta A P Q).hi ⊓ (P.box A).ampSub (zBox A Q) (P.slot A i X)

/-- Induced action (for an arrow P → R apart from Q). -/
def deltaAct (R : Post G ι) (a : Cut S) : Cut (zoom S 2) :=
  (delta A P Q).ident ≫ₖ (P.box A).ampRel (R.box A) (zBox A Q) a

/-- Projection to amplified P. -/
def pitch (F : Bool → MP G ι) : Cut (zoom S 2) :=
  (delta A P Q).ident ≫ₖ
    (zBox A Q).wk (zTab A Q F) (zTab A Q F).ident (zBox A P)

/-- Projection cutting P. -/
def clip (F : Bool → MP G ι) : Cut (zoom S 2) :=
  deltaAct A P Q (P.cut F) ((P.cut F).box A).ident

/-- Compare amplified P and the seam after cutting P. -/
def stitch (F : Bool → MP G ι) : Cut (zoom S 2) :=
  (pitch A P Q F).rev ≫ₖ clip A P Q F

/-- Compare amplified packets (P and Q of equal widths). -/
def theta (F : Bool → MP G ι) : Cut (zoom S 2) :=
  (pitch A P Q F).rev ≫ₖ pitch A Q P F

end OAI.NumberTheory.Langlands.BlochKato.Square
