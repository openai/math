module

public import OAI.NumberTheory.Langlands.BlochKato.Square.SeamRaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylinder

/-!
# Extracting the part that matches along the seam

P9 square minimality. Formula for a certain portion (a swatch) on
the row box with external coefficient another packet pair (column box).
The important feature for us: the formula evaluates uniformly in the row
and (after a coefficient lift) uses only *pure* lattice operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Purity

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [ZoomGeometry]

variable (A : Slots G ι S) (P Q : Post G ι)

/-- On **sections** (meet adds cuts, join intersects cuts):

(P × tabQ) meet (band.kernel join (tabP × Y))

Thus the part of P × tabQ whose seam image also comes
from tabP × Y. The same slot pair F, snipped by a small
amount, defines both tabs. -/
def swatch (F : Packets G ι) (Y : Cut S) (j : ZIdx) : Cut S :=
  (P.box A).corect (Q.box A) (P.box A).lo (Q.kernel A (snip F j)) ⊔
  (band A P Q j ⊓
    (P.box A).corect (Q.box A) (P.kernel A (snip F j)) Y)

variable {A P Q} in
theorem has_swatch (h : A.Seams) (d : Apart P Q)
    (F) {Y} (hy : (Q.box A).Has Y) (j) :
    (P.box A ⊗ᵥ Q.box A).Has (swatch A P Q F Y j) :=
  ((P.box A).has_lo.corect (Q.has_kernel h _)).sup
    ((has_band h d j).inf ((P.has_kernel h _).corect hy))

variable [Zoom]

def zSwatch (F : Packets G ι) (Y : Cut S) : Cut (zoom S 2) :=
  (zBox A P).corect (zBox A Q) (zBox A P).lo (zTab A Q F).lo ⊔
  ((delta A P Q).hi ⊓
    (zBox A P).corect (zBox A Q) (zTab A P F).lo (Y.map (zStd 2)))

variable {A P Q}

theorem zRep_swatch (h : A.Seams) (d : Apart P Q) (F Y) :
    (zSwatch A P Q F Y).ZRep (swatch A P Q F Y) :=
  let p := zRep_zBox A P
  let q := zRep_zBox A Q
  (p.corect q p.lo (zRep_zTab ..).lo).sup
    ((zRep_hi_delta h d).inf (p.corect q (zRep_zTab ..).lo (.std ..)))

end OAI.NumberTheory.Langlands.BlochKato.Square.Purity
