module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Delta

/-!
# Tests recognizing divisors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]

variable (A : Slots G ι S) (P Q : Chart G ι) (F : MP G ι)

/-- Preimage test in seam under pitching onto first axis. -/
def faceIn (X : Cut S) : Cut (zoom S 1) :=
  (A.delta 1 P Q).hi ⊓
    (A.zObj 1 P).corect (A.zObj 1 Q) (X.map (zStd 1)) (A.zTab 1 Q F).lo

/-- Extension test. Inputs X, Y, Z are respectively subobjects of P,
P cut by F, and Q. These are in the base space, and the inclusion
is at magnified rank in the thin seam with band from `lens`.
Use with P wider than Q of positive width F.mass. -/
def Face (X Y Z : Cut S) : Prop :=
  A.faceIn P Q F X ≤ ((A.obj P).corect (A.obj Q) Y Z).map (zStd 1)

/-- Comparison test at equal widths. Inputs X in P, Y in Q. -/
def Twin (X Y : Cut S) : Prop :=
  A.faceIn P Q F X ≤ A.faceIn Q P F Y

/-- Tests on a family W (only used at widths greater than c).
All use distinct wires. -/
structure FaceTests (c : ℝ) (W : Chart G ι → Cut S) : Prop where
  nonneg : 0 ≤ c
  has {P : Chart G ι} (hp : c < P.width) : (A.obj P).Has (W P)
  smul {P : Chart G ι} (hp : c < P.width) (g : Sym) : g • W P = W (g • P)
  size {P : Chart G ι} (hp : c < P.width) : (A.obj P).size (W P) = c
  twin {P Q : Chart G ι} {F : MP G ι}
    (hpq : P.wire ≠ Q.wire) (hp : c < P.width) (hq : P.width = Q.width)
    (hf : F.mass = Q.width) :
    A.Twin P Q F (W P) (W Q)
  face {P Q : Chart G ι} {F : MP G ι}
    (hpq : P.wire ≠ Q.wire) (hp : Q.width < P.width) (hq : c < Q.width)
    (hf : F.mass = Q.width) :
    A.Face P Q F (W P) (A.slot P F) (W Q)

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
