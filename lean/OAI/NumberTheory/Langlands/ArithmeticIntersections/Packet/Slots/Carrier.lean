module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Delta
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor

/-!
# Supports in secant arguments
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

variable (A : Slots G ι S) (e : ℝ) (W : Chart G ι → Cut S)

/-- Transport W lying over cylinder Y on the second axis. This is the
support test in P1 stabilization:eq-support with a chosen stitch,
in our single thin magnification. -/
def Carried (P Q : Chart G ι) (F : MP G ι) (Y : Cut S) : Prop :=
  (A.stitch P Q F).image ((A.obj P).ampSub (A.zTab 1 Q F) (W P)) ≤
    ((A.obj Q).cyl (A.obj (P.cut F)) Y).map (zStd 1)

/-- Y supports W in Q. Use with `W` invariant at width `e` and
`0 < Q.width < e`. -/
structure Carrier (Q : Chart G ι) (Y : Cut S) : Prop where
  has : (A.obj Q).Has Y
  carried {P : Chart G ι} {F : MP G ι} (hpq : P.wire ≠ Q.wire)
    (hpy : Apart P Y) (hp : P.width = e) (hf : F.mass = Q.width) :
    A.Carried W P Q F Y

/-- Infimal support rank at width `t` with 0 < t < e. -/
def carryInf (t : ℝ) : ℝ :=
  sInf {z | ∃ Q : Chart G ι, Q.width = t ∧ ∃ Y, A.Carrier e W Q Y ∧ (A.obj Q).size Y = z}

structure Hull (t : ℝ) (D : A.Divisor) : Prop where
  lt : D.deg < t
  contains {P : Chart G ι} (hp : P.width = e) : W P ≤ D P
  carrier {Q : Chart G ι} (hq : Q.width = t) : A.Carrier e W Q (D Q)
  least {Q : Chart G ι} (hq : Q.width = t) {Y} (hy : A.Carrier e W Q Y) : D Q ≤ Y
  deg : D.deg = A.carryInf e W t

/-- Avoidance of the F slot by (good) horizontal transports of W. -/
def Avoids (t : ℝ) (F : MP G ι) : Prop :=
  ∀ ⦃P Q : Chart G ι⦄, P.width = e → Q.width = e - t + F.mass →
    ∀ ⦃a⦄, A.Good P Q a → a.image (W P) ⊓ A.slot Q F ≤ (A.obj Q).lo

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
