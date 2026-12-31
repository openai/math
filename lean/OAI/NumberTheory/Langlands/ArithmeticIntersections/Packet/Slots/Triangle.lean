module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell

/-!
# Triangles

As in stabilization:triangles. Used for slots on a stabilized array space,
with interpolation, wire symmetry, and generation; charts on distinct wires.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type}

namespace Slots

variable {S : PP Mat} (A : Slots G ι S) (P Q : Chart G ι)

/-- Two-chart tensor subquotient. -/
def box : Ivl S := A.obj P ⊗ᵥ A.obj Q

/-- Rectangle slot in the box. -/
def rect (X Y : MP G ι) : Cut S :=
  (A.obj P).rect (A.obj Q) (A.slot P X) (A.slot Q Y)

/-- Rectangle on two strips in the same epoch. -/
def tile (i : ι) (s t : Strip G) : Cut S :=
  A.rect P Q (.single i s.profile) (.single i t.profile)

/-- Triangle generated using specified epochs. -/
def triOn (f : Profile G) (E : Set ι) : Cut S :=
  (A.box P Q).lo ⊔
    Cut.span (fun u : E × {p : Strip G × Strip G // Test f p.1 p.2} =>
      A.tile P Q u.1 u.2.val.1 u.2.val.2)

/-- Triangle (all epochs). -/
def tri (f : Profile G) : Cut S :=
  A.triOn P Q f univ

/-- Kernel of projection through further cuts, on a triangle. -/
def kernel (f : Profile G) (X Y : MP G ι) : Cut S :=
  A.tri P Q f ⊓ (A.box (P.cut X) (Q.cut Y)).lo

variable {S : RankPP Mat}

/-- Triangle number at any two real widths, even negative.
With seams, all chart choices give the same value. -/
def number (A : Slots G ι S) (f : Profile G) (d e : ℝ) : ℝ :=
  sSup {r | ∃ P Q : Chart G ι, P.wire ≠ Q.wire ∧ P.width = d ∧ Q.width = e ∧
    (A.box P Q).size (A.tri P Q f) = r}

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
