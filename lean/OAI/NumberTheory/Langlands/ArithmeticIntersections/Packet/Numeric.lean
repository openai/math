module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams

/-!
# Finite numerical comparison for seam transfer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace CellPair

/-- An interval (physical packet) with specified slots indexed by α.
No axioms here; each `lo x` should belong to the interval. -/
structure Slice (α : Type) (S : PP Mat) where
  obj : Ivl S
  lo : α → Cut S

/-- Lattice polynomials in rectangles and dual rectangles
(the two-coordinate denominators). -/
inductive Poly (α : Type)
 | rect (x y : α)
 | dual (x y : α)
 | sup (p q : Poly α)
 | inf (p q : Poly α)

variable {α : Type}

def eval {S : PP Mat} (P Q : Slice α S) : Poly α → Cut S
 | .rect x y => P.obj.rect Q.obj (P.lo x) (Q.lo y)
 | .dual x y => P.obj.corect Q.obj (P.lo x) (Q.lo y)
 | .sup p q => eval P Q p ⊔ eval P Q q
 | .inf p q => eval P Q p ⊓ eval P Q q

/-- Relative rank on every finite polynomial. -/
def law {S : RankPP Mat} (P Q : Slice α S) (w : Poly α) : ℝ :=
  (P.obj ⊗ᵥ Q.obj).size (eval P Q w)

end CellPair

namespace Slots

open CellPair

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

def slice {S : PP Mat} (A : Slots G ι S) (P : Chart G ι) : Slice (MP G ι) S :=
  ⟨A.obj P, A.slot P⟩

def pairLaw {S : RankPP Mat} (A : Slots G ι S) (P Q : Chart G ι) :
    Poly (MP G ι) → ℝ :=
  law (A.slice P) (A.slice Q)

variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

/-- The tests suffice on uncut packets of A. Witnesses for the same
numbers in B are allowed to be cut packets of B. -/
def Mimics {S T : RankPP Mat} (A : Slots G ι S) (B : Slots G ι T) : Prop :=
  ∀ p q : Pack, p.wire ≠ q.wire → ∃ P Q : Chart G ι,
    P.wire ≠ Q.wire ∧ P.width = p.size ∧ Q.width = q.size ∧
    A.pairLaw p.chart q.chart = B.pairLaw P Q

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
