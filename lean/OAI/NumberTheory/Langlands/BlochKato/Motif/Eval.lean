module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Mark
public import OAI.Analysis.Langlands.Age.Profile

/-!
# Active and triangular realization of a motif in a chart

Always includes the chart denominator. Horizontal slots chart Q;
vertical chart P (usually full pack), first coordinate in Slot notation.
Optional fresh horizontal summand H.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} {S : PP Mat}

def slot (M : Motif G (Cut S)) (A : Slots G J S) (k : J) (Q : Chart G J) : Cut S :=
  M.eval (A.obj Q).lo (fun f => A.slot Q (.single k f.toProfile))

def tri (M : Motif G (Cut S)) (A : Slots G J S) (P Q : Chart G J) : Cut S :=
  M.eval (A.box P Q).lo (fun f => A.tri P Q f.toProfile)

/-- Triangular realization plus a cylinder. -/
def square (M : Motif G (Cut S)) (A : Slots G J S) (P Q : Chart G J)
    (H : Cut S) : Cut S :=
  M.tri A P Q ⊔ ((A.obj P).hi ⊗ᵤ H)

end OAI.NumberTheory.Langlands.BlochKato.Motif

