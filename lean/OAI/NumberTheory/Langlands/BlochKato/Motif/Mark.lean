module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Defs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing

/-!
# Passive markers of a motif
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif

open Analysis.Langlands

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

section

variable {S : PP Mat}

/-- Evaluate the lane against any scalar slot map. -/
def Lane.eval (l : Lane G (Cut S)) (base : Cut S) (tape : Age G → Cut S) : Cut S :=
  base ⊔ Finset.univ.sup fun i => tape (l.f i) ⊗ᵤ l.mark i

/-- Evaluate the motif. -/
def eval (M : Motif G (Cut S)) (base : Cut S) (tape : Age G → Cut S) : Cut S :=
  base ⊔ Finset.univ.sup fun i => (M.lane i).eval base tape

end

section

variable {S : Space}

/-- Atoms partition the unit. -/
structure Lane.Partition (l : Lane G (Cut S)) : Prop where
  cover : Finset.univ.sup l.mark = Cut.unit
  size i : (l.mark i).rk = l.weight i
  total : ∑ i, l.weight i = 1

def Lane.Based (l : Lane G (Cut S)) (s : Set Wire) : Prop :=
  ∀ i, Supports s (l.mark i)

def Partition (M : Motif G (Cut S)) : Prop := ∀ i, (M.lane i).Partition

def Based (M : Motif G (Cut S)) (s : Set Wire) : Prop :=
  ∀ i, (M.lane i).Based s

variable {ι' : Type} [LinearOrder ι']

/-- Passive marker condition. -/

def Lane.Clear (l : Lane G (Cut S)) (T : Stage G ι' S) (k : ι') : Prop :=
  ∀ i, (T.gauge k).cut (l.mark i) = 0

def Clear (M : Motif G (Cut S)) (T : Stage G ι' S) (k : ι') : Prop :=
  ∀ i, (M.lane i).Clear T k

end

end OAI.NumberTheory.Langlands.BlochKato.Motif
