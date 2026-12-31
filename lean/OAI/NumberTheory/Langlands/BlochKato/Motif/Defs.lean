module

public import OAI.Analysis.Langlands.AgeBasic

/-!
# Masked relative prescriptions

Finite syntax common to D6 (Motif prices), D8 (packet convolution)
and the P8 local price comparison. A motif is a finite family of lanes
with disjoint scalar caps; on each lane there is an independent finite
partition of passive predicates ("atoms"). A scalar age in each atom.
All validity conditions are extrinsic. Use `L = Cut S` (untyped packet arrays).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (L : Type)

/-- One lane. Marker predicates should partition the full unit. -/
structure Motif.Lane where
  cap : Age G
  I : Type
  [fintype : Fintype I]
  mark : I → L
  f : I → Age G
  weight : I → ℝ

/-- Masked ages. -/
structure Motif where
  ι : Type
  [fintype : Fintype ι]
  lane : ι → Motif.Lane G L

namespace Motif

attribute [instance] fintype Lane.fintype
variable {G L}

section Lane
variable (l : Lane G L)

/-- Expected age. -/
def Lane.mean : Age G := ∑ i, l.weight i • l.f i

/-- Compact ages fitting a cap. No conditions here on predicates or weights. -/
structure Lane.Fits : Prop where
  nonneg : 0 ≤ l.cap
  compact : l.cap.Compact
  age_nonneg i : 0 ≤ l.f i
  age_le i : l.f i ≤ l.cap

/-- Relabel predicates. -/
def Lane.map {L' : Type} (e : L → L') : Lane G L' :=
  { l with mark := fun i => e (l.mark i) }


end Lane

variable (M : Motif G L)

/-- Total expected age. -/
def mean : Age G := ∑ i, (M.lane i).mean

/-- Total cap. -/
def cap : Age G := ∑ i, (M.lane i).cap

/-- Compact ages on each lane and mutually disjoint caps. -/
structure Fits : Prop where
  lanes i : (M.lane i).Fits
  disjoint : Pairwise (fun i j => (M.lane i).cap ⊓ (M.lane j).cap = 0)

/-- Relabel predicates. -/
def map {L' : Type} (e : L → L') : Motif G L' where
  ι := M.ι
  lane i := (M.lane i).map e

end OAI.NumberTheory.Langlands.BlochKato.Motif
