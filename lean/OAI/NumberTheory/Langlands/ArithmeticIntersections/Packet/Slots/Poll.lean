module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Survey

/-!
# Sparse seam seed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

namespace Slots


variable {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

/-- Poll comparing two charts across a seam. Initial data towards a Ballot:
seed rather than full seam kernel laws, and access against the eligible
initial tiles rather than arbitrary epochs. -/
structure Poll (A : Slots G ι S) (P Q : Chart G ι) (b : Band l z f m) (σ : α → Set ι) where
  votes : α → Set (Vote G ι)
  early (a) (v) : v ∈ votes a → v.i ∈ σ a
  seed : Seam.Seed b P.width Q.width (fun a => A.draw P Q (votes a))
    (fun a => A.lost P Q (A.draw P Q (votes a)))
  tax : α → ℝ
  nonneg (a) : 0 ≤ tax a
  small : Tendsto (fun a => tax a / m a) l (𝓝 0)
  access : ∀ᶠ a in l, ∀ v : Vote G ι, v.i ∈ σ a → Test (f a) v.s v.t →
    (A.piece P Q v).gap (A.draw P Q (votes a)) ≤ v.s.mass * tax a

structure CanPoll (A : Slots G ι S) : Prop where
  mds : A.MDS
  mobile : A.Mobile
  poll {p q : Pack} (sep : p.wire ≠ q.wire)
      {α : Type} {l : Filter α} {z f m} (b : Band l z f m) (σ : α → Set ι)
      (inf : ∀ a, (σ a).Infinite) :
    Nonempty (A.Poll p.chart q.chart b σ)

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
