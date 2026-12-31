module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.MPZoom

/-!
# Zoom coverage in a priced forum
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup
variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}

/-- *Budding*. If we have good (possibly inexact) height proxies near two slots,
then a large part F of the first slot propagates by all fitting zooms to a
single good cover of the second slot's **corresponding parts**. -/
def Slots.Bud (A : Slots G ι S) (h : ι → S.Gauge) : Prop :=
  ∀ {i : ι} {p q : Pack} {X Y : Profile G} {k r t : ℝ},
    p.wire ≠ q.wire → X.mass < p.size → Y.mass < q.size →
    0 < k → 0 ≤ r → 0 ≤ t →
    (∃ x, h i x + ENNReal.ofReal (2*k*dist (A.core p (.single i X)) x) ≤ ENNReal.ofReal r) →
    (∃ y, h i y + ENNReal.ofReal (2*k*dist (A.core q (.single i Y)) y) ≤ ENNReal.ofReal t) →
    ∃ (F : Profile G) (N : S.pred Mat.one),
      F ≤ X ∧ k * (X.mass - F.mass) ≤ p.size * r ∧
      h i N ≤ ENNReal.ofReal t ∧ k * (q.size * S.len N - Y.mass) ≤ q.size * t ∧
      ∀ z : TimeGroup G, X.mass + scale z * q.size < p.size → X.zoom z ≤ Y →
        A.core q (.single i (F.zoom z)) ≤ N

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
