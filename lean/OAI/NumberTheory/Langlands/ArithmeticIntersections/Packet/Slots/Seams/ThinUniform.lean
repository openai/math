module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BandBasic
import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Band limit locally uniform in center, age threshold cell by cell
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

namespace Slots

/-- The normalized full triangle rank in a thin band tends to d+qe.
Uniformity for small cells in the sense of Fine: locally around any point,
for all sufficiently small cells; then for all sufficiently small ages
(threshold may depend on the cell, hence works for finite cell families).
Centers anywhere on that closed cell. -/
theorem Seams.band_fine {A : Slots G ι S} (s : A.Seams)
    {P Q : Chart G ι} (h : P.wire ≠ Q.wire)
    (hp : 0 < P.width) (hq : 0 < Q.width)
    {ε : ℝ} (he : 0 < ε) :
    Cell.Fine (fun c => ∀ᶠ t in c.tiny, ∀ z ∈ closure c.set,
      dist ((A.box P Q).size (A.tri P Q t.profile) / t.mass)
        (P.width + scale z * Q.width) < ε) := by
  rw [Cell.fine_iff]
  intro z
  let f (z : TimeGroup G) := P.width + scale z * Q.width
  have cont : Continuous f :=
    continuous_const.add (continuous_scale.mul continuous_const)
  have loc : {w | dist (f z) (f w) < ε/2} ∈ 𝓝 z :=
    ((continuous_const.dist cont).tendsto z)
      (gt_mem_nhds (by simpa using half_pos he))
  have k := Metric.tendsto_nhds.mp (s.band_size (Band.thin z) h hp hq) _ (half_pos he)
  filter_upwards [Cell.eventually_closure_subset loc, eventually_thin.mp k] with c sub limit
  filter_upwards [limit] with t ht w hw
  exact (dist_triangle _ (f z) _).trans_lt ((add_lt_add ht (sub hw)).trans_eq (add_halves _))

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
