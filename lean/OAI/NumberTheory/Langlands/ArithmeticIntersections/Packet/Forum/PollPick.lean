module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Poll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Crowd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SparsePick
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TaxPeel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BandBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic

/-!
# Sparse polls for weak fee
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G]
variable {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι] {S : Space}

namespace Forum

variable {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

private theorem seed_reach {T : Forum G ι S} {p q : Pack} {D : α → Cut S}
    (c : T.Crowd p q z l m D) (b : Band l z f m) (w : p.wire ≠ q.wire)
    (weak : T.Weak) (σ : α → Set ι) (inf : ∀ a, (σ a).Infinite)
    (sharp : ∀ k < 1, ∀ᶠ i in l, Nonempty (Elbows (c.t i) (scale z) (c.tax i) k))
    (reach : ∀ i j, j ∈ σ i → ∀ s u : Strip G, Test (c.t i).profile s u →
      (T.slots.tile p.chart q.chart j s u).gap (D i) ≤ s.mass * c.tax i) :
    Seam.Seed b p.size q.size D (fun i => T.slots.lost p.chart q.chart (D i)) := by
  refine c.seed b w weak ?_
  intro X Y X₀ Y₀ knee
  have pair : T.slots.Pair p.chart q.chart := ⟨T.slotMDS, T.mobile, w⟩
  let target := Seam.target z p.size q.size X₀ Y₀
  have id : Tendsto (fun k : ℝ => k) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_right nhdsWithin_le_nhds
  have h := id.mul_const target
  rw [one_mul] at h
  apply b.isScale.le_of_close_left h
  filter_upwards [self_mem_nhdsWithin, id (le_mem_nhds zero_lt_one)] with k hk kn
  have e := ((((knee.left_mass.const_sub p.size).sub
    (b.tendsto.const_mul (scale z))).sub b.tendsto).add
    ((((knee.right_mass.const_sub q.size).sub b.tendsto).sub b.tendsto).const_mul (scale z))).const_mul k
  simp only [mul_zero, sub_zero] at e
  refine (b.isScale.of_tendsto e).ge.trans (b.isScale.of_eventually ?_)
  filter_upwards [sharp k hk, c.finance, knee.left, knee.right] with i elbow fee hx hy
  obtain ⟨elbow⟩ := elbow
  have peel := pair.tax_lower (scale_pos z) kn elbow (inf i) (reach i)
    (X := X i) (Y := Y i)
    (by rwa [Chart.width_chart, fee.1]) (by rwa [Chart.width_chart, fee.1])
  rw [Chart.width_chart, Chart.width_chart, fee.1] at peel
  rw [Slots.lost, Cut.gap, ← inf_assoc, inf_idem]
  exact peel

/-- The weak fee assumption suffices for sparse seam seeds and early access. -/
theorem canPoll (T : Forum G ι S) (weak : T.Weak) : T.slots.CanPoll := by
  refine ⟨T.slotMDS, T.mobile, ?_⟩
  intro p q w α l z f m b σ inf
  obtain ⟨t, thinward, outer⟩ := b.outer
  obtain ⟨book⟩ := weak.rent.book q
  let a s := Real.sqrt (book.err s)
  let tax s := a s * s.mass
  have tn (s) : 0 ≤ tax s := mul_nonneg (Real.sqrt_nonneg _) s.mass_pos.le
  have small : Tendsto a (thin z) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (book.tendsto_err z).sqrt
  let E i := {v : Vote G ι | v.i ∈ σ i ∧ Test (t i).profile v.s v.t}
  choose votes sub sparse reach using fun i => T.slots.pick_sparse p.chart q.chart (E i) (tn (t i))
  let D i := T.slots.draw p.chart q.chart (votes i)
  let c : T.Crowd p q z l m D :=
    ⟨False, book, t, thinward, tax ∘ t, a ∘ t, small.comp thinward, by
      filter_upwards [outer] with i k
      refine ⟨k.2, tn _, Real.sqrt_nonneg _, fun _ => ?_,
        votes i, fun _ hv => (sub i hv).2, sparse i, le_rfl⟩
      dsimp only [Function.comp_apply, tax, a]
      rw [mul_right_comm (Real.sqrt _) _, Real.mul_self_sqrt (book.nonneg _), k.2]⟩
  refine ⟨⟨votes, fun i _ hv => (sub i hv).1, ?_, tax ∘ t, fun _ => tn _, ?_, ?_⟩⟩
  · rw [Chart.width_chart, Chart.width_chart]
    refine seed_reach c b w weak σ inf (fun k hk =>
      thinward.eventually (Elbows.eventually_sharp z tax ?_ hk))
      (fun i j e s u h => reach i ⟨j, s, u⟩ ⟨e, h⟩)
    filter_upwards [(T.fine q 1).eventually z] with d hd
    have lim := (book.tiny hd).sqrt
    rw [Real.sqrt_zero] at lim
    exact lim.congr (fun s => (mul_div_cancel_right₀ _ s.mass_pos.ne').symm)
  · refine (small.comp thinward).congr' ?_
    filter_upwards [outer] with i h
    rw [← h.2]
    exact (mul_div_cancel_right₀ _ (t i).mass_pos.ne').symm
  · filter_upwards [outer] with i h
    exact fun v e k => reach i v ⟨e, k.mono h.1⟩

end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
