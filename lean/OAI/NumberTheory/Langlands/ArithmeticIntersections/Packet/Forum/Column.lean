module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.ColumnSeats
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RepeatSeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.ColumnEstimate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Column lower bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G]
variable {ι : Type} [LinearOrder ι] [NoMinOrder ι] {S : Space}

namespace Forum

variable (T : Forum G ι S) {j : ι} {B Z : Cut S} {f : Profile G}

/-- At a strictly smaller rate we absorb any column miss with fixed coefficient,
even when scaling the column. -/
theorem column_error (p : Pack) (hf : f.Jordan) {r} (hr : r < f.moment) (hr₀ : 0 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : ℝ≥0}, 0 < a → a ≤ 1 → ∀ {j B Z}, (T.gauge j).Flat B →
      Apart p.wire B → (T.gauge j).Paid Z →
      (a * r) * (p.size * B.rk - Z.rk) ≤
        (T.gauge j).cash Z + K * (T.slots.atPack p (.single j (a • f)) ⊗ᵤ B).gap Z := by
  obtain ⟨s, b⟩ := T.column_seat p hf hr
  have sp := s.mass_pos
  have pp := p.size_pos
  refine ⟨(p.size / s.mass + 1) * r, by positivity,
    fun {a} ha le {j B Z} k d z => ?_⟩
  have ap : 0 < (a : ℝ) := by exact_mod_cast ha
  obtain ⟨u, lt, count, sat⟩ := T.saturate d j (f := a • s.profile)
    (by rw [Profile.mass_smul]; exact mul_pos ap sp)
  rw [← Upright.axis_rk d]
  refine le_trans (Space.Gauge.column_bound (mul_nonneg ap.le hr₀) _ u
    (fun i hi => (T.flat_atPack_single p (lt i hi) _).tensor k)
    (fun i hi => b (lt i hi) ha le d) sat.le z) ?_
  rw [Profile.mass_smul, Strip.mass_profile] at count
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Cut.gap_nonneg ..))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right count ap.le).trans ?_) hr₀
  rw [add_mul, one_mul, mul_comm (a : ℝ) s.mass, ← div_div, div_mul_cancel₀ _ ap.ne']
  exact add_le_add le_rfl (by exact_mod_cast le)

theorem column_cash {p : Pack} (b : (T.gauge j).Flat B) (a : Apart p.wire B)
    (hf : f.Jordan) (h : T.slots.atPack p (.single j f) ⊗ᵤ B ≤ Z) (z : (T.gauge j).Paid Z) :
    f.moment * (p.size * B.rk - Z.rk) ≤ (T.gauge j).cash Z := by
  rcases f.moment_nonneg.eq_or_lt with eq | pos
  · rw [← eq, zero_mul]; exact Space.Gauge.cash_nonneg ..
  have id : Tendsto (fun r => r) (𝓝[<] f.moment) (𝓝 f.moment) := tendsto_id.mono_right nhdsWithin_le_nhds
  apply le_of_tendsto (id.mul_const _)
  filter_upwards [self_mem_nhdsWithin, id (le_mem_nhds pos)] with r lt le
  obtain ⟨_, _, k⟩ := T.column_error p hf lt le
  simpa [Cut.gap_eq_zero.mpr h] using k zero_lt_one le_rfl b a z

theorem column {p : Pack} (b : (T.gauge j).Flat B) (a : Apart p.wire B)
    (hf : f.Jordan) (h : T.slots.atPack p (.single j f) ⊗ᵤ B ≤ Z) :
    ENNReal.ofReal (f.moment * (p.size * B.rk - Z.rk)) ≤ (T.gauge j).cut Z := by
  by_cases e : (T.gauge j).cut Z = ⊤
  · rw [e]; exact le_top
  change (T.gauge j).Paid Z at e
  exact e.le_iff.mp (T.column_cash b a hf h e)

end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
