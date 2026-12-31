module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RentLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Column
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.CutLimit

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Ledger.Shuttle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank

/-!
# Single-probe accounting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}
namespace Duet
variable {T : Forum G ι S} {j : ι} {p q : Pack}

variable {L : Ledger T j p q} {a d r K σ : ℝ}

/-- The shuttle pays for the probe's slice of the horizontal objective;
the column estimate pays for the missing width. -/
theorem Ledger.meter {V U X D : Cut S} {c w v : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : 0 ≤ r) (hK : 0 ≤ K) (le : U ≤ V)
    (shuttle : ∀ Z c, L.pay Z c → v ≤ c + d * Z.gap V + a * U.gap Z)
    (column : ∀ Z c, L.pay Z c → r * (w - Z.rk) ≤ c + K * V.gap Z)
    (probe : L.pay X c) (dist_le : dist V X ≤ σ)
    (flat : D ∈ closure {Z | L.pay Z 0}) :
    v + r * w ≤ c + (d + a + K) * σ + a * U.gap D + r * (X.rk + D.rk) := by
  have pair : Continuous (fun Z : Cut S => (U, Z)) := continuous_const.prodMk continuous_id
  have cg : Continuous U.gap := by
    have h := Cut.continuous_gap.comp pair
    exact h
  have cl : IsClosed {D | v + r * w ≤ c + (d + a + K) * σ + a * U.gap D + r * (X.rk + D.rk)} :=
    isClosed_le continuous_const
      ((continuous_const.add (continuous_const.mul cg)).add
        (continuous_const.mul (continuous_const.add Cut.continuous_rk)))
  refine closure_minimal ?_ cl flat
  intro D flat
  simp only [mem_ofPred_eq] at flat ⊢
  obtain ⟨e, f, jn, mt, pay⟩ := L.rebate probe flat (.inl le_rfl)
  have g := (Cut.gap_le_dist ..).trans dist_le
  have g₁ : (X ⊓ D).gap V ≤ σ := by
    rw [dist_comm] at dist_le
    exact (Cut.gap_mono inf_le_left le_rfl).trans ((Cut.gap_le_dist ..).trans dist_le)
  have g₂ : U.gap (X ⊓ D) ≤ σ + U.gap D := by
    nth_rw 1 [← inf_eq_right.mpr le]
    exact (Cut.gap_inf ..).trans (add_le_add g le_rfl)
  have g₃ : V.gap (X ⊔ D) ≤ σ := (Cut.gap_mono le_rfl le_sup_left).trans g
  linear_combination shuttle _ _ mt + column _ _ jn + pay +
    d * g₁ + a * g₂ + K * g₃ + r * Cut.rk_sup_le X D

private theorem multiple (p : Pack) {c : Cell G} {P : Strip G → Prop}
    (h : ∀ᶠ s in c.tiny, P s) : ∃ s : Strip G, (∃ k : ℕ, k * s.mass = p.size) ∧ P s := by
  obtain ⟨δ, hd, g⟩ := Cell.eventually_tiny.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt (p.size / c.area / δ)
  have a := div_pos p.size_pos c.area_pos
  have b := (div_pos a hd).trans hn
  refine ⟨_, ⟨n, ?_⟩, g _ (div_pos a b) ((div_lt_iff₀ b).mpr ((div_lt_iff₀' hd).mp hn))⟩
  rw [Strip.mass_eq]
  change _ * (c.area * (_ / _)) = _
  rw [mul_left_comm, mul_div_cancel₀ _ b.ne', mul_div_cancel₀ _ c.area_pos.ne']

variable {b ε : ℝ} {Y D : Cut S}

private theorem q_rk (q : Pack) : (Cut.axis q.keys : Cut S).rk = q.size := by
  rw [Cut.rk_axis, q.card_keys]; rfl

private theorem small_probe (L : Ledger T j p q) {δ : ℝ} (hd : 0 < δ) (c : Cell G) :
    ∀ᶠ s in c.tiny, ∀ X, dist (T.seat p j s ⊗ᵤ Cut.axis q.keys) X ≤ δ * s.mass → X.rk ≤ δ := by
  have k := ((Strip.tendsto_mass_tiny c).mul_const q.size).add
    ((Strip.tendsto_mass_tiny c).const_mul δ)
  rw [zero_mul, mul_zero, add_zero] at k
  filter_upwards [k.eventually_le_const hd] with s small X e
  rw [dist_comm] at e
  have x := (le_abs_self _).trans ((Cut.abs_rk_sub_le_dist ..).trans e)
  rw [PreForum.seat, (T.mobile.upright ..).rk L.apart, q_rk, T.slotMDS.rk_atPack,
      MP.mass_single, Strip.mass_profile] at x
  exact ((sub_le_iff_le_add'.mp x).trans
    (add_le_add (mul_le_mul_of_nonneg_right (min_le_right ..) q.size_pos.le) le_rfl)).trans small

variable [NoMinOrder ι] [SecondCountableTopology G] [T2Space G]

theorem Ledger.cell (ha : 0 ≤ a) (hd : 0 ≤ d) (le : Y ≤ Cut.axis q.keys)
    (flat : D ∈ closure {Z | L.pay Z 0})
    {c : Cell G} (g : T.good p 1 c) (hr : 0 ≤ r) (lt : r < c.tv)
    (shuttle : ∀ᶠ s in c.tiny, (∃ k : ℕ, k * s.mass = p.size) →
      ∀ Z c, L.pay Z c → b * s.mass ≤
        c + d * Z.gap (T.seat p j s ⊗ᵤ Cut.axis q.keys) +
          a * (T.seat p j s ⊗ᵤ Y).gap Z)
    (cov : ∀ᶠ s in c.tiny, (T.seat p j s ⊗ᵤ Y).gap D ≤ ε * s.mass) :
    b + r * (p.size * q.size) ≤ p.size * q.size * c.tv + a * ε + r * D.rk := by
  obtain ⟨K, hK, col⟩ := T.column_error p (c.jordan_strip 1)
    ((lt_div_iff₀ c.area_pos).mp lt) (mul_nonneg hr c.area_pos.le)
  have id : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have lim := (id.const_mul (1 + d + a + K + r)).const_add
    (p.size * q.size * c.tv + a * ε + r * D.rk)
  rw [mul_zero, add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  obtain ⟨s, m, sh, cv, sm, eq, age, X, pay, miss⟩ := multiple p
    (shuttle.and (cov.and ((small_probe L hδ c).and (c.eventually_tiny_cell.and
      (((c.tendsto_age_tiny.mono_right nhdsWithin_le_nhds).eventually_le_const
        zero_lt_one).and (L.thin g δ hδ))))))
  subst c
  rw [s.profile_moment] at pay
  have pos := s.mass_pos
  have k := Ledger.meter ha hd (mul_nonneg hr s.mass_pos.le) hK
    (Cut.tensor_mono le_rfl le) (sh m) (w := p.size * q.size) ?_ pay miss flat
  · apply le_of_mul_le_mul_right _ s.mass_pos
    linear_combination k + a * cv + (r * s.mass) * sm X miss
  · intro Z w hz
    let t : ℝ≥0 := ⟨s.age, s.pos.le⟩
    have prof : t • s.cell.strip 1 = s.profile := s.cell.strip_smul _
    have rate : (t : ℝ) * (r * s.cell.area) = r * s.mass := by
      rw [Strip.mass_eq]
      change s.age * _ = _
      ring
    have k := col (a := t) s.pos age ((T.gauge j).flat_axis _) L.apart (L.paid hz)
    rw [prof, rate, q_rk] at k
    exact k.trans (add_le_add (L.receipt hz) le_rfl)

omit [SecondCountableTopology G] [T2Space G] in
private theorem tendsto_tv (z : TimeGroup G) : Tendsto Cell.tv (Cell.near z) (𝓝 (scale z)) := by
  intro u hu
  have k : ∀ᶠ s in thin z, s.profile.moment / s.mass ∈ u :=
    Strip.tendsto_moment_div_mass z hu
  change ∀ᶠ c in Cell.near z, c.tv ∈ u
  filter_upwards [eventually_thin.mp k] with c kc
  obtain ⟨s, e, rfl⟩ := (kc.and c.eventually_tiny_cell).exists
  rwa [Strip.profile_moment, mul_div_cancel_right₀ _ s.mass_pos.ne'] at e

/-- Local analogue of the upper vertical price estimate (at a slightly
discounted width charge). -/
theorem Ledger.Fare.cover {z : TimeGroup G} (h : L.Fare a d Y b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (lt : d < p.size * scale z) (y : Apart p.wire Y) (le : Y ≤ Cut.axis q.keys)
    (flat : D ∈ closure {Z | L.pay Z 0})
    (cov : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ s in Packet.thin z, (T.seat p j s ⊗ᵤ Y).gap D ≤ ε * s.mass) :
    b ≤ scale z * D.rk := by
  have id : Tendsto (fun r => r) (𝓝[<] (scale z)) (𝓝 (scale z)) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have lim := (id.mul_const D.rk).add
    ((id.const_sub (scale z)).const_mul (p.size * q.size + a))
  rw [sub_self, mul_zero, add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, id.eventually_const_le (scale_pos z)] with r lt' hr
  change r < scale z at lt'
  suffices b + r * (p.size * q.size) ≤
      p.size * q.size * scale z + a * (scale z - r) + r * D.rk by
    linear_combination this
  have lim' := (((tendsto_tv z).const_mul (p.size * q.size)).add_const
    (a * (scale z - r))).add_const (r * D.rk)
  apply ge_of_tendsto lim'
  filter_upwards [(tendsto_tv z).eventually (eventually_gt_nhds lt'), (T.fine p 1).eventually z,
    eventually_thin.mp (h.shuttle ha hd lt y le),
    eventually_thin.mp (cov _ (sub_pos.mpr lt'))] with c tv g sh cv
  exact Ledger.cell ha hd le flat g hr tv sh cv

end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
