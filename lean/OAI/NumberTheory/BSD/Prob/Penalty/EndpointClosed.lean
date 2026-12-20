module
public import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint
import OAI.NumberTheory.BSD.Prob.Degree.Opt
import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
import OAI.NumberTheory.BSD.Prob.Degree.Nested
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology

namespace OAI.NumberTheory.BSD.Degree.Closed
open Penalty

variable {L : Type*} [RankLat L] {D : Degree L} (h : D.Closed)
variable {a b : L}
include h

/-! ### Cap cost -/

theorem tendsto_capCost_diag_atTop (ha : ¬D.reg a) :
    Tendsto (fun r => capCost len D.pressure a r r) atTop atTop := by
  refine tendsto_atTop.2 fun z => D.capCost_diag_eventually_ge ?_
  have he : ∀ᶠ x in 𝓝 a, x ∉ {x | D.reg x ∧ -z ≤ D.d x} :=
    (h.level (-z)).isOpen_compl.mem_nhds fun hx => ha hx.1
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx'
  by_contra! hz
  exact hx ⟨hx', by cash only [hz]⟩

theorem le_extd_iff_capCost {z : ℝ} :
    ↑z ≤ D.extd a ↔ ∀ r, 0 ≤ r → capCost len D.pressure a r r ≤ -z := by
  rw [D.coe_le_extd]
  constructor
  · rintro ⟨ha,hz⟩ r _
    exact (D.capCost_le_neg ha r r).trans (neg_le_neg hz)
  · intro hz
    have ha : D.reg a := by
      by_contra! hn
      obtain ⟨r,hr,hlt⟩ := ((eventually_ge_atTop 0).and
        ((h.tendsto_capCost_diag_atTop hn).eventually (eventually_gt_atTop (-z)))).exists
      exact hlt.not_ge (hz r hr)
    refine ⟨ha, neg_le_neg_iff.mp (le_of_tendsto
      (D.tendsto_capCost_diag ha (h.regularUSC _ ha)) ?_)⟩
    exact (eventually_ge_atTop 0).mono hz

theorem exists_capCost (a : L) {t s : ℝ} (ht : 0 ≤ t + s) :
    ∃ x, D.reg x ∧
      capCost len D.pressure a t s = -D.d x + t * gap a x + s * gap x a := by
  let p := one (t + s) a
  let x := (D.penalize p).weak (-t)
  have hx : (D.penalize p).Opt (-t) x := (h.penalize p).opt_weak _
  have xr : D.reg x := hx.reg
  refine ⟨x, xr, ?_⟩
  unfold capCost
  change t * len a - (D.penalize p).call (-t) = _
  rw [← hx.eq, D.d_penalize xr, show p.cost x = (t+s)*gap x a by simp [p, ht]]
  cash only [congrArg (t * ·) (gap_sub_rev a x)]

theorem capCost_eq_zero (hn : ∀ x, D.reg x → D.d x ≤ 0)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    capCost len D.pressure a t s = 0 ↔ D.reg a ∧ D.d a = 0 := by
  obtain ⟨x,hx,e⟩ := h.exists_capCost a (add_nonneg ht.le hs.le)
  have hd := hn x hx
  have h₁ := mul_nonneg ht.le (gap_nonneg a x)
  have h₂ := mul_nonneg hs.le (gap_nonneg x a)
  constructor
  · intro he
    have hax : a ≤ x :=
      gap_eq_zero.mp ((mul_eq_zero.mp (by cash)).resolve_left ht.ne')
    have hxa : x ≤ a :=
      gap_eq_zero.mp ((mul_eq_zero.mp (by cash)).resolve_left hs.ne')
    rw [le_antisymm hax hxa]
    exact ⟨hx, by cash⟩
  · rintro ⟨ha,hda⟩
    cash [D.capCost_le_neg ha t s]

/-! ### Closed endpoint limit -/

private theorem interval_witness (a b t p) (z)
    (hn : ∀ n : ℕ, z ≤ D.nudge a b t p n) :
    ∃ x, D.reg x ∧ a ≤ x ∧ x ≤ b ∧
      z ≤ D.d x - D.d a + t * (len x - len a) - (p.cost x - p.cost a) := by
  let E (n : ℕ) := (D.penalize (pairPen p a b n)).shift (t + n)
  let c (n : ℕ) := z + n * len a + (D.d a + t * len a - p.cost a)
  let q x := D.d x - D.d a + t * (len x - len a) - (p.cost x - p.cost a)
  have eqn n x (hx : D.reg x) : (E n).d x - c n =
      q x - z - n * (gap a x + gap x b) := by
    dsimp [E, c, q]
    rw [(D.penalize _).d_shift hx, D.d_penalize hx]
    simp only [pairPen, add_cost, one_cost, max_eq_left (Nat.cast_nonneg n)]
    cash only [congrArg ((n : ℝ) * ·) (gap_sub_rev a x)]
  have hc : ∀ n, c n ≤ (E n).call 0 := by
    intro n
    have idn : (E n).call 0 = D.pressure (t + n) (pairPen p a b n) := by
      rw [← neg_zero, ← pressure_zero]
      dsimp [E]
      rw [pressure_shift, add_zero, ← pressure_add, add_zero]
    rw [idn]
    specialize hn n
    unfold nudge at hn
    unfold c
    cash only [hn]
  have joint : ∃ x, ∀ n, (E n).reg x ∧ c n ≤ (E n).d x := by
    refine nested_compact E (fun _ => (h.penalize _).shift _) c ?_ hc
    intro n m hnm x hx hm
    refine ⟨hx, ?_⟩
    rw [← sub_nonneg, eqn _ _ hx] at hm ⊢
    exact hm.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm)
      (add_nonneg (gap_nonneg ..) (gap_nonneg ..))))
  obtain ⟨x,hx⟩ := joint
  have xr : D.reg x := (hx 0).1
  have bound (n : ℕ) : n * (gap a x + gap x b) ≤ q x - z :=
    sub_nonneg.mp (by rw [← eqn n x xr]; exact sub_nonneg.mpr (hx n).2)
  have nonpos : gap a x + gap x b ≤ 0 := by
    by_contra! hp
    obtain ⟨n,hn⟩ := exists_nat_gt ((q x - z) / (gap a x + gap x b))
    exact ((div_lt_iff₀ hp).mp hn).not_ge (bound n)
  exact ⟨x, xr, le_of_gap (by cash only [nonpos, gap_nonneg x b]),
    le_of_gap (by cash only [nonpos, gap_nonneg a x]), by simpa [q] using bound 0⟩

section
variable (ha : D.reg a) (hab : a ≤ b)
include ha hab

theorem tendsto_nudge (t p) :
    Tendsto (D.nudge a b t p) atTop (𝓝 (D.pressureBetween a b t p)) := by
  refine tendsto_order.2 ⟨fun z hz =>
    (eventually_ge_atTop 0).mono fun _ hR =>
      hz.trans_le (D.pressureBetween_le_nudge ha hab t p hR), ?_⟩
  intro z hz
  have : ∃ n : ℕ, D.nudge a b t p n < z := by
    by_contra! hn
    obtain ⟨x,hx,hax,hxb,hle⟩ := interval_witness h a b t p z hn
    exact hz.not_ge (hle.trans (D.le_pressureBetween ha hx hax hxb t p))
  obtain ⟨n,hn⟩ := this
  filter_upwards [eventually_ge_atTop (n : ℝ)] with R hR
  exact (D.nudge_anti a b t p (Nat.cast_nonneg n) hR).trans_lt hn

theorem tendsto_pressure_pairPen (t p) :
    Tendsto (fun R => D.pressure (t + R) (pairPen p a b R) - R * len a) atTop
      (𝓝 (D.d a + t * len a - p.cost a + D.pressureBetween a b t p)) :=
  D.tendsto_pressure_pairPen_of_nudge (h.tendsto_nudge ha hab t p)

theorem tendsto_pressure_pair (t : ℝ) :
    Tendsto (fun R => D.pressure (t + R) (one R a + one R b) - R * len a) atTop
      (𝓝 (D.d a + t * len a + D.callBetween a b (-t))) := by
  simpa [pairPen, pressureBetween_zero] using h.tendsto_pressure_pairPen ha hab t 0

theorem tendsto_pairApprox (t p) :
    Tendsto (pairApprox D.pressure a b t p) atTop (𝓝 (D.pressureBetween a b t p)) :=
  D.tendsto_pairApprox_of_nudge ha (h.tendsto_nudge ha hab t p)
    (h.tendsto_nudge ha le_rfl t p)

theorem pairLimit_pressure (t p) :
    pairLimit D.pressure a b t p = D.pressureBetween a b t p :=
  (h.tendsto_pairApprox ha hab t p).limUnder_eq

end

theorem tendsto_pressure_append (b t p) :
    Tendsto (fun R => D.pressure t (p + one R b)) atTop (𝓝 (D.pressureBetween ⊥ b t p)) :=
  D.tendsto_pressure_append_of_nudge (h.tendsto_nudge D.reg_bot bot_le t p)

theorem tendsto_pressure_one (b : L) (t : ℝ) :
    Tendsto (fun R => D.pressure t (one R b)) atTop (𝓝 (D.callOn b (-t))) := by
  simpa [pressureBetween_zero] using h.tendsto_pressure_append b t 0

end OAI.NumberTheory.BSD.Degree.Closed
