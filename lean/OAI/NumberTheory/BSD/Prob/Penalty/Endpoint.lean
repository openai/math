module
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology

namespace OAI.NumberTheory.BSD
open Penalty

variable {L : Type*}

def pairPen (p : Penalty L) (a b : L) (R : ℝ) : Penalty L :=
  p + (one R a + one R b)

theorem push_pairPen {M : Type*} (p : Penalty L) (a b : L) (R : ℝ) (f : L → M) :
    (pairPen p a b R).push f = pairPen (p.push f) (f a) (f b) R := by simp [pairPen]

theorem mem_pairPen (p : Penalty L) (a b : L) (R : ℝ) (x : L) :
    x ∈ pairPen p a b R ↔ x ∈ p ∨ x = a ∨ x = b := by simp [pairPen]

def pairApprox (W : ℝ → Penalty L → ℝ) (a b : L) (t : ℝ) (p : Penalty L) (R : ℝ) : ℝ :=
  W (t + R) (pairPen p a b R) - W (t + R) (pairPen p a a R)

def pairLimit (W : ℝ → Penalty L → ℝ) (a b : L) (t : ℝ) (p : Penalty L) : ℝ :=
  limUnder atTop (pairApprox W a b t p)

namespace Degree
variable [RankLat L] (D : Degree L)
variable {x a b : L} {p : Penalty L} {t s r R z : ℝ}

/-! ### Single test -/

theorem capCost_le (hx : D.reg x) (a) (ht : 0 ≤ t + s) :
    capCost len D.pressure a t s ≤ -D.d x + t * gap a x + s * gap x a := by
  unfold capCost
  have h := D.le_pressure hx t (one (t + s) a)
  rw [one_cost, max_eq_left ht] at h
  cash only [h, congrArg (t * ·) (gap_sub_rev a x)]

theorem le_capCost (ht : 0 ≤ t + s)
    (h : ∀ x, D.reg x → z ≤ -D.d x + t * gap a x + s * gap x a) :
    z ≤ capCost len D.pressure a t s := by
  unfold capCost
  rw [le_sub_comm]
  apply D.pressure_le
  intro x hx
  rw [one_cost, max_eq_left ht]
  cash only [h x hx, congrArg (t * ·) (gap_sub_rev a x)]

theorem capCost_diag_le (hx : D.reg x) (a) (hr : 0 ≤ r) :
    capCost len D.pressure a r r ≤ -D.d x + r * dist x a := by
  rw [dist_comm, dist_eq_d1, d1_eq, mul_add, ← add_assoc]
  exact D.capCost_le hx a (add_nonneg hr hr)

theorem le_capCost_diag (hr : 0 ≤ r)
    (h : ∀ x, D.reg x → z ≤ -D.d x + r * dist x a) :
    z ≤ capCost len D.pressure a r r := by
  apply D.le_capCost (add_nonneg hr hr)
  intro x hx
  rw [add_assoc, ← mul_add, ← d1_eq, ← dist_eq_d1, dist_comm]
  exact h x hx

theorem capCost_diag_eventually_ge (h : ∀ᶠ x in 𝓝[{x | D.reg x}] a, z ≤ - D.d x) :
    ∀ᶠ r in atTop, z ≤ capCost len D.pressure a r r := by
  obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨c, hc⟩ := D.bdd
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop ((z + c) / δ)] with r hr hrc
  apply D.le_capCost_diag hr
  intro x hx
  rcases lt_or_ge (dist x a) δ with hlt | hge
  · exact le_add_of_le_of_nonneg (hδ ⟨hlt, hx⟩) (mul_nonneg hr dist_nonneg)
  · have hbig : z + c ≤ r * dist x a :=
      ((div_le_iff₀ δpos).mp hrc).trans (mul_le_mul_of_nonneg_left hge hr)
    cash only [hc x hx, hbig]

theorem tendsto_capCost_diag (ha : D.reg a)
    (hua : UpperSemicontinuousWithinAt D.d {x | D.reg x} a) :
    Tendsto (fun r => capCost len D.pressure a r r) atTop (𝓝 (-D.d a)) := by
  apply tendsto_order.2
  constructor
  · intro z hz
    obtain ⟨w, hzw, hw⟩ := exists_between hz
    have h : ∀ᶠ x in 𝓝[{x | D.reg x}] a, w ≤ -D.d x :=
      (hua _ (show D.d a < -w by cash only [hw])).mono fun x hx => by cash only [hx]
    exact (D.capCost_diag_eventually_ge h).mono fun _ => lt_of_lt_of_le hzw
  · intro _ hz
    exact Eventually.of_forall fun r => (D.capCost_le_neg ha r r).trans_lt hz

def blur (a : L) (r : ℝ) : ℝ := -capCost len D.pressure a r r - D.d a

theorem blur_nonneg (ha : D.reg a) (r) : 0 ≤ D.blur a r :=
  by unfold blur; cash only [D.capCost_le_neg ha r r]

theorem blur_anti (a) (hr : 0 ≤ r) (h : r ≤ R) :
    D.blur a R ≤ D.blur a r :=
  sub_le_sub (neg_le_neg (D.pressureAx.capCost_mono a (add_nonneg hr hr) h h)) le_rfl

theorem le_blur (hx : D.reg x) (a) (hr : 0 ≤ r) :
    D.d x - D.d a - r * dist x a ≤ D.blur a r := by
  unfold blur
  cash only [D.capCost_diag_le hx a hr]

theorem blur_le (hr : 0 ≤ r)
    (h : ∀ x, D.reg x → D.d x - D.d a - r * dist x a ≤ z) :
    D.blur a r ≤ z := by
  unfold blur
  rw [sub_le_iff_le_add, neg_le]
  apply D.le_capCost_diag hr
  intro x hx
  cash only [h x hx]

theorem tendsto_blur (ha : D.reg a)
    (hua : UpperSemicontinuousWithinAt D.d {x | D.reg x} a) :
    Tendsto (D.blur a) atTop (𝓝 0) := by
  unfold blur
  simpa using (D.tendsto_capCost_diag ha hua).neg.sub_const (D.d a)

/-! ### Endpoint approximant -/

def nudge (a b : L) (t : ℝ) (p : Penalty L) (R : ℝ) : ℝ :=
  D.pressure (t + R) (pairPen p a b R) - R * len a - (D.d a + t * len a - p.cost a)

theorem pairApprox_eq (a b t p R) :
    pairApprox D.pressure a b t p R = D.nudge a b t p R - D.nudge a a t p R := by
  unfold pairApprox nudge; ring

theorem le_nudge (a b) (hx : D.reg x) (t) (p : Penalty L) (hR : 0 ≤ R) :
    D.d x - D.d a + t * (len x - len a) - (p.cost x - p.cost a)
      - R * (gap a x + gap x b) ≤ D.nudge a b t p R := by
  unfold nudge
  have h := D.le_pressure hx (t + R) (pairPen p a b R)
  simp only [pairPen, add_cost, one_cost, max_eq_left hR] at h ⊢
  cash only [h, congrArg (R * ·) (gap_sub_rev a x)]

theorem nudge_le_of (hR : 0 ≤ R)
    (h : ∀ x, D.reg x → D.d x - D.d a + t * (len x - len a) - (p.cost x - p.cost a)
      - R * (gap a x + gap x b) ≤ z) :
    D.nudge a b t p R ≤ z := by
  unfold nudge
  rw [sub_le_iff_le_add, sub_le_iff_le_add]
  apply D.pressure_le
  intro x hx
  simp only [pairPen, add_cost, one_cost, max_eq_left hR]
  cash only [h x hx, congrArg (R * ·) (gap_sub_rev a x)]

theorem nudge_anti (a b t p) (hr : 0 ≤ r) (hR : r ≤ R) :
    D.nudge a b t p R ≤ D.nudge a b t p r :=
  D.nudge_le_of (hr.trans hR) fun _ hx =>
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hR
      (add_nonneg (gap_nonneg ..) (gap_nonneg ..)))).trans (D.le_nudge a b hx t p hr)

theorem pressureBetween_le_nudge (ha : D.reg a) (hab : a ≤ b) (t p) (hR : 0 ≤ R) :
    D.pressureBetween a b t p ≤ D.nudge a b t p R :=
  D.pressureBetween_le ha hab fun _ hx hax hxb => by
    simpa [gap_of_le hax, gap_of_le hxb] using D.le_nudge a b hx t p hR

theorem nudge_bot (b t p) (hR : 0 ≤ R) :
    D.nudge ⊥ b t p R = D.pressure t (p + one R b) := by
  simp only [nudge, len_bot, d_bot, cost_bot, mul_zero, sub_zero, add_zero, pairPen]
  rw [pressure_add, pressure_add _ _ p, (D.penalize p).pressureAx.bot _ hR, add_sub_cancel_right]


/-! ### Quantitative error -/

theorem dist_clamp_le (x : L) (hab : a ≤ b) :
    dist x ((x ⊔ a) ⊓ b) ≤ gap a x + gap x b := by
  apply (dist_triangle _ (x ⊔ a) _).trans
  rw [dist_rank_of_le le_sup_left, dist_comm, dist_rank_of_le inf_le_left]
  rw [← gap_eq (x ⊔ a), gap_eq_sup a, sup_comm a x, gap_eq_sup (x ⊔ a),
    sup_assoc, sup_eq_right.mpr hab, ← gap_eq_sup]

theorem d_clamp_le (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (hx : D.reg x) (hr : 0 ≤ r) :
    D.d x ≤ D.d ((x ⊔ a) ⊓ b) + r * (gap a x + gap x b) + D.blur a r + D.blur b r := by
  have hab' := D.supermod (D.reg_sup hx ha) hb
  rw [sup_assoc, sup_eq_right.mpr hab] at hab'
  have ha' := D.le_blur (D.reg_inf hx ha) a hr
  have hb' := D.le_blur (D.reg_sup hx hb) b hr
  rw [show dist (x ⊓ a) a = gap a x by rw [dist_rank_of_le inf_le_right, gap_eq, inf_comm]] at ha'
  rw [show dist (x ⊔ b) b = gap x b by
    rw [dist_comm, dist_rank_of_le le_sup_right, gap_eq_sup]] at hb'
  cash only [D.supermod hx ha, hab', ha', hb']

private theorem penalty_gap_le (Y : L) {δ : ℝ} (hδ : dist x Y ≤ δ)
    (hR : r + |t| + p.mass ≤ R) :
    t * (len x - len Y) - (p.cost x - p.cost Y) ≤ (R - r) * δ := by
  rw [dist_eq_d1] at hδ
  have h1 : t * (len x - len Y) ≤ |t| * δ := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub_le_d1 ..).trans hδ) (abs_nonneg _)
  have h2 : p.cost Y - p.cost x ≤ p.mass * δ := by
    rw [d1_comm] at hδ
    exact (p.cost_sub_cost_le Y x).trans
      (mul_le_mul_of_nonneg_left ((gap_le_d1 ..).trans hδ) p.mass_nonneg)
  cash only [h1, h2, mul_le_mul_of_nonneg_right hR ((d1_nonneg ..).trans hδ)]

theorem nudge_le (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (hr : 0 ≤ r) (hR : r + |t| + p.mass ≤ R) :
    D.nudge a b t p R ≤ D.pressureBetween a b t p + D.blur a r + D.blur b r := by
  apply D.nudge_le_of ((add_nonneg (add_nonneg hr (abs_nonneg _)) p.mass_nonneg).trans hR)
  intro x hx
  have h := D.le_pressureBetween ha (D.reg_inf (D.reg_sup hx ha) hb)
    (le_inf le_sup_right hab) inf_le_right t p
  cash only [h, D.d_clamp_le ha hab hb hx hr, penalty_gap_le _ (dist_clamp_le x hab) hR]

theorem nudge_diag_le (a) (hr : 0 ≤ r) (hR : r + |t| + p.mass ≤ R) :
    D.nudge a a t p R ≤ D.blur a r := by
  apply D.nudge_le_of ((add_nonneg (add_nonneg hr (abs_nonneg _)) p.mass_nonneg).trans hR)
  intro x hx
  rw [add_comm (gap a x), ← d1_eq, ← dist_eq_d1]
  cash only [D.le_blur hx a hr, penalty_gap_le a (le_refl (dist x a)) hR]

theorem pairApprox_error (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (hr : 0 ≤ r) (hR : r + |t| + p.mass ≤ R) :
    |pairApprox D.pressure a b t p R - D.pressureBetween a b t p| ≤ D.blur a r + D.blur b r := by
  have hR0 := (add_nonneg (add_nonneg hr (abs_nonneg _)) p.mass_nonneg).trans hR
  rw [D.pairApprox_eq, abs_sub_le_iff]
  constructor
  · cash only [D.nudge_le ha hab hb hr hR, D.pressureBetween_le_nudge ha le_rfl t p hR0,
      D.pressureBetween_nonneg ha le_rfl t p]
  · cash only [D.pressureBetween_le_nudge ha hab t p hR0, D.nudge_diag_le a hr hR,
      D.blur_nonneg hb r]


theorem pressureBetween_diag_zero (ha : D.reg a) (t p) :
    D.pressureBetween a a t p = 0 := by
  refine le_antisymm (D.pressureBetween_le ha le_rfl ?_) (D.pressureBetween_nonneg ha le_rfl ..)
  intro x hx hax hxa
  simp [hxa.antisymm hax]

/-! ### Limits -/

theorem tendsto_pressure_pairPen_of_nudge
    (h : Tendsto (D.nudge a b t p) atTop (𝓝 (D.pressureBetween a b t p))) :
    Tendsto (fun R => D.pressure (t + R) (pairPen p a b R) - R * len a) atTop
      (𝓝 (D.d a + t * len a - p.cost a + D.pressureBetween a b t p)) := by
  simpa [nudge] using h.const_add (D.d a + t * len a - p.cost a)

theorem tendsto_pressure_append_of_nudge
    (h : Tendsto (D.nudge ⊥ b t p) atTop (𝓝 (D.pressureBetween ⊥ b t p))) :
    Tendsto (fun R => D.pressure t (p + one R b)) atTop
      (𝓝 (D.pressureBetween ⊥ b t p)) :=
  h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hR => D.nudge_bot b t p hR)

theorem tendsto_pairApprox_of_nudge (ha : D.reg a)
    (hab : Tendsto (D.nudge a b t p) atTop (𝓝 (D.pressureBetween a b t p)))
    (haa : Tendsto (D.nudge a a t p) atTop (𝓝 (D.pressureBetween a a t p))) :
    Tendsto (pairApprox D.pressure a b t p) atTop (𝓝 (D.pressureBetween a b t p)) := by
  rw [D.pressureBetween_diag_zero ha] at haa
  rw [← sub_zero (D.pressureBetween ..)]
  exact (hab.sub haa).congr fun R => (D.pairApprox_eq a b t p R).symm

section

variable (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
variable (hua : UpperSemicontinuousWithinAt D.d {x | D.reg x} a)
variable (hub : UpperSemicontinuousWithinAt D.d {x | D.reg x} b)
include ha hab hb hua hub

theorem tendsto_nudge (t p) :
    Tendsto (D.nudge a b t p) atTop (𝓝 (D.pressureBetween a b t p)) := by
  apply tendsto_order.2
  constructor
  · intro _ hz
    filter_upwards [eventually_ge_atTop 0] with R hR
    exact hz.trans_le (D.pressureBetween_le_nudge ha hab t p hR)
  · intro z hz
    have h := ((D.tendsto_blur ha hua).const_add (D.pressureBetween a b t p)).add
      (D.tendsto_blur hb hub)
    rw [add_zero, add_zero] at h
    obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop 0).and (h.eventually (gt_mem_nhds hz))).exists
    filter_upwards [eventually_ge_atTop (r + |t| + p.mass)] with R hR
    exact (D.nudge_le ha hab hb hr hR).trans_lt hr'

theorem tendsto_pressure_pairPen (t p) :
    Tendsto (fun R => D.pressure (t + R) (pairPen p a b R) - R * len a) atTop
      (𝓝 (D.d a + t * len a - p.cost a + D.pressureBetween a b t p)) :=
  D.tendsto_pressure_pairPen_of_nudge (D.tendsto_nudge ha hab hb hua hub t p)

theorem tendsto_pressure_pair (t : ℝ) :
    Tendsto (fun R => D.pressure (t + R) (one R a + one R b) - R * len a) atTop
      (𝓝 (D.d a + t * len a + D.callBetween a b (-t))) := by
  simpa [pairPen, pressureBetween_zero] using D.tendsto_pressure_pairPen ha hab hb hua hub t 0

theorem tendsto_pairApprox (t p) :
    Tendsto (pairApprox D.pressure a b t p) atTop (𝓝 (D.pressureBetween a b t p)) :=
  D.tendsto_pairApprox_of_nudge ha (D.tendsto_nudge ha hab hb hua hub t p)
    (D.tendsto_nudge ha le_rfl ha hua hua t p)

theorem pairLimit_pressure (t p) :
    pairLimit D.pressure a b t p = D.pressureBetween a b t p :=
  (D.tendsto_pairApprox ha hab hb hua hub t p).limUnder_eq

end

end Degree
end OAI.NumberTheory.BSD
