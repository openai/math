module

public import OAI.NumberTheory.Langlands.BlochKato.MarkerBridge.Gust

/-!
# Arithmetic closure of good rays under disjoint summation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.MarkerBridge

open ArithmeticIntersections Packet Mega Mark

section
open Arith
variable {R : Arith} [LengthComplete R.G]
variable [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
variable {v : R.Place} (s : Specialization v) [s.Good]
variable (A : Row R.B)

private theorem rebate_bound (h : A.bdl.Neutral)
    {x y : A.bdl.Cut} (hx : A.bdl.height x ≠ ⊤) (hy : A.bdl.height y ≠ ⊤)
    (d : x ⊓ y = ⊥) :
    ∃ L : ℝ, ∀ z, s.returnJ A z x + s.returnJ A z y ≤ s.returnJ A z (x ⊔ y) + L := by
  have ex (i) (hi : A.bdl.height i ≠ ⊤) : ∃ a : ℝ, A.bdl.d i = (a : EReal) := by
    have fin := (A.bdl.height_ne_top_iff i).mp hi
    exact ⟨_, (EReal.coe_toReal ((h.nonpos i).trans_lt (by simp)).ne fin).symm⟩
  obtain ⟨a,ha⟩ := ex x hx
  obtain ⟨b,hb⟩ := ex y hy
  refine ⟨-(a+b)/v.weight, ?_⟩
  intro z
  induction z using (v.denseRange_pt A).induction_on with
  | hp =>
    exact isClosed_le ((s.continuous_returnJ A _).add (s.continuous_returnJ A _))
      ((s.continuous_returnJ A _).add continuous_const)
  | ih u =>
    have e := u.form.rep.d_add_d_le x y
    rw [d, u.form.rep.d_bot, add_zero] at e
    change u.form.d x + u.form.d y ≤ u.form.d (x ⊔ y) at e
    rw [s.d_returnJ, s.d_returnJ, s.d_returnJ, ha, hb,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add] at e
    have t := EReal.coe_le_coe_iff.mp (e.trans (add_le_of_nonpos_left (h.nonpos _)))
    apply (mul_le_mul_iff_right₀ v.weight_pos).mp
    rw [mul_add _ (s.returnJ A _ (x ⊔ y)), mul_div_cancel₀ _ v.weight_pos.ne']
    linarith

private theorem tip_strip {x y : A.bdl.Cut} (h : x ≤ y)
    {t : ℝ} (ht : 0 ≤ t) (k : ℝ) :
    s.returnJ A (BT.shift (Place.Lat.pt (s.strip 0 t A.bdl y)) k) x =
      (t+k) * Ranked.rk x := by
  have b : (s.strip 0 t A.bdl y).Between 0 t :=
    ⟨ht, by simpa [min_eq_left ht] using s.strip_lower 0 t A.bdl y, s.strip_upper _ _ _ _⟩
  rw [s.returnJ_shift, s.returnJ_pt A b,
    inf_eq_left.mpr (s.monotone_strip 0 t A.bdl h), s.rank_strip,
    min_eq_left ht, width, sub_zero, max_eq_left ht]
  simp only [mul_zero, zero_add, zero_mul, sub_zero, add_mul]
  rfl

end

variable {R : Arith} {W : Wires R} {M : Mega W} {r : Regs finiteKit.groupoid R}
variable (m : MarkerBridge r M)
variable [M.Quality] [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
variable {v : M.S.Place} (s : Arith.Specialization v) [s.Good]
variable (c : PosReal)

theorem goodwill_eq (p) (z : m.Yard s c) :
    m.goodwill s c p z = s.returnJ M.hubRow z.ref.pt (M.repCut p) := by
  rw [goodwill, margin_eq, LMS.Centered.rk_eq z.centered, neg_zero, shift_zero, prize_single]

private theorem on_vapor {p q : M.space.pred Mat.one} (h : p ≤ q) {t} (ht : 0 ≤ t) :
    m.goodwill s c p (m.vapor s c q t) =
      (t + -rk (M.sun s q t)) * rk (M.repCut p) := by
  rw [goodwill_eq, ref_vapor, Cell.pt_shift, pt_sun, sunPt, max_eq_left ht]
  exact tip_strip s M.hubRow (M.repCut_mono h) ht _

/-- A disjoint sum of two rays in a convex pool lies in the pool if
both input predicates have finite arithmetic height. -/
theorem refracts_sup {S : Set (m.Yard s c)}
    (co : GeoConvex S) (cl : IsClosed S) (o : 0 ∈ S)
    {p q : M.space.pred Mat.one}
    (hp : M.hub.height (M.repCut p) ≠ ⊤)
    (hq : M.hub.height (M.repCut q) ≠ ⊤)
    (d : p ⊓ q = ⊥)
    (ip : m.Refracts s c p S) (iq : m.Refracts s c q S) :
    m.Refracts s c (p ⊔ q) S := by
  have dj : M.repCut p ⊓ M.repCut q = ⊥ := by rw [← repCut_inf, d, repCut_bot]
  obtain ⟨L,hL⟩ := rebate_bound s M.hubRow M.quality.neutral hp hq dj
  refine m.refracts_pair s c _ co cl o ip iq L ?_ ?_
  · intro z
    rw [goodwill_eq, goodwill_eq, goodwill_eq, repCut_sup]
    exact hL _
  · intro t ht
    rw [on_vapor _ _ _ le_rfl ht, on_vapor _ _ _ le_sup_left ht,
      on_vapor _ _ _ le_sup_right ht, ← mul_add,
      ← Ranked.rk_sup_add_rk_inf, dj, Sb.rk_bot, add_zero, repCut_sup]

private theorem gust_pair {p q : M.space.pred Mat.one} (h : p ≤ q) {t} (ht : 0 ≤ t) :
    (m.gust s c p).busemann 0 ((m.gust s c q).ray 0 t)
      = -(c:ℝ)^2 * (t * (1-rk q) * rk p) := by
  have k (i) : rk (M.repCut i) = rk i := M.quality.rank_repCut i
  have kt : rk (M.sun s q t) = t * rk q := by
    rw [← Cell.rk_pt, pt_sun, sunPt, max_eq_left ht, Arith.Place.Lat.rank_pt,
      dim_hub, div_one, s.rank_strip, min_eq_left ht, Arith.width, sub_zero,
      max_eq_left ht, mul_zero, zero_add]
    exact congrArg (t * ·) (k q)
  rw [gust_ray _ _ _ _ ht, gust_busemann m s c p 0]
  change _ * m.goodwill s c p _ = _
  rw [on_vapor _ _ _ h ht, k, kt]
  ring

private theorem gust_speed (p : M.space.pred Mat.one) :
    dist (m.gust s c p) 0 ^ 2 = (c:ℝ)^2 * ((1-rk p) * rk p) := by
  have e := m.gust_pair s c (p := p) le_rfl zero_le_one
  rw [Tits.busemann_ray _ _ zero_le_one] at e
  linarith

theorem dist_vapor_sq_le {p q : M.space.pred Mat.one} (h : p ≤ q) {t} (ht : 0 ≤ t) :
    dist (m.vapor s c p t) (m.vapor s c q t) ^ 2 ≤
      (c*t)^2 * (rk q - rk p) := by
  rw [← gust_ray _ _ _ _ ht, ← gust_ray _ _ _ _ ht]
  refine ((m.gust s c p).dist_ray_sq_le 0 _ ht).trans ?_
  rw [gust_speed, dist_comm, Tits.dist_ray_base _ _ ht, mul_pow t, gust_speed, gust_pair _ _ _ h ht]
  linarith [sq_nonneg ((c*t)*(rk q - rk p))]

theorem refracts_approx {S : Set (m.Yard s c)} (cl : IsClosed S)
    (p : M.space.pred Mat.one)
    (k : ∀ ε : ℝ, 0 < ε → ∃ q, p ≤ q ∧ rk q - rk p < ε ∧ m.Refracts s c q S) :
    m.Refracts s c p S := by
  intro t ht
  rw [← cl.closure_eq]
  refine Metric.mem_closure_iff.mpr ?_
  intro ε he
  obtain ⟨q,h,z,w⟩ := k (ε^2 / (1 + (c*t)^2)) (by positivity)
  refine ⟨_, w _ ht, lt_of_pow_lt_pow_left₀ 2 he.le ((dist_vapor_sq_le _ _ _ h ht).trans_lt ?_)⟩
  have l := (lt_div_iff₀ (by positivity : 0 < 1 + (c*t)^2)).mp z
  linarith [Ranked.rk_strictMono.monotone h]

end OAI.NumberTheory.Langlands.BlochKato.MarkerBridge
