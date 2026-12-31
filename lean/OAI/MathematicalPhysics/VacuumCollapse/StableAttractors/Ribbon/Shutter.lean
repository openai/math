module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv -- internal
import Mathlib.Analysis.Calculus.Deriv.MeanValue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- internal

/-!
# The shutter and the taper

Ordinary calculus for the smooth shutter and its primitive.
At symbol level we get estimates in terms of the taper (not just in the bulk):
derivatives cost inverse shutter width, modulo subpower losses, even relative
to the local taper size. This rests on one-sided interpolation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Shutter

set_option autoImplicit false

open scoped Accelerate

public section
noncomputable section

open scoped Dominance
open scoped ContDiff

/-! Helpers on smooth primitives and their tails, also used for the transverse profile. -/

section
variable {f : ℝ → ℝ} {a b r u : ℝ}

lemma primitive_smooth (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    let g := fun x => ∫ t in a..x, f t
    ContDiff ℝ ∞ g ∧ ∀ x, HasDerivAt g (f x) x := /-impl-/ by
  intro g
  have h := hf.continuous
  have d x : HasDerivAt g (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  refine ⟨?_, d⟩
  rw [show (∞ : ℕ∞ω) = ∞+1 by simp, contDiff_succ_iff_deriv,
    show deriv g = f from funext fun x => (d x).deriv]
  exact ⟨fun x => (d x).differentiableAt, by simp, hf⟩

lemma left_tail (ha : a ≤ r) (hu : u ≤ r) (h : ∀ x ≤ r, f x = 0) :
    ∫ t in a..u, f t = 0 := /-impl-/
  (intervalIntegral.integral_congr (g := fun _ => 0)
    (fun _ hx => h _ (hx.2.trans (max_le ha hu)))).trans intervalIntegral.integral_zero

lemma right_tail (hf : Continuous f) (hu : r ≤ u) (hb : r ≤ b)
    (h : ∀ x ≥ r, f x = 0) :
    ∫ t in a..u, f t = ∫ t in a..b, f t := /-impl-/ by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ b) (hf.intervalIntegrable ..)]
  have hz := intervalIntegral.integral_congr (g := fun _ => 0) (μ := MeasureTheory.volume)
    (fun _ hx => h _ ((le_min hb hu).trans hx.1))
  rw [hz, intervalIntegral.integral_zero, add_zero]

end

/-! ## Ordinary estimates -/

section
variable {r ℓ u : ℝ}

-- begin internal

private lemma bump_smooth : ContDiff ℝ ∞ bump :=
  expNegInvGlue.contDiff.comp <| contDiff_const.sub ((contDiff_const.mul contDiff_id).pow _)

private lemma mass_pos : 0 < mass := by
  apply intervalIntegral.integral_pos (by norm_num)
    (bump_smooth.continuous.pow _).continuousOn (fun x _ => sq_nonneg _)
  exact ⟨0, ⟨by norm_num, by norm_num⟩, pow_pos (expNegInvGlue.pos_of_pos (by norm_num)) _⟩

private lemma anti {x y : ℝ} (h : |x| ≤ |y|) : χ r y ≤ χ r x := by
  refine div_le_div_of_nonneg_right (expNegInvGlue.monotone (sub_le_sub_left ?_ _))
    (Real.sqrt_nonneg _)
  rw [sq_le_sq, abs_mul, abs_div, abs_mul, abs_div]
  gcongr

-- end internal

theorem χ_nonneg (r u : ℝ) : 0 ≤ χ r u := /-impl-/
  div_nonneg (expNegInvGlue.nonneg _) (Real.sqrt_nonneg _)

theorem χ_le (r u : ℝ) : χ r u ≤ χ 1 0 := /-impl-/ by
  simpa [χ] using anti (r := r) (x := 0) (y := u) (by simp)

theorem χ_eq_zero (hr : 0 < r) (h : r/2 ≤ |u|) : χ r u = 0 := /-impl-/ by
  rw [χ, bump, expNegInvGlue.zero_of_nonpos, zero_div]
  rw [sub_nonpos, ← one_pow 2, sq_le_sq, abs_one, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), abs_div, abs_of_pos hr,
    ← mul_div_assoc, le_div_iff₀ hr]
  linarith

theorem W_nonneg (hr : 0 < r) (u : ℝ) : 0 ≤ W r u := /-impl-/
  div_nonneg (sq_nonneg _) hr.le

theorem W_eq_zero (hr : 0 < r) (h : r/2 ≤ |u|) : W r u = 0 := /-impl-/ by
  simp [W, χ_eq_zero hr h]

theorem χ_smooth (r : ℝ) : ContDiff ℝ ∞ (χ r) := /-impl-/
  (bump_smooth.comp (contDiff_id.div_const _)).div_const _

theorem W_smooth (r : ℝ) : ContDiff ℝ ∞ (W r) := /-impl-/
  ((χ_smooth _).pow _).div_const _

theorem V_deriv (r u : ℝ) : HasDerivAt (V r) (W r u) u := /-impl-/
  (primitive_smooth (W_smooth r) _).2 _

theorem V_smooth (r : ℝ) : ContDiff ℝ ∞ (V r) := /-impl-/
  (primitive_smooth (W_smooth r) _).1

theorem T_smooth (r ℓ : ℝ) : ContDiff ℝ ∞ (T r ℓ) := /-impl-/
  ((χ_smooth _).add contDiff_const).div_const _

theorem V_eq_zero (hr : 0 < r) (h : u ≤ -r/2) : V r u = 0 := /-impl-/
  left_tail (by linarith) h fun x hx =>
    W_eq_zero hr ((show r/2 ≤ -x by linarith).trans (neg_le_abs x))

theorem V_eq_one (hr : 0 < r) (h : r/2 ≤ u) : V r u = 1 := /-impl-/ by
  rw [V, right_tail (W_smooth r).continuous h (show r/2 ≤ 2*r by linarith)
    (fun x hx => W_eq_zero hr (hx.trans (le_abs_self x)))]
  simp only [W, χ, div_pow, Real.sq_sqrt mass_pos.le, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_div (fun x => bump x ^ 2) hr.ne',
    mul_div_cancel_right₀ _ hr.ne', mul_div_cancel_right₀ _ hr.ne']
  change r * mass / mass / r = 1
  field_simp [mass_pos.ne']

theorem V_mono (hr : 0 < r) : Monotone (V r) := /-impl-/
  monotone_of_hasDerivAt_nonneg (V_deriv r) (W_nonneg hr)

theorem V_nonneg (hr : 0 < r) (u : ℝ) : 0 ≤ V r u := /-impl-/ by
  simpa [V_eq_zero hr (min_le_left (-r/2) u)] using V_mono hr (min_le_right (-r/2) u)

theorem V_le_one (hr : 0 < r) (u : ℝ) : V r u ≤ 1 := /-impl-/ by
  simpa [V_eq_one hr (le_max_right u (r/2))] using V_mono hr (le_max_left u (r/2))

-- begin internal

private lemma denom : 0 < 1 + χ 1 0 := add_pos_of_pos_of_nonneg zero_lt_one (χ_nonneg ..)

-- end internal

theorem T_le_one (hℓ : ℓ ∈ Set.Icc 0 1) (r u : ℝ) : T r ℓ u ≤ 1 := /-impl-/ by
  rw [T, div_le_one denom]
  linarith [χ_le r u, pow_le_one₀ (n := 30) hℓ.1 hℓ.2]

theorem T_pos (hℓ : 0 < ℓ) (r u : ℝ) : 0 < T r ℓ u := /-impl-/
  div_pos (add_pos_of_nonneg_of_pos (χ_nonneg ..) (by positivity)) denom
end

/-! ## Symbol estimates -/

/-- Sufficient asymptotic hypotheses on widths. -/
structure Reg (K : Scale) (r ℓ : ℋ ℝ) : Prop where
  pos : Ev (0 < ℓ ∧ ℓ ≤ r ∧ r ≤ 1)
  small : ¬ K.Lo 0 ℓ
  modt : K.Modt ℓ⁻¹

theorem reg {K : Scale} {s : ℋ Span} {R : ℋ ℝ} (h : GoodSpan K s R) :
    Reg K s.r s.ℓ := /-impl-/ by
  have pos := h.pos
  simp only [Ev.and_iff] at pos
  obtain ⟨hr, hB, hR0, hR, hℓ⟩ := pos
  constructor
  · rw [Ev.and_iff, Ev.and_iff]
    refine ⟨hℓ, ?_, ?_⟩ <;> dominance [h.sep1, h.sep2, h.sep3, h.sep4, h.r_small]
  · dominance [h.sep1, h.sep2, h.sep3, h.sep4, h.r_small]
  · exact h.ℓ_inv

variable {K : Scale} {r ℓ : ℋ ℝ}

-- begin internal

open Filter Gauge Set

private lemma drift_up {P : Gauge} {f : ℋ (ℝ → ℝ)} {s b u : ℋ ℝ}
    (g : ℋ (ℝ → ℝ))
    (hf : ∀ [Cur], ContDiff ℝ ∞ f) (hg : ∀ [Cur] x, HasDerivAt f (g x) x)
    (h : P.Sym ⊤ g u (fun _ => b) (s*b)) :
    P.Drift ⊤ f u (fun _ => b) s :=
  .of_pd_top (.of_ev (.all hf.contDiffAt)) fun
    | () => h.congr (.all (Eventually.of_forall fun x => (hg x).deriv))

-- end internal

theorem χ_sym (hr : Ev (0 < r)) (u : ℋ ℝ) :
    ordinary.Sym ⊤ (χ r) u (fun _ => r⁻¹) 1 := /-impl-/ by
  by_cases hu : Ev (|u / r| ≤ 1)
  · have hm : ordinary.Drift ⊤ (fun x => x / r) u (fun _ => r⁻¹) 1 :=
      drift_up (fun _ => 1 / r) (contDiff_id.div_const _)
        (fun x => (hasDerivAt_id' x).div_const _) (.const (by dominance))
    have hn : ordinary.Safe (Icc (-1:ℝ) 1) (u/r) := Safe.of_compact isCompact_Icc (by
      evt [hu]; exact abs_le.mp hu)
    exact hm.smooth (g := fun z => bump z / Real.sqrt mass)
      (fun _ _ => (bump_smooth.div_const _).contDiffAt) hn
  · replace hu := Ev.not_iff.mpr hu
    refine (Sym.const (show ordinary.Dom (0 : ℋ ℝ) 1 by dominance)).congr ?_
    evt [hu, hr]
    rw [not_le, abs_div, abs_of_pos hr, lt_div_iff₀ hr, one_mul] at hu
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hu)] with x hx
    exact χ_eq_zero hr ((half_le_self hr.le).trans (le_of_lt hx))

theorem W_sym (hr : Ev (0 < r)) (u : ℋ ℝ) :
    ordinary.Sym ⊤ (W r) u (fun _ => r⁻¹) r⁻¹ := /-impl-/ by
  unfold W; simp only [div_eq_mul_inv]
  exact (((χ_sym hr u).pow 2).mul (Sym.const Dom.refl)).mono (by dominance)

theorem V_sym (hr : Ev (0 < r)) (u : ℋ ℝ) :
    ordinary.Sym ⊤ (V r) u (fun _ => r⁻¹) 1 := /-impl-/ by
  refine (drift_up (W r) (V_smooth _) (V_deriv _) ((W_sym hr u).mono ?_)).sym (.of_le ?_)
  · dominance
  · evt [hr]
    simpa [abs_of_nonneg (V_nonneg hr u)] using V_le_one hr u

namespace Reg
variable (h : Reg K r ℓ)
include h

-- begin internal

private lemma rp : Ev (0 < r) := by
  evt [h.pos] with a; exact a.1.trans_le a.2.1

private lemma lp : Ev (0 < ℓ) := (Ev.and_iff.mp h.pos).1

omit h in
private lemma chi (r u : ℋ ℝ) : Ev (0 ≤ χ r u) := by evt []; exact χ_nonneg ..

-- Renew with the weight f(y) + floor. One of the half-lines at y is an inward cone.

private lemma one_side {f : ℋ (ℝ → ℝ)} (n : ℕ)
    (hd : ∀ y : ℋ ℝ, ordinary.Sym ⊤ f y (fun _ => r⁻¹) 1)
    (hn : Ev (∀ x, 0 ≤ f x))
    (hm : Ev (∀ x, (∀ y ≤ x, f y ≤ f x) ∨ (∀ y ≥ x, f y ≤ f x))) (u : ℋ ℝ) :
    K.g.Sym ⊤ f u (fun _ => r⁻¹) (f u + ℓ^n) := by
  have ha : Ev (0 ≤ ℓ^n) := h.lp.mono fun hl => pow_nonneg hl.le _
  have hv (y : ℋ ℝ) : Ev (0 ≤ f y) := by evt [hn]; exact hn _
  rw [show (fun [Cur] => f u + ℓ^n) = fun [Cur] => (f u + ℓ^n)*1 by simp]
  refine renew (S := univ) (wt := fun y => f y + ℓ^n) ?_ ?_ ?_ (mem_univ _)
  · intro ε _
    refine rich_cone (h.rp.mono fun h => mul_pos (inv_pos.mpr h)
      (Real.rpow_pos_of_pos K.pos _)) fun x _ => ?_
    obtain ⟨v, hv'⟩ := Ev.exists_iff.mp (show Ev (∃ v : ℝ, |v| = 1 ∧
        ∀ u, dist u v ≤ 1 → ∀ t : ℝ, 0 ≤ t → f (x+t*u) ≤ f x) from by
      evt [hm]
      simp only [Real.dist_eq, abs_le]
      rcases hm x with hl | hl
      · exact ⟨-1, by simp, fun u hu _ ht =>
          hl _ (add_le_of_nonpos_right
            (mul_nonpos_of_nonneg_of_nonpos ht (by linarith only [hu.2])))⟩
      · exact ⟨1, by simp, fun u hu _ ht =>
          hl _ (le_add_of_nonneg_right (mul_nonneg ht (by linarith only [hu.1])))⟩)
    obtain ⟨h1, hin⟩ := Ev.and_iff.mp hv'
    refine ⟨v, 1, by dominance only [h1], .all zero_lt_one, .refl,
      fun u hu t ht => ⟨mem_univ _, Dom.of_le ?_⟩⟩
    evt [ht, ha, hn, hu, hin]
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hn _) ha)]
    exact (add_le_add_left (hin _ hu _ ht.1) (ℓ^n)).trans (le_abs_self _)
  · obtain ⟨b, hb⟩ := h.modt
    exact ⟨b*n, fun y _ => (hd y).of_ordinary.mono (by dominance [h.lp, hv y])⟩
  · intro y _; dominance [hv y]

-- end internal

theorem χ_sym (u : ℋ ℝ) :
    K.g.Sym ⊤ (χ r) u (fun _ => r⁻¹) (T r ℓ u) := /-impl-/ by
  refine Sym.mono (h.one_side 30 (Shutter.χ_sym h.rp) ?_ ?_ u) ?_
  · evt []; exact χ_nonneg _
  · evt []
    intro x
    rcases le_total x 0 with hx | hx
    · left; intro y hy
      exact anti (by rwa [abs_of_nonpos hx, abs_of_nonpos (hy.trans hx), neg_le_neg_iff])
    · right; intro y hy
      exact anti (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hy)])
  · unfold T; dominance [denom]

theorem T_sym (u : ℋ ℝ) :
    K.g.Sym ⊤ (T r ℓ) u (fun _ => r⁻¹) (T r ℓ u) := /-impl-/ by
  have hc : K.g.Dom (ℓ^30) (T r ℓ u) := by unfold T; dominance [denom, chi r u]
  conv => arg 3; unfold T; simp only [div_eq_mul_inv]
  exact (((h.χ_sym u).add (.const hc)).mul (.const Dom.refl)).mono (by dominance [denom])

theorem W_sym (u : ℋ ℝ) :
    K.g.Sym ⊤ (W r) u (fun _ => r⁻¹) (T r ℓ u ^ 2 / r) := /-impl-/ by
  unfold W; simp only [div_eq_mul_inv]
  exact ((h.χ_sym u).pow 2).mul (.const Dom.refl)

/-- T²/r controlled by W+floor. -/
theorem T_W (u : ℋ ℝ) :
    K.g.Dom (T r ℓ u ^ 2 / r) (W r u + ℓ ^ 59) := /-impl-/ by
  unfold T W
  have hp := h.pos; simp only [Ev.and_iff] at hp
  obtain ⟨_, _, _⟩ := hp
  dominance [denom, h.rp]

/-- The growing shutter primitive already dominates squared taper (up to floor). -/
theorem T_V (u : ℋ ℝ) : K.g.Dom (T r ℓ u ^ 2) (V r u + ℓ ^ 60) := /-impl-/ by
  have hr := h.rp
  have hv : K.g.Sym ⊤ (V r) u (fun _ => r⁻¹) (V r u + ℓ^60) := by
    refine h.one_side 60 (V_sym hr) ?_ ?_ u
    · evt [hr]; exact V_nonneg hr
    · evt [hr]; intro x; left; exact fun y hy => V_mono hr hy
  have he [Cur] : pd () (V r) u = χ r u ^ 2 / r := (V_deriv ..).deriv
  have hw := hv.drift.p1 le_top ()
  simp only [he] at hw
  have hv0 : Ev (0 ≤ V r u) := by evt [hr]; exact V_nonneg hr _
  unfold T
  dominance [denom]

/-- Comparability through a power-small shift (in shutter units). -/
theorem T_near (u v : ℋ ℝ) (huv : ¬ K.Lo 0 ((v-u)/r)) :
    ordinary.Dom (T r ℓ u) (T r ℓ v) := /-impl-/ by
  have hl := h.lp
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp (show Ev (∃ x, Real.log (T r ℓ v) -
      Real.log (T r ℓ u) = (v-u) * (pd () (T r ℓ) x / T r ℓ x)) from by
    evt [hl]
    obtain ⟨x, _, e⟩ := domain_mvt
      (fun x _ => (((T_smooth r ℓ).differentiable (by simp) x).hasDerivAt.log
        (T_pos hl r x).ne').hasFDerivAt.hasFDerivWithinAt)
      convex_univ (mem_univ u) (mem_univ v)
    exact ⟨x, e⟩)
  have hs : Ev (|Real.log (T r ℓ v) - Real.log (T r ℓ u)| ≤ 1) := by
    dominance [(h.T_sym x).drift.p1 le_top (), h.rp]
  have e : Ev (|T r ℓ u| ≤ Real.exp 1 * T r ℓ v) := by
    evt [hl, hs]
    rw [abs_of_pos (T_pos hl ..), ← Real.log_le_log_iff (T_pos hl ..)
      (mul_pos (Real.exp_pos _) (T_pos hl ..)),
      Real.log_mul (Real.exp_pos _).ne' (T_pos hl ..).ne', Real.log_exp]
    linarith only [(abs_le.mp hs).1]
  dominance

theorem T_mag :
    Ev (∀ u, ℓ ^ 1000 ≤ T r ℓ u ∧ T r ℓ u ≤ 1) := /-impl-/ by
  refine Ev.forall_iff.mpr fun u => Ev.and_iff.mpr ⟨?_, ?_⟩
  · unfold T; dominance [h.lp, h.small, chi r u, denom]
  · evt [h.pos] with he; exact T_le_one ⟨he.1.le, he.2.1.trans he.2.2⟩ ..

theorem inv_sym (u : ℋ ℝ) :
    K.g.Sym ⊤ (fun x => (W r x + ℓ ^ (0.95:ℝ))⁻¹) u (fun _ => r⁻¹)
      (W r u + ℓ ^ (0.95:ℝ))⁻¹ := /-impl-/ by
  have hn : Ev (0 ≤ W r u) := by evt [h.rp] with hr; exact W_nonneg hr _
  refine Sym.inv (Sym.add ((h.W_sym u).mono ?_) (.const ?_)) ?_ ?_ <;>
    dominance [h.T_W u, h.small, h.lp]

end Reg

theorem taper_near {s : ℋ Span} {R : ℋ ℝ} (h : GoodSpan K s R) (u v : ℋ ℝ)
    (huv : Ev (|u - v| ≤ s.R0 ^ (-0.5 : ℝ))) :
    K.g.Dom (T s.r s.ℓ u) (T s.r s.ℓ v) := /-impl-/ by
  apply Dom.of_ordinary
  apply (reg h).T_near
  have eq : Ev (v-u = -(u-v)) := by evt []; ring
  have pos := h.pos
  simp only [Ev.and_iff] at pos
  obtain ⟨hr, hB, hR0, hR, hℓ⟩ := pos
  dominance [h.sep1, h.sep2, h.r_small]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Shutter
