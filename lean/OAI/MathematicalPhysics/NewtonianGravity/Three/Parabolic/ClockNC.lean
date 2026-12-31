module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Clock
import OAI.MathematicalPhysics.NewtonianGravity.VF.Flow
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial clock regularity and prediction

NC of the radial coordinates (clock via integration, velocity via the
implicit function theorem). This also gives analyticity, useful in
verifying the asymptotic model and choosing dyadic anchors.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

open Set Filter
open scoped Topology
open OAI.MathematicalPhysics.NewtonianGravity.NC

variable {κ v c t e : ℝ}

/-! ## Clock and local inverse -/

/-- Integrate NC analytic germs as a time-one flow. -/
private lemma ncAt_integral {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F] [CompleteSpace F]
    {x : E} (f : E × ℝ → F)
    (hf : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, NCAt f (y, t)) :
    NCAt (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x := by
  let vec (p : (E × ℝ) × F) := (((0 : E), (1 : ℝ)), f p.1)
  let X : VF ((E × ℝ) × F) :=
    { dom := {p | NCAt vec p}
      vec := vec
      isOpen := isOpen_iff_mem_nhds.mpr fun _ h => NCAt.eventually h
      contDiff := fun _ h => (NCAt.analyticAt h).contDiffAt.contDiffWithinAt }
  have step : ∀ᶠ y in 𝓝 x, 1 ∈ X.times ((y, 0), 0) ∧
      (X.flow 1 ((y, 0), 0)).2 = ∫ t in (0 : ℝ)..1, f (y, t) := by
    filter_upwards [hf] with y hy
    let g (t : ℝ) := f (y, projIcc _ _ zero_le_one t)
    have hv : Continuous g := continuous_iff_continuousAt.mpr fun t =>
      (hy _ (projIcc _ _ zero_le_one t).property).continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds continuous_projIcc.subtype_val.continuousAt)
    have hg (t) (ht : t ∈ uIcc (0 : ℝ) 1) : g t = f (y, t) := by
      rw [uIcc_of_le zero_le_one] at ht
      unfold g; rw [projIcc_of_mem _ ht]
    have sol : X.SolvesOn (fun t => ((y, t), ∫ s in 0..t, g s)) (uIcc 0 1) := by
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · rw [uIcc_of_le zero_le_one] at ht
        exact NCAt.pair (by nc) ((hy t ht).fun_comp (f := Prod.fst) NCAt.id.fst)
      · have hd := (hv.integral_hasStrictDerivAt 0 t).hasDerivAt
        rw [hg t ht] at hd
        exact (((hasDerivAt_const t y).prodMk (hasDerivAt_id' t)).prodMk hd).hasDerivWithinAt
    have hend := sol.flow_end (x := ((y, 0), 0)) (by rw [intervalIntegral.integral_same])
    exact ⟨hend.1, (congrArg Prod.snd hend.2).trans (intervalIntegral.integral_congr hg)⟩
  have inp : NCAt (fun y : E => ((1 : ℝ), (y, (0 : ℝ)), (0 : F))) x := by nc
  exact ((X.ncAt_flow (fun _ h => h) step.self_of_nhds.1).fun_comp (x := x) inp).snd.congr
    (step.mono fun _ h => h.2)

theorem Forward.ncAt_clock (h : Forward v e) (c : ℝ) :
    NCAt (fun x : ℝ × ℝ × ℝ => clock x.1 x.2.1 x.2.2) (c, v, e) := by
  unfold clock
  refine NCAt.id.fst.mul (ncAt_integral (fun p : (ℝ × ℝ × ℝ) × ℝ =>
    p.2 ^ 2 / (((p.1.2.1 - 1) * p.2 + 1) ^ 2 / 2 - p.1.2.2 * p.2 ^ 2) ^ 2) ?_)
  filter_upwards [continuous_snd.continuousAt.eventually h.eventually] with y hy t ht
  nc
  exact pow_ne_zero _ (clock_denom_pos hy ht).ne'

namespace Regular

private lemma nonzero (h : Regular c t e) :
    -c / denom (velocity c t e) e ^ 2 ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr h.pos.ne') (pow_ne_zero _ h.forward.pos.ne')

private lemma inverse (h : Regular c t e) :
    (∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (c, t, e), Regular x.1 x.2.1 x.2.2) ∧
    NCAt (fun x : ℝ × ℝ × ℝ => velocity x.1 x.2.1 x.2.2) (c, t, e) := by
  have eqn : NCAt (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      clock p.1.1 p.2 p.1.2.2 - p.1.2.1) ((c, t, e), velocity c t e) :=
    ((h.forward.ncAt_clock c).fun_comp (x := ((c, t, e), velocity c t e))
      (f := fun p => (p.1.1, p.2, p.1.2.2)) (by nc)).sub
      NCAt.id.fst.snd.fst
  have hd := ((h.forward.hasDerivAt_clock c).sub_const t).deriv
  obtain ⟨g, he, hg, hs, -⟩ := eqn.exists_implicit (sub_eq_zero.mpr h.clock_velocity)
    (fderiv_isInvertible_real (hd.symm ▸ h.nonzero))
  have tend := hg.continuousAt.prodMk_nhds continuous_snd.snd.continuousAt
  rw [he] at tend
  have sol : ∀ᶠ p in 𝓝 (c, t, e),
      Regular p.1 p.2.1 p.2.2 ∧ g p = velocity p.1 p.2.1 p.2.2 := by
    filter_upwards [hs, tend.eventually h.forward.eventually,
      continuous_fst.continuousAt.eventually (lt_mem_nhds h.pos)] with p hp hf hc
    rw [← sub_eq_zero.mp hp]
    exact ⟨hf.regular hc, (hf.velocity_clock hc).symm⟩
  exact ⟨sol.mono fun _ => And.left, hg.congr (sol.mono fun _ => And.right)⟩

theorem eventually (h : Regular c t e) :
    ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (c, t, e), Regular x.1 x.2.1 x.2.2 :=
  h.inverse.1

theorem ncAt_velocity (h : Regular c t e) :
    NCAt (fun x : ℝ × ℝ × ℝ => velocity x.1 x.2.1 x.2.2) (c, t, e) :=
  h.inverse.2

theorem ncAt_radius (h : Regular c t e) (κ : ℝ) :
    NCAt (fun x : ℝ × ℝ × ℝ × ℝ => radius x.1 x.2.1 x.2.2.1 x.2.2.2) (κ, c, t, e) := by
  have vel := h.ncAt_velocity.fun_comp (x := (κ, c, t, e)) NCAt.id.snd
  unfold radius denom
  nc
  exact h.forward.pos.ne'

theorem hasDerivAt_velocity (h : Regular c t e) :
    HasDerivAt (fun t => velocity c t e) (-(denom (velocity c t e) e) ^ 2 / c) t := by
  have tend : Tendsto (fun t => (c, t, e)) (𝓝 t) (𝓝 (c, t, e)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have cont : ContinuousAt (fun t => velocity c t e) t :=
    h.ncAt_velocity.continuousAt.tendsto.comp tend
  have hd := HasDerivAt.of_local_left_inverse cont (h.forward.hasDerivAt_clock c) h.nonzero
    ((tend.eventually h.eventually).mono fun _ h => h.clock_velocity)
  rwa [inv_div, div_neg, ← neg_div] at hd

theorem hasDerivAt_radius (h : Regular c t e) (κ : ℝ) :
    HasDerivAt (fun t => radius κ c t e) (κ / c * velocity c t e) t := by
  have d := ((h.hasDerivAt_velocity.pow 2).div_const 2).sub_const e
  have hd := (hasDerivAt_const t κ).div d h.forward.pos.ne'
  refine hd.congr_deriv ?_
  change (0 * denom (velocity c t e) e - κ * _) / denom (velocity c t e) e ^ 2 = _
  field_simp [h.pos.ne', h.forward.pos.ne']
  norm_num

end Regular

variable {Z : Type}

/-! ## Choosing a level for an asymptotic radial state -/

private lemma choose_level {m : ℕ} {ε : ℝ} (hε : 0 < ε) (ht : 8 ^ m * ε ^ 3 < t) :
    ∃ J ≥ m, ∃ s > (0 : ℝ), dy J = ε / s ∧ t / s ^ 3 ∈ Icc (1 / 8) 1 ∧ s ^ 2 ≤ 1 + 8 * t := by
  have he := pow_pos hε 3
  have ht' := (lt_div_iff₀ he).mpr ht
  have hb : 1 < (8 : ℝ) := by norm_num
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_pow₀ hb.le).trans ht'.le) hb
  let s := 2 ^ (n + 1) * ε
  have hs : 0 < s := by unfold s; positivity
  have eqn : s ^ 3 = 8 ^ (n + 1) * ε ^ 3 := by rw [mul_pow, pow_right_comm]; norm_num
  have le₁ : t ≤ s ^ 3 := eqn.symm ▸ (div_le_iff₀ he).mp hn'.le
  have le₂ : s ^ 3 ≤ 8 * t := by
    rw [eqn, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ he).mp hn) (by norm_num)
  refine ⟨n + 1, (pow_le_pow_iff_right₀ hb).mp (ht'.trans hn').le, s, hs,
    ?_, ⟨?_, (div_le_one (pow_pos hs 3)).mpr le₁⟩, ?_⟩
  · rw [dy, one_div, inv_pow]; unfold s; field_simp
  · rwa [div_le_div_iff₀ (by norm_num) (pow_pos hs _), one_mul, mul_comm]
  · rcases le_total 1 s with h | h
    · exact ((pow_le_pow_right₀ h (by decide : 2 ≤ 3)).trans le₂).trans
        (le_add_of_nonneg_left zero_le_one)
    · exact (pow_le_one₀ hs.le h).trans
        (le_add_of_nonneg_right ((pow_nonneg hs.le 3).trans le₂))

/-- Far along an asymptotically parabolic tail we can assign each knot a
dyadic level so its scaled data are in the desired time window, with small
energy. First normalize to unit radius; these radial data converge. Then use
the geometric scaling of the clock with level. -/
theorem eventually_exists_level {δ : ℝ} (hk : 0 < κ) (hc : 0 < c) (hd : 0 < δ) (Jmin : ℕ)
    {α : Type*} {F : Filter α} {x : α → Reduced Z} {b : Bool}
    (hr : Tendsto (fun a => (x a).2.1) F atTop)
    (hv : Tendsto (fun a => orient b (x a).2.2 * √((x a).2.1)) F (𝓝 √(2 * κ))) :
    ∀ᶠ a in F, ∃ J ≥ Jmin, ∃ y : Knot Z, Regular c y.1 y.2.2 ∧ y.1 ∈ Icc (1 / 8) 1 ∧
      |y.2.2| < δ ∧ toReduced κ c b (dy J) y = x a := by
  let ε a := (√((x a).2.1))⁻¹
  let w a := orient b (x a).2.2 * √((x a).2.1)
  let e a := w a ^ 2 / 2 - κ
  let t a := clock c (w a) (e a)
  have he : Tendsto e F (𝓝 0) := by
    have h := ((hv.pow 2).div_const 2).sub_const κ
    rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ (by norm_num), sub_self] at h
    exact h
  have hf : Forward √(2 * κ) 0 := .zero (by positivity)
  have ht : Tendsto t F (𝓝 (clock c √(2 * κ) 0)) :=
    (hf.ncAt_clock c).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (hv.prodMk_nhds he))
  have early : ∀ᶠ a in F, 8 ^ Jmin * ε a ^ 3 < t a := by
    have heps : Tendsto ε F (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hr)
    exact ((heps.pow 3).const_mul _).eventually_lt ht (by
      rw [zero_pow (by decide), mul_zero]; exact hf.clock_pos hc)
  have small : ∀ᶠ a in F, (1 + 8 * t a) * |e a| < δ :=
    (((ht.const_mul 8).const_add 1).mul he.abs).eventually
      (gt_mem_nhds (by rwa [abs_zero, mul_zero]))
  filter_upwards [hr.eventually (eventually_gt_atTop 0),
    (hv.prodMk_nhds he).eventually hf.eventually, early, small] with a hr' hw he' hd'
  change Forward (w a) (e a) at hw
  have hsq := Real.sqrt_pos.mpr hr'
  obtain ⟨J, hJ, s, hs, eqn, time, bound⟩ := choose_level (inv_pos.mpr hsq) he'
  let y : Knot Z := (t a, (x a).1, e a)
  have hy : Regular c y.1 y.2.2 := hw.regular hc
  refine ⟨J, hJ, scale s y, hy.scale hs, time, ?_, ?_⟩
  · change |s ^ 2 * e a| < δ
    rw [abs_mul, abs_pow, abs_of_pos hs]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound (abs_nonneg _)) hd'
  · rw [eqn, toReduced_scale hy hs]
    dsimp only [toReduced, radius, y, t]
    rw [hw.velocity_clock hc, denom]
    unfold e
    rw [sub_sub_cancel, div_self hk.ne', inv_pow,
      Real.sq_sqrt hr'.le, one_div, inv_inv]
    unfold w
    rw [mul_inv_cancel_right₀ hsq.ne', orient_orient]

/-! ## Changing chart -/

private lemma nc_orient (b : Bool) (x : ℝ) : NCAt (orient b) x := by
  cases b
  exact NCAt.id.neg
  exact NCAt.id

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z] {ε : ℝ}

theorem Regular.ncAt_toReduced {y : Knot Z} (h : Regular c y.1 y.2.2) (κ : ℝ) (b : Bool)
    (hε : 0 < ε) :
    NCAt (fun x : ℝ × ℝ × ℝ × Knot Z => toReduced x.1 x.2.1 b x.2.2.1 x.2.2.2)
      (κ, c, ε, y) := by
  have d := NCAt.id (x := (κ, c, ε, y))
  have cte := d.snd.fst.pair (d.snd.snd.snd.fst.pair d.snd.snd.snd.snd.snd)
  have rad := (h.ncAt_radius κ).fun_comp (x := (κ, c, ε, y)) (d.fst.pair cte)
  have vel := h.ncAt_velocity.fun_comp (x := (κ, c, ε, y)) cte
  exact d.snd.snd.snd.snd.fst.pair
    ((rad.div (d.snd.snd.fst.pow _) (pow_ne_zero _ hε.ne')).pair
      ((nc_orient b _).fun_comp (vel.mul d.snd.snd.fst)))

private lemma Out.coords {x : Reduced Z} {b : Bool} (h : Out κ b ε x)
    (hκ : 0 < κ) (hε : 0 < ε) :
    NCAt (fun y : ℝ × ℝ × Reduced Z =>
      let v := orient b y.2.2.2.2 / y.2.1
      (v, v ^ 2 / 2 - y.1 / (y.2.1 ^ 2 * y.2.2.2.1))) (κ, ε, x) := by
  have d := NCAt.id (x := (κ, ε, x))
  have vel := ((nc_orient b _).fun_comp d.snd.snd.snd.snd).div d.snd.fst hε.ne'
  dsimp only
  nc
  exact mul_ne_zero (pow_ne_zero _ hε.ne') (h.radial_pos hκ).ne'

theorem Out.ncAt_toKnot {x : Reduced Z} {b : Bool} (h : Out κ b ε x) (hκ : 0 < κ) (c : ℝ)
    (hε : 0 < ε) :
    NCAt (fun x : ℝ × ℝ × ℝ × Reduced Z => toKnot x.1 x.2.1 b x.2.2.1 x.2.2.2)
      (κ, c, ε, x) := by
  have d := NCAt.id (x := (κ, c, ε, x))
  have ve := (h.coords hκ hε).fun_comp (x := (κ, c, ε, x)) (d.fst.pair d.snd.snd)
  have cl := (h.forward.ncAt_clock c).fun_comp (x := (κ, c, ε, x)) (d.snd.fst.pair ve)
  exact cl.pair (d.snd.snd.snd.fst.pair ve.snd)

theorem Out.eventually {x : Reduced Z} {b : Bool} (h : Out κ b ε x) (hκ : 0 < κ)
    (hε : 0 < ε) :
    ∀ᶠ y : ℝ × ℝ × Reduced Z in 𝓝 (κ, ε, x), Out y.1 b y.2.1 y.2.2 :=
  (h.coords hκ hε).continuousAt.eventually h.forward.eventually

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
