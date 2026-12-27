module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Chain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate.TateAnalytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Stabilizer
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Holomorphy of the Legendre coordinates

From the Tate analytic formulas. At ∞, xx → ∞, and
xx / yy is a holomorphic germ in q, leading term q.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.CAL.X

open Filter Modular.GF Ell UpperHalfPlane Function.Periodic
open scoped Topology

section hol

variable {z : ℂ} {f : ℂ → ℍ}


private lemma s_an (hf : AnalyticAt ℂ (fun w => (f w : ℂ)) z) :
    AnalyticAt ℂ (s ∘ f) z := by
  have aux {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z) (hne : cl (f z) (g z) ≠ 0) :
      AnalyticAt ℂ (fun w => x (f w) (g w)) z := by
    simpa [Function.comp_def] using
      (Tate.joint_x (cl_zero.not.mp hne)).comp
        (f := fun w => ((f w : ℂ), g w)) (hf.prod hg)
  have ao := aux (g := fun _ => O) analyticAt_const (half_O _).ne
  have an := aux (g := fun w => N (f w)) hf.div_const (half_N _).ne
  have ar := aux (g := fun w => R (f w)) hf.div_const
    (quarter_away _ (dbl_R _) (half_N _)).regular
  exact (((ar.sub an).div (ao.sub an) (den_ne _))).neg

private lemma t_an (hf : AnalyticAt ℂ (fun w => (f w : ℂ)) z) (j) :
    AnalyticAt ℂ (t j ∘ f) z :=
  have a i : AnalyticAt ℂ (s ∘ (rung i ∘ f)) z :=
    s_an (analyticAt_const.mul (analyticAt_const.mul hf))
  (a j |>.mul (analyticAt_const.add (a (j+1)))).div_const

public lemma xx_an (hf : AnalyticAt ℂ (fun w => (f w : ℂ)) z) :
    AnalyticAt ℂ (xx ∘ f) z :=
  analyticAt_const.div (t_an hf 1) (t_ne _ _)

public lemma yy_an (hf : AnalyticAt ℂ (fun w => (f w : ℂ)) z) :
    AnalyticAt ℂ (yy ∘ f) z :=
  analyticAt_const.div ((t_an hf 1).mul (t_an hf 0)) (mul_ne_zero (t_ne _ _) (t_ne _ _))

end hol

/-! ## The germ -/

open Tate

private def c (w : ℂ) := core (w^4)
private def ro (w : ℂ) := -c w (-1) + (-(w^4)) * c w (-(w^4))
private def rn (w : ℂ) := 2 * w * c w (w^2)
private def rr (w : ℂ) := c w w + w^2 * c w (w^3)
private def g (w : ℂ) := -(rr w - rn w) / (ro w - w * rn w)
private def seed (w : ℂ) := w * g w

private lemma c0 (a : ℂ) : c 0 a = 1/(1-a)^2 := by
  rw [c, zero_pow (by decide : 4 ≠ 0), core_step (by simp), zero_mul, add_zero]

private lemma ro0 : ro 0 = -(1/4) := by norm_num [ro,c0]
private lemma g0 : g 0 = 4 := by norm_num [g,ro0,rn,rr,c0]
private lemma seed0 : seed 0 = 0 := zero_mul _

private lemma c_an {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hn : f 0 ≠ 1) :
    AnalyticAt ℂ (fun w => c w (f w)) 0 := by
  refine (analytic_core ?_).comp (f := fun w => (w^4, f w))
    ((analyticAt_id.pow _).prod hf)
  norm_num [OK]
  rintro (_|_) <;> simp [hn]

private lemma g_an : AnalyticAt ℂ g 0 := by
  have i : AnalyticAt ℂ (fun w : ℂ => w) 0 := analyticAt_id
  have o : AnalyticAt ℂ ro 0 :=
    (c_an analyticAt_const (by norm_num)).neg.add
      ((i.pow 4).neg.mul (c_an (i.pow 4).neg (by simp)))
  have n : AnalyticAt ℂ rn 0 :=
    (analyticAt_const.mul i).mul (c_an (i.pow 2) (by simp))
  have r : AnalyticAt ℂ rr 0 :=
    (c_an i (by simp)).add ((i.pow 2).mul (c_an (i.pow 3) (by simp)))
  exact (r.sub n).neg.div (o.sub (i.mul n)) (by norm_num [ro0])

private lemma seed_an : AnalyticAt ℂ seed 0 := analyticAt_id.mul g_an

private lemma seed_deriv : HasDerivAt seed 4 0 := by
  simpa [g0] using! (hasDerivAt_id' (0:ℂ)).mul g_an.differentiableAt.hasDerivAt


private lemma seed_eq (τ : ℍ) : s τ = seed (v (R τ)) := by
  let w := v (R τ)
  have hw : w ≠ 0 := v_ne _
  have e4 : Tate.q τ = w^4 := by
    simp only [Tate.q, w, v, R, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have eo : x τ O = ro w + corr τ := by
    have : v O = -1 := by
      rw [v,rho,O, ← Complex.exp_pi_mul_I]
      congr 1; ring
    rw [x_formula (cl_zero.not.mp (half_O τ).ne), raw, v_neg, this, e4]
    simp [phi,tail,ro,c]
  have en : x τ (N τ) = w * rn w + corr τ := by
    have : v (N τ) = w^2 := by
      simp only [w,v,N,R,← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [x_formula (cl_zero.not.mp (half_N τ).ne), raw, v_neg, this, e4,
      show w^4 * (w^2)⁻¹ = w^2 by field_simp]
    simp only [phi,tail,rn,c]
    ring
  have er : x τ (R τ) = w * rr w + corr τ := by
    rw [x_formula (cl_zero.not.mp (quarter_away _ (dbl_R _) (half_N _)).regular),
      raw, v_neg, e4, show w^4 * w⁻¹ = w^3 by field_simp]
    simp only [phi,tail,rr,c]
    ring
  rw [s,u,diff,diff,eo,en,er,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,seed,g]
  ring

private lemma rung_seed (j : ℕ) (z : ℍ) :
    s (rung j z) = seed (qParam 1 z ^ (2^j)) := by
  rw [seed_eq, qParam, v, rho, R, rung_val, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

private def tip (w : ℂ) := seed w * (1 + seed (w^2)) / 4

private lemma tip_t (j : ℕ) (z : ℍ) :
    tip (qParam 1 z ^ (2^j)) = t j z / 2 := by
  rw [tip,t,rung_seed,rung_seed,pow_succ _ j,pow_mul]
  ring

private lemma tip0 : tip 0 = 0 := by rw [tip, seed0, zero_mul, zero_div]

private lemma tip_h : AnalyticAt ℂ (fun w => 1 + seed (w^2)) 0 := by
  refine analyticAt_const.add (AnalyticAt.comp (g := seed) (f := fun w => w^2) ?_ (analyticAt_id.pow _))
  simpa using seed_an

private lemma tip_an : AnalyticAt ℂ tip 0 := (seed_an.mul tip_h).div_const

private lemma tip_deriv : HasDerivAt tip 1 0 := by
  have h := (seed_deriv.mul tip_h.differentiableAt.hasDerivAt).div_const 4
  simpa [seed0] using! h

public lemma ratio_q :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ HasDerivAt f 1 0 ∧
      ∀ z, xx z / yy z = f (qParam 1 z) := by
  refine ⟨tip, tip_an, tip0, tip_deriv, fun z => ?_⟩
  have h : tip (qParam 1 z) = t 0 z / 2 := by simpa using tip_t 0 z
  rw [h,xx,yy]
  field_simp [t_ne]
  norm_num

public lemma inv_xx_lim : Tendsto (fun z => (xx z)⁻¹) atImInfty (𝓝 0) := by
  have h : Tendsto (fun z : ℍ => qParam 1 z ^ (2^1)) atImInfty (𝓝 0) := by
    simpa using (qParam_tendsto_atImInfty zero_lt_one).pow 2
  rw [← tip0]
  exact (tip_an.continuousAt.tendsto.comp h).congr fun z => by
    rw [Function.comp_apply,tip_t,xx,inv_div]

public lemma xx_not_zero (z) : xx z ≠ 0 := div_ne_zero (by norm_num) (t_ne _ _)

end BSD.P6.CAL.X

/-!
# Local branches and caps

Local orbit injectivity on ℍ for our Γ. Widths at γ∞.
Punctured q-disk parametrizes high orbits without multiplicity.

Basic analytic tools here too.
-/


namespace BSD.P6.CAL.X

open Filter Function.Periodic Lift UpperHalfPlane ModularGroup
open scoped Manifold MatrixGroups Topology

variable {γ : SL(2,ℤ)} {z w : ℍ}


public lemma local_lands (z : ℍ) :
    ∃ U ∈ 𝓝 z, ∀ a ∈ U, ∀ b ∈ U, Lands a b → a = b := by
  obtain ⟨U, hu, h⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self 𝒮ℒ z
  refine ⟨U, hu, ?_⟩
  rintro a ha b hb ⟨γ,hγ,rfl⟩
  have hg : γ.mapGL ℝ ∈ 𝒮ℒ := ⟨γ,rfl⟩
  rcases Lift.stabilizer hγ (h ⟨_,hg⟩ ⟨_, ⟨a, ha,rfl⟩,hb⟩) with e|e
  · rw [e,one_smul]
  · rw [e,SL_neg_smul,one_smul]

private lemma high_c (hz : 1 < z.im) (hw : 1 < (γ • z).im) : γ 1 0 = 0 := by
  rw [ModularGroup.im_smul_eq_div_normSq,
    one_lt_div (normSq_denom_pos _ z.im_ne_zero), ModularGroup.denom_apply] at hw
  by_contra ne
  have c : (1 : ℝ) ≤ (γ 1 0 : ℝ)^2 := by
    have h := sq_pos_of_ne_zero ne
    exact_mod_cast (show 1 ≤ (γ 1 0)^2 by omega)
  have ge : (z.im)^2 ≤ (γ 1 0 * z.im)^2 := by
    simp only [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) c
  simp [Complex.normSq_apply] at hw
  nlinarith


private lemma high_grp (hz : 1 < z.im) (hw : 1 < (γ • z).im) : γ ∈ grp :=
  gamma0_iff.mpr (by rw [high_c hz hw]; exact dvd_zero _)

public lemma other_lands (h : γ ∉ grp) (hz : 1 < z.im) (hw : 1 < w.im) :
    ¬ Lands (γ • z) w := by
  rintro ⟨δ, hd, e⟩
  rw [← mul_smul] at e
  rw [← e] at hw
  exact h ((grp.mul_mem_cancel_left hd).mp (high_grp hz hw))

public def capWidth (γ : SL(2,ℤ)) := MulAction.period ModularGroup.T ((γ⁻¹ : SL(2,ℤ)) : Slot)

private lemma capWidth_dvd (γ : SL(2,ℤ)) (n : ℤ) :
    (capWidth γ : ℤ) ∣ n ↔ γ * ModularGroup.T^n * γ⁻¹ ∈ grp := by
  rw [capWidth, ← MulAction.zpow_smul_eq_iff_period_dvd, eq_comm]
  exact QuotientGroup.eq.trans (by rw [inv_inv, mul_assoc]; rfl)

public lemma capWidth_pos (γ : SL(2,ℤ)) : 0 < (capWidth γ : ℝ) := by
  unfold capWidth
  rw [MulAction.period_eq_minimalPeriod]
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)

private lemma number (hz : 1 < z.im) (hw : 1 < w.im) (h : Lands (γ • z) (γ • w)) :
    ∃ n : ℤ, w = ModularGroup.T ^ n • z ∧ (capWidth γ : ℤ) ∣ n := by
  obtain ⟨δ,hδ,e⟩ := h
  let a := γ⁻¹ * δ * γ
  have ha : a • z = w := by rw [show a = _ from rfl, mul_smul,mul_smul,e,inv_smul_smul]
  rw [← ha] at hw
  obtain ⟨n,hn⟩ := exists_eq_T_zpow_of_c_eq_zero (high_c hz hw)
  refine ⟨n,ha.symm.trans (hn z), (capWidth_dvd γ n).mpr ?_⟩
  have ad : γ * a * γ⁻¹ ∈ grp := by rwa [show γ * a * γ⁻¹ = δ by unfold a; group]
  have ht : ModularGroup.T^n ∈ grp := grp.zpow_mem (gamma0_iff.mpr (dvd_zero _)) _
  rcases Lift.stabilizer (grp.mul_mem (grp.inv_mem ht) (high_grp hz hw)) (z := z)
      (by rw [mul_smul,hn,inv_smul_smul]) with he|he
  · rw [inv_mul_eq_one] at he
    rwa [he]
  · rw [inv_mul_eq_iff_eq_mul] at he
    rw [he, mul_neg, mul_one,mul_neg,neg_mul,gamma0_iff] at ad
    exact gamma0_iff.mpr (dvd_neg.mp ad)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

public lemma cap_step (γ : SL(2,ℤ)) :
    ∃ δ ∈ grp, ∀ z : ℍ, γ • ((capWidth γ : ℝ) +ᵥ z) = δ • (γ • z) := by
  refine ⟨_, (capWidth_dvd γ _).mp dvd_rfl, fun z => ?_⟩
  rw [mul_smul,inv_smul_smul,mul_smul,modular_T_zpow_smul]
  simp

public lemma q_eq (hz : 1 < z.im) (hw : 1 < w.im) (h : Lands (γ • z) (γ • w)) :
    qParam (capWidth γ) z = qParam (capWidth γ) w := by
  obtain ⟨n,rfl,d⟩ := number hz hw h
  obtain ⟨m,rfl⟩ := d
  have hp : Function.Periodic (qParam (capWidth γ)) ((capWidth γ : ℝ) : ℂ) :=
    fun v => by rw [qParam_add,qParam_width (capWidth_pos γ).ne',mul_one]
  rw [coe_T_zpow_smul_eq,mul_comm]
  simpa using (hp.int_mul m z).symm

public lemma high : ∀ᶠ z : ℍ in atImInfty, 1 < z.im :=
  tendsto_comap.eventually (eventually_gt_atTop _)

variable {a : ℝ}

public lemma q_fill (ha : 0 < a) {p : ℍ → Prop} (hp : ∀ᶠ z in atImInfty, p z) :
    ∀ᶠ q in 𝓝[≠] (0:ℂ), ∃ z : ℍ, p z ∧ qParam a z = q := by
  obtain ⟨s,hs,hp⟩ := hp
  have ht := tendsto_comap.comp (invQParam_tendsto ha)
  filter_upwards [ht.eventually (eventually_gt_atTop 0), ht hs, self_mem_nhdsWithin]
    with q h hq hn
  exact ⟨⟨_,h⟩, hp hq, qParam_right_inv ha.ne' hn⟩

public lemma fill_in (ha : 0 < a) {f : ℍ → ℂ} (hf : MDiff f)
    (hp : Period a f) (hb : IsBoundedAtImInfty f) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ ∀ z : ℍ, v (qParam a z) = f z :=
  ⟨_, analyticAt_cuspFunction_zero ha hp.periodic hf hb,
    fun z => UpperHalfPlane.eq_cuspFunction z ha.ne' hp.periodic⟩

/-! ## Punctured local injections -/

variable {z₀ : ℂ} {f : ℂ → ℂ} {d : ℂ}

public lemma punct_image (h : HasStrictDerivAt f d z₀) (hd : d ≠ 0)
    {P : ℂ → Prop} (hP : ∀ᶠ x in 𝓝[≠] z₀, P x) :
    ∀ᶠ y in 𝓝[≠] (f z₀), ∃ x, P x ∧ f x = y := by
  rw [eventually_nhdsWithin_iff, ← h.map_nhds_eq hd, eventually_map]
  rw [eventually_nhdsWithin_iff] at hP
  filter_upwards [hP] with x hx hfx
  exact ⟨x, hx (fun e => hfx (congrArg f e)), rfl⟩

private lemma injective_power {n : ℕ} (hn : n ≠ 0)
    {U} (hU : U ∈ 𝓝[≠] (0:ℂ)) (hi : Set.InjOn (fun x => x^n) U) : n = 1 := by
  let u := Complex.exp (2 * Real.pi * Complex.I / n)
  have hu : IsPrimitiveRoot u n := Complex.isPrimitiveRoot_exp n hn
  have ht : Tendsto (u * ·) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have h : Tendsto (u * ·) (𝓝 (0:ℂ)) (𝓝 0) := by simpa using (continuous_id'.tendsto (0:ℂ)).const_mul u
    refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using mul_ne_zero (hu.ne_zero hn) hx
  obtain ⟨x,hx,hxu,hux⟩ := nonempty_of_mem
    (inter_mem self_mem_nhdsWithin (inter_mem hU (ht hU)))
  have e : u * x = x := hi hux hxu (by simp only [mul_pow,hu.pow_eq_one,one_mul])
  by_contra hn'
  exact hu.ne_one (by omega) (mul_right_cancel₀ hx (by rw [e,one_mul]))

-- The local power argument of [deriv_ne_of_inj](../../Esis/Y/LeafScene.lean) also gives a
-- variant assuming only injectivity on a punctured neighborhood.
public lemma punct_deriv (hf : AnalyticAt ℂ f z₀)
    (hi : ∃ U ∈ 𝓝[≠] z₀, Set.InjOn f U) : deriv f z₀ ≠ 0 := by
  obtain ⟨U,hU,hi⟩ := hi
  have hc : ¬ (∀ᶠ x in 𝓝 z₀, f x - f z₀ = 0) := by
    intro h
    have he : ∀ᶠ x in 𝓝[≠] z₀, x ∈ U ∧ f x - f z₀ = 0 :=
      (eventually_mem_set.mpr hU).and (h.filter_mono nhdsWithin_le_nhds)
    obtain ⟨x,hx,hxu,hfx⟩ := (eventually_mem_set.mpr self_mem_nhdsWithin |>.and he).exists
    exact (he.and (eventually_ne_nhdsWithin (Ne.symm hx))).exists.elim
      fun y h => h.2 (hi h.1.1 hxu (sub_left_inj.mp (h.1.2.trans hfx.symm)))
  obtain ⟨n,g,a,ne,e⟩ :=
    (hf.fun_sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hc
  simp only [smul_eq_mul] at e
  have hn : n ≠ 0 := by
    intro h
    have := e.self_of_nhds
    simp [h,Ne.symm ne] at this
  let p (x : ℂ) := (g x / g z₀) ^ (n:ℂ)⁻¹
  let q (x : ℂ) := (x-z₀) * p x
  have ap : AnalyticAt ℂ p z₀ := a.div_const.cpow analyticAt_const (by simp [ne])
  have dz : HasStrictDerivAt q 1 z₀ := by
    have a' : AnalyticAt ℂ q z₀ := (analyticAt_id.sub analyticAt_const).mul ap
    have d : HasDerivAt q 1 z₀ := by
      simpa [p,ne] using! ((hasDerivAt_id' z₀).sub_const z₀).mul ap.differentiableAt.hasDerivAt
    rw [← d.deriv]
    exact a'.hasStrictDerivAt
  have e' : f =ᶠ[𝓝 z₀] fun x => q x ^ n * g z₀ + f z₀ := by
    filter_upwards [e] with x hx
    rw [← sub_eq_iff_eq_add,hx]
    unfold q p
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hn,mul_assoc,div_mul_cancel₀ _ ne]
  have hn1 : n = 1 := by
    have h := punct_image dz one_ne_zero
      ((eventually_mem_set.mpr hU).and (e'.filter_mono nhdsWithin_le_nhds))
    rw [show q z₀ = 0 by simp [q]] at h
    apply injective_power hn (show {y | _} ∈ _ from h)
    rintro _ ⟨x,⟨hx,ex⟩,rfl⟩ _ ⟨y,⟨hy,ey⟩,rfl⟩ hxy
    dsimp only at ex ey hxy
    exact congrArg q (hi hx hy (by rw [ex,ey,hxy]))
  simp only [hn1,pow_one] at e'
  rw [(((dz.hasDerivAt.mul_const (g z₀)).add_const _).congr_of_eventuallyEq e').deriv, one_mul]
  exact ne

end BSD.P6.CAL.X

end OAI.NumberTheory.BirchSwinnertonDyer
