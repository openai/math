module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green.Sigma
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
Square torus with Weierstrass coordinates. Green function duplication and bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green

open Function Filter Topology Asymptotics
open scoped ComplexConjugate Real
local notation "ii" => Complex.I

/-- Data of an analytic uniformization, isolated from its construction.
Reg marks the complement of the period lattice. -/
structure Torus where
  a : ℂ
  ne : a ≠ 0
  Reg : ℂ → Prop
  X : ℂ → ℂ
  Y : ℂ → ℂ
  reg_iff (u) : Reg u ↔ ¬ Tile a u
  periodic_X {p} : ¬ Reg p → Periodic X p
  periodic_Y {p} : ¬ Reg p → Periodic Y p
  deriv_X {u} : Reg u → HasDerivAt X (-2 * Y u) u
  deriv_Y {u} : Reg u → HasDerivAt Y (-(3 * X u^2 + 4)) u
  pole_X : Tendsto (fun u => u^2 * X u) (𝓝[≠] 0) (𝓝 1)
  pole_Y : Tendsto (fun u => u^3 * Y u) (𝓝[≠] 0) (𝓝 1)
  curve {u} : Reg u → Y u^2 = X u^3 + 4 * X u
  double {u} : Reg u → (Reg (2*u) ↔ Y u ≠ 0)
  double_X {u} : Reg u → Y u ≠ 0 →
    X (2*u) = (X u^2 - 4)^2 / (4 * Y u^2)

namespace Torus

variable (T : Torus) {u p : ℂ}

def lamp := light T.a

lemma periodic {A} {f : ℂ → A} (hp : Periodic f p) (z) :
    f (z-p) = f z := by simpa using (hp (z-p)).symm

lemma tile_of (hp : ¬ T.Reg p) : Tile T.a p := not_not.mp ((T.reg_iff p).not.mp hp)

lemma sigma_ne : sigma T.a u ≠ 0 ↔ T.Reg u := by rw [T.reg_iff, Ne, sigma_eq_zero T.ne]

lemma shade_ne' : shade T.a u ≠ 0 ↔ T.Reg u := shade_ne.trans T.sigma_ne

lemma not_reg_zero : ¬ T.Reg 0 := by rw [← T.sigma_ne, sigma_zero]; simp

lemma shade_period (hp : ¬ T.Reg p) : Periodic (shade T.a) p :=
  shade_periodic T.ne (T.tile_of hp)

lemma reg_of_double (h : T.Reg (2*u)) : T.Reg u := by
  contrapose h
  rw [← T.shade_ne', two_mul, T.shade_period h, T.shade_ne']
  exact h

lemma lamp_formula (h : T.Reg u) :
    T.lamp u = radius T.a u - Real.log ‖sigma T.a u‖ := by
  rw [lamp, light, shade, Real.log_mul (norm_ne_zero_iff.mpr (T.sigma_ne.mpr h))
    (Real.exp_ne_zero _), Real.log_exp]
  ring

lemma lamp_neg (z) : T.lamp (-z) = T.lamp z := by simp [lamp, light, shade_neg]

lemma periodic_lamp (hp : ¬ T.Reg p) : Periodic T.lamp p := by
  intro z
  unfold lamp light
  rw [T.shade_period hp]

lemma continuous_lamp (h : T.Reg u) : ContinuousAt T.lamp u :=
  ((continuous_shade _).continuousAt.log (T.shade_ne'.mpr h)).neg

lemma tendsto_lamp : Tendsto (fun u => T.lamp u + Real.log ‖u‖) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_light T.ne

lemma eventually_reg (h : T.Reg u) : ∀ᶠ z in 𝓝 u, T.Reg z := by
  simpa [T.shade_ne'] using
    (continuous_shade T.a).continuousAt.eventually_ne (T.shade_ne'.mpr h)

lemma punctured_sub (u : ℂ) : Tendsto (· - u) (𝓝[≠] u) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_sub_nhds_zero_iff.mpr nhdsWithin_le_nhds,
     by filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.mpr hz⟩

lemma punctured_double (u : ℂ) : Tendsto (2 * ·) (𝓝[≠] u) (𝓝[≠] (2*u)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz h
  exact hz (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h)

lemma punctured_reg (u) : ∀ᶠ z in 𝓝[≠] u, T.Reg z := by
  by_cases h : T.Reg u
  · exact (T.eventually_reg h).filter_mono nhdsWithin_le_nhds
  filter_upwards [(punctured_sub u).eventually ((tendsto_shade T.ne).eventually_ne one_ne_zero)]
    with z hne
  rw [periodic (T.shade_period h)] at hne
  exact T.shade_ne'.mp (div_ne_zero_iff.mp hne).1

private lemma punctured_liouville {f : ℂ → ℂ} {C : ℝ}
    (hb : ∀ z, ‖f z‖ ≤ C)
    (hd : ∀ u, ∀ᶠ z in 𝓝[≠] u, DifferentiableAt ℂ f z)
    (ht : Tendsto (fun z => ‖f z‖) (𝓝[≠] 0) (𝓝 1))
    (z : ℂ) (hz : ContinuousAt f z) : ‖f z‖ = 1 := by
  let g (u : ℂ) := limUnder (𝓝[≠] u) f
  have L (u) : Tendsto f (𝓝[≠] u) (𝓝 (g u)) := by
    apply Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under (hd u)
    refine ⟨C+C, ?_⟩
    change ∀ᶠ w in 𝓝[≠] u, ‖f w - f u‖ ≤ C+C
    exact Eventually.of_forall fun w => (norm_sub_le ..).trans (add_le_add (hb w) (hb u))
  have E (u) (hu : ContinuousAt f u) : g u = f u :=
    tendsto_nhds_unique (L u) (hu.mono_left nhdsWithin_le_nhds)
  have G (u) : g =ᶠ[𝓝[≠] u] f := (hd u).mono fun _ h => E _ h.continuousAt
  have D : Differentiable ℂ g := by
    intro u
    refine
      (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [hd u] with w hw
      apply hw.congr_of_eventuallyEq
      filter_upwards [eventually_nhdsWithin_iff.mp (G w)] with v hv
      by_cases he : v = w
      · subst v; exact E w hw.continuousAt
      exact hv he
    · have : ContinuousWithinAt g {u}ᶜ u := (L u).congr' (G u).symm
      simpa using this
  have B : Bornology.IsBounded (Set.range g) := by
    apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := C)).subset
    rintro _ ⟨u,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_tendsto ((L u).norm) (Eventually.of_forall hb)
  rw [← E z hz, D.apply_eq_apply_of_bounded B z 0]
  exact tendsto_nhds_unique ((L 0).norm) ht

private def ratio (z : ℂ) : ℂ :=
  sigma T.a z ^ 4 * (2 * T.Y z) / sigma T.a (2*z)

private lemma norm_ratio (z) :
    ‖T.ratio z‖ = shade T.a z ^ 4 * (2 * ‖T.Y z‖) / shade T.a (2*z) := by
  have hr : radius T.a (2*z) = 4 * radius T.a z := by
    simp [radius]
    ring
  rw [ratio, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, shade,
    shade, hr, neg_mul_eq_mul_neg]
  rw [show Real.exp (4 * -radius T.a z) = Real.exp (-radius T.a z)^4 by
    rw [← Real.exp_nat_mul]; norm_num]
  field_simp

private lemma ratio_period {u} (h : ¬ T.Reg u) :
    Periodic (fun z => ‖T.ratio z‖) u := by
  have h2 : ¬ T.Reg (2*u) := fun hu => h (T.reg_of_double hu)
  intro z
  dsimp only
  rw [norm_ratio, norm_ratio, T.periodic_Y h, T.shade_period h, mul_add, T.shade_period h2]

private lemma ratio_diff (h : T.Reg (2*u)) : DifferentiableAt ℂ T.ratio u :=
  (((diff_sigma _ u).pow 4).mul
    ((T.deriv_Y (T.reg_of_double h)).differentiableAt.const_mul _)).div
    ((diff_sigma _ _).comp u (differentiableAt_id.const_mul _)) (T.sigma_ne.mpr h)

private lemma sd (h : ¬ T.Reg (2*u)) :
    Tendsto (fun z => shade T.a (2*z) / ‖z-u‖) (𝓝[≠] u) (𝓝 2) := by
  have hs := ((tendsto_shade T.ne).comp
    ((punctured_sub (2*u)).comp (punctured_double u))).mul_const 2
  rw [one_mul] at hs
  refine hs.congr' (Eventually.of_forall fun z => ?_)
  simp only [comp_apply, periodic (T.shade_period h)]
  rw [← mul_sub, norm_mul, Complex.norm_ofNat]
  field_simp

private lemma ratio_one :
    Tendsto (fun z => ‖T.ratio z‖) (𝓝[≠] 0) (𝓝 1) := by
  have h := (((tendsto_shade T.ne).pow 4).mul
    (T.pole_Y.norm.const_mul 2)).div
    (T.sd (u := 0) (by simp [T.not_reg_zero])) (by norm_num)
  rw [norm_one, show (1:ℝ)^4 * (2*1) / 2 = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp only [Pi.div_apply]
  rw [norm_ratio, norm_mul, norm_pow, sub_zero]
  field_simp

private lemma ratio_norm_bound : ∃ C, ∀ z, ‖T.ratio z‖ ≤ C := by
  apply bounded_tile T.ne (fun u h => T.ratio_period (fun hu => T.reg_iff u |>.mp hu h))
  intro u
  by_cases h : T.Reg (2*u)
  · exact ((T.ratio_diff h).continuousAt.norm.mono_left nhdsWithin_le_nhds).isBoundedUnder_le
  by_cases hu : T.Reg u
  · have hy : T.Y u = 0 := not_ne_iff.mp ((T.double hu).not.mp h)
    have sh := ((continuous_shade T.a).continuousAt (x := u)).mono_left
      (nhdsWithin_le_nhds (s := {u}ᶜ))
    have hlim := ((sh.pow 4).mul ((T.deriv_Y hu).tendsto_slope.norm.const_mul 2)).div
      (T.sd h) (by norm_num)
    refine (hlim.congr' ?_).isBoundedUnder_le
    filter_upwards [self_mem_nhdsWithin] with z hz
    have : ‖z-u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
    simp only [Pi.div_apply]
    rw [norm_ratio, slope_def_field, hy, sub_zero, norm_div]
    field_simp
  · exact ((T.ratio_one.comp (punctured_sub u)).congr'
      (Eventually.of_forall fun z => periodic (T.ratio_period hu) z)).isBoundedUnder_le

/-- Green function duplication identity. -/
lemma lamp_double (h : T.Reg (2*u)) :
    T.lamp (2*u) = 4 * T.lamp u - Real.log (2 * ‖T.Y u‖) := by
  obtain ⟨C,hC⟩ := T.ratio_norm_bound
  have hd (x) : ∀ᶠ z in 𝓝[≠] x, DifferentiableAt ℂ T.ratio z := by
    filter_upwards [(punctured_double x).eventually (T.punctured_reg _)] with z hz
    exact T.ratio_diff hz
  have hf := punctured_liouville hC hd T.ratio_one _ (T.ratio_diff h).continuousAt
  rw [norm_ratio, div_eq_one_iff_eq (T.shade_ne'.mpr h)] at hf
  have hu := T.reg_of_double h
  unfold lamp light
  rw [← hf,
    Real.log_mul (pow_ne_zero _ (T.shade_ne'.mpr hu))
      (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr ((T.double hu).mp h))),
    Real.log_pow]
  push_cast
  ring

private def diff (u) := 2 * T.lamp u - Real.log (1 + ‖T.X u‖)

private lemma diff_zero :
    Tendsto T.diff (𝓝[≠] 0) (𝓝 0) := by
  have hz := (((tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0:ℂ)) (s := {0}ᶜ))).norm.pow 2).add
    T.pole_X.norm).log (by simp)
  simp only [id_eq, norm_zero, norm_one, zero_pow (by decide : 2 ≠ 0), zero_add,
    Real.log_one] at hz
  have h := (T.tendsto_lamp.const_mul 2).sub hz
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [diff]
  rw [norm_mul, norm_pow, ← mul_one_add,
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)) (by positivity), Real.log_pow]
  ring

lemma lamp_bound : ∃ C, ∀ u, |2 * T.lamp u - Real.log (1 + ‖T.X u‖)| ≤ C := by
  have hp {p} (hp : ¬ T.Reg p) : Periodic T.diff p := by
    intro z; rw [diff, diff, T.periodic_lamp hp, T.periodic_X hp]
  change ∃ C, ∀ u, |T.diff u| ≤ C
  apply bounded_tile T.ne
  · intro p h z
    exact congrArg abs (hp (fun hu => (T.reg_iff _).mp hu h) z)
  intro u
  by_cases hu : T.Reg u
  · have hc : ContinuousAt T.diff u :=
      (continuousAt_const.mul (T.continuous_lamp hu)).sub
        ((continuousAt_const.add (T.deriv_X hu).continuousAt.norm).log
          (by change 1 + ‖T.X u‖ ≠ 0; positivity))
    exact (hc.abs.mono_left nhdsWithin_le_nhds).isBoundedUnder_le
  · have h : Tendsto T.diff (𝓝[≠] u) (𝓝 0) :=
      (T.diff_zero.comp (punctured_sub u)).congr' (Eventually.of_forall (periodic (hp hu)))
    exact h.abs.isBoundedUnder_le

/-- Function putting double zeros in diagonal formula (we use its square). -/
def veil (u : ℂ) := T.Y u * (T.X u^2 - 4)

lemma veil_deriv (h : T.Reg u) :
    HasDerivAt T.veil
      (-(3 * T.X u^2 + 4) * (T.X u^2 - 4) + T.Y u * (2 * T.X u * (-2 * T.Y u))) u := by
  unfold veil
  simpa using! (T.deriv_Y h).mul (((T.deriv_X h).pow 2).sub_const 4)

lemma veil_analytic (h : T.Reg u) : AnalyticAt ℂ T.veil u :=
  DifferentiableOn.analyticAt (s := {z | T.Reg z})
    (fun _ hz => (T.veil_deriv hz).differentiableAt.differentiableWithinAt) (T.eventually_reg h)

lemma veil_simple (h : T.Reg u) (hy : T.veil u = 0) :
    deriv T.veil u ≠ 0 := by
  have := T.curve h
  rw [(T.veil_deriv h).deriv]
  unfold veil at hy
  grind

lemma periodic_veil (hp : ¬ T.Reg p) : Periodic T.veil p := by
  intro z
  unfold veil
  rw [T.periodic_Y hp, T.periodic_X hp]

lemma pole_veil : Tendsto (fun z => z^7 * T.veil z) (𝓝[≠] 0) (𝓝 1) := by
  have hz := tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0:ℂ)) (s := {0}ᶜ))
  have h := T.pole_Y.mul ((T.pole_X.pow 2).sub ((hz.pow 4).mul_const 4))
  norm_num at h
  exact h.congr fun z => by unfold veil; ring

end Torus
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green
