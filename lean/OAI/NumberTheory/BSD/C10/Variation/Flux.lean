module

public import OAI.NumberTheory.BSD.C10.Variation.Dini
public import OAI.NumberTheory.BSD.C10.Variation.Hessian
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10.Var

open QHerm SmoothCov

abbrev Probe (ι : Type) := QCol ι × ℝ
abbrev Point (ι : Type) := QHerm ι × Probe ι

variable {ι : Type} [Fintype ι]

local notation "ζ" => Sampler.dilate (base ι)

/-- Iterated limit: smoothing scale `t`, secant size `h`.
`h` tends to zero first. -/
def limTH : Filter (ℝ × ℝ) := limit.curry (𝓝[>] 0)

instance : NeBot limTH := curry_neBot _ _

theorem tendsto_fst_TH : Tendsto Prod.fst limTH limit :=
  tendsto_fst.mono_left curry_le_prod

theorem tendsto_snd_TH : Tendsto Prod.snd limTH (𝓝[>] 0) :=
  tendsto_snd.mono_left curry_le_prod

def pdCone : Set (QHerm ι) := {Z | Z.PD}

theorem pd_nhds_le : 𝓝[pdCone] (0 : QHerm ι) ≤ 𝓝[≥] 0 :=
  nhdsWithin_mono _ (fun _ h => PD.nonneg h)

theorem tendsto_mean_pd {f : QHerm ι → ℝ} {c : ℝ}
    (h : Tendsto f (𝓝[pdCone] 0) (𝓝 c)) :
    Tendsto (fun t => (ζ t).mean f) limit (𝓝 c) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r,hr,hr'⟩ := exists_between hε
  filter_upwards [eventually_near_pd (Metric.tendsto_nhds.1 h r hr)] with t ht
  have := (ζ t).abs_mean_le (f := fun Z => f Z - c)
    (fun Z hZ => (show dist (f Z) c < r from ht.self_of_nhdsSet Z hZ).le)
  rw [SFunc.sub, Sampler.mean_const] at this
  exact this.trans_lt hr'

theorem tendsto_bsec (Y : QHerm ι) {f : QHerm ι → ℝ} {d : ℝ}
    (hc : ∀ᶠ Z in 𝓝[pdCone] 0, ContinuousAt f Z)
    (hd : Tendsto (fun t => (ζ t).D Y f) limit (𝓝 d)) :
    Tendsto (fun j => (ζ j.1).mean fun Z =>
      (f Z - f (Z - j.2 • Y)) / j.2) limTH (𝓝 d) := by
  apply tendsto_curry hd
  filter_upwards [pos, eventually_near_pd hc] with t ht hc'
  have h := ((((der Y).dilate ht.ne').hasD.smul (-1)).tendsto_near hc').neg
  simpa only [neg_one_smul, LinearMap.smul_apply, LinearMap.neg_apply, smul_neg,
    SFunc.div_const, SFunc.sub, neg_div', neg_sub, neg_neg, ← sub_eq_add_neg] using h

private theorem tendsto_shift (Y : QHerm ι) {f : QHerm ι → ℝ} {d : ℝ}
    (hc : ∀ᶠ Z in 𝓝 0, ContinuousAt f Z)
    (hd : Tendsto (fun t => (ζ t).D Y f) limit (𝓝 d)) :
    Tendsto (fun j => (ζ j.1).mean fun Z => f (Z - j.2 • Y)) limTH (𝓝 (f 0)) := by
  have h := ((tendsto_mean_pd hc.self_of_nhds.continuousWithinAt).comp tendsto_fst_TH).sub
    ((tendsto_bsec Y (hc.filter_mono nhdsWithin_le_nhds) hd).mul
      (tendsto_snd_TH.mono_right nhdsWithin_le_nhds))
  rw [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [tendsto_snd_TH.eventually (eventually_mem_nhdsWithin)] with j hj
  rw [Function.comp_apply, SFunc.div_const, div_mul_cancel₀ _ (ne_of_gt hj), SFunc.sub,
    sub_sub_cancel]

theorem tendsto_cov_deriv {m : QHerm ι → ℝ} (h : GoodRank m) (Y : QHerm ι) :
    Tendsto (fun t => (ζ t).D Y m) limit (𝓝 (fderiv ℝ m 0 Y)) := by
  refine (tendsto_mean_pd (h.eventually_cont_apply Y).self_of_nhds.continuousWithinAt).congr' ?_
  filter_upwards [pos, eventually_near h.eventually_diff,
    eventually_near (h.eventually_cont_apply Y)] with t ht hd hc
  exact (((der Y).dilate ht.ne').D_eq_mean (hd.mono fun _ hz => hz.continuousAt)
    hc.self_of_nhdsSet (hd.mono fun _ hz => hz.hasFDerivAt.hasLineDerivAt Y)).symm

variable (a : ℝ) (G Y : QHerm ι) (b : ℝ) (μ : Sampler (Probe ι))

def raw (w : Probe ι) : Probe ι :=
  (w.1, b + w.2 - G.eval w.1)

def tilt (x : QCol ι) : QCol ι :=
  a⁻¹ • (Y.m * (G.m * x))

def sigma (x : QCol ι) : ℝ :=
  a⁻¹ * Y.eval (G.m * x)

def origin (p : Point ι) : Point ι :=
  (p.1, raw G b p.2)

def behind (h : ℝ) (w : Probe ι) : Probe ι :=
  (w.1 - h • tilt a G Y w.1, (raw G b w).2 + h * sigma a G Y w.1)

def back (h : ℝ) (p : Point ι) : Point ι :=
  (p.1 - h • Y, behind a G Y b h p.2)

@[simp]
theorem behind_zero (w : Probe ι) : behind a G Y b 0 w = raw G b w := by
  simp [behind, raw]

@[simp]
theorem back_zero (p : Point ι) : back a G Y b 0 p = origin G b p := by
  simp [back, origin]

theorem continuous_tilt : Continuous (tilt a G Y) := by
  unfold tilt; fun_prop

theorem continuous_sigma : Continuous (sigma a G Y) := by
  unfold sigma; fun_prop

theorem continuous_raw : Continuous (raw G b) := by
  unfold raw; fun_prop

theorem continuous_origin : Continuous (origin G b) := by
  unfold origin raw; fun_prop

theorem continuous_behind : Continuous (fun p : ℝ × Probe ι => behind a G Y b p.1 p.2) := by
  unfold behind raw tilt sigma; fun_prop

theorem continuous_back : Continuous (fun p : ℝ × Point ι => back a G Y b p.1 p.2) :=
  (by fun_prop : Continuous (fun p : ℝ × Point ι => p.2.1 - p.1 • Y)).prodMk
    ((continuous_behind a G Y b).comp (continuous_fst.prodMk (continuous_snd.snd)))

def flux (Δ : Point ι → ℝ) (j : ℝ × ℝ) : ℝ :=
  ((ζ j.1).prod μ).mean fun p =>
    (Δ (origin G b p) - Δ (back a G Y b j.2 p)) / j.2 - ⟪G,Y⟫ * Δ (origin G b p)

theorem flux_sub (Δ₁ Δ₂ : Point ι → ℝ) (j : ℝ × ℝ) :
    flux a G Y b μ (fun p => Δ₁ p - Δ₂ p) j =
      flux a G Y b μ Δ₁ j - flux a G Y b μ Δ₂ j := by
  unfold flux
  rw [← SFunc.sub]
  apply SFunc.congr
  intro p
  ring

theorem flux_congr {U : Set (Probe ι)} (hU : IsOpen U)
    (hu : MapsTo (raw G b) μ.supp U)
    {Δ₁ Δ₂ : Point ι → ℝ}
    (he : ∀ᶠ Z in 𝓝[pdCone] 0, ∀ w ∈ U, Δ₁ (Z,w) = Δ₂ (Z,w)) :
    flux a G Y b μ Δ₁ =ᶠ[limTH] flux a G Y b μ Δ₂ := by
  have hub : ∀ᶠ h in 𝓝 0, MapsTo (behind a G Y b h) μ.supp U := by
    apply μ.compact.eventually_forall_of_forall_eventually
    exact fun w hw => (continuous_behind a G Y b).tendsto (0,w)
      (hU.mem_nhds (by simpa using hu hw))
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_near_pd he] with t ht
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hub, Sampler.shift_mem (-Y) (ζ t).compact ht] with h hu' he'
  simp only [smul_neg, ← sub_eq_add_neg] at he'
  unfold flux
  apply Sampler.congr
  intro p hp
  unfold origin back
  rw [ht.self_of_nhdsSet _ hp.1 _ (hu hp.2), he' _ hp.1 _ (hu' hp.2)]

/-! ## Limit on the terminal function -/

def terminal (m : QHerm ι → ℝ) (p : Point ι) : ℝ :=
  p.2.2 * m p.1 + fderiv ℝ m p.1 (rankOne p.2.1)

theorem inner_mul (G : QHerm ι) (x y : QCol ι) :
    ⟪x, G.m * y⟫ = ⟪G.m * x, y⟫ := by
  rw [Matrix.qInner_mul_left, G.herm]

private def cross (x y : QCol ι) : QHerm ι :=
  rankOne (x+y) - rankOne x - rankOne y

private theorem inner_cross (x y : QCol ι) :
    ⟪G,cross x y⟫ = 2 * ⟪x,G.m * y⟫ := by
  simp only [cross, inner_sub_right, inner_rankOne, eval_add_vec]
  ring

private theorem rankOne_sub (x y : QCol ι) (h : ℝ) :
    rankOne (x - h • y) = rankOne x - h • cross x y + h^2 • rankOne y := by
  refine ext_inner_left ℝ fun A => ?_
  rw [inner_rankOne, inner_add_right, inner_sub_right, inner_rankOne,
    real_inner_smul_right, real_inner_smul_right, inner_cross, inner_rankOne,
    sub_eq_add_neg, ← neg_smul, eval_add_vec, eval_smul_vec, Matrix.mul_smul,
    real_inner_smul_right]
  ring

private theorem inner_cross_tilt (x : QCol ι) :
    ⟪G,cross x (tilt a G Y x)⟫ = 2 * sigma a G Y x := by
  rw [inner_cross, inner_mul, tilt, real_inner_smul_right, sigma, eval_eq_inner]

/-! `terminal` is linear in (raw width, rank-one matrix), a finite-dimensional
input. Pass through the average in sampler coordinates algebraically. -/

omit [Fintype ι] in
private theorem exists_bary {W : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (T : SFunc W) (x : W → E) :
    ∃ c, ∀ L : E →ₗ[ℝ] ℝ, T (fun w => L (x w)) = L c := by
  let e := Module.finBasis ℝ E
  refine ⟨∑ i, T (fun w => e.repr (x w) i) • e i, fun L => ?_⟩
  calc
    _ = T (fun w => L (∑ i, e.repr (x w) i • e i)) := by simp only [e.sum_repr]
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, SFunc.sum, SFunc.mul_const]

private theorem linear_limit {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : QHerm ι → E →ₗ[ℝ] ℝ) (d : E →ₗ[ℝ] ℝ)
    (hc : ∀ X, ∀ᶠ Z in 𝓝 0, ContinuousAt (fun Z => L Z X) Z)
    (hd : ∀ X, Tendsto (fun t => (ζ t).D Y (fun Z => L Z X)) limit (𝓝 (d X)))
    (x u v : Probe ι → E) :
    Tendsto (fun j => ((ζ j.1).prod μ).mean fun p =>
        (L p.1 (x p.2) - L (p.1 - j.2 • Y) (x p.2 + j.2 • u p.2 + j.2^2 • v p.2)) / j.2 -
        ⟪G,Y⟫ * L p.1 (x p.2))
      limTH (𝓝 (μ.mean fun w => d (x w) - L 0 (u w) - ⟪G,Y⟫ * L 0 (x w))) := by
  obtain ⟨X,hX⟩ := exists_bary μ.mean x
  obtain ⟨U,hU⟩ := exists_bary μ.mean u
  obtain ⟨V,hV⟩ := exists_bary μ.mean v
  have h1 := tendsto_bsec Y ((hc X).filter_mono nhdsWithin_le_nhds) (hd X)
  have h2 := tendsto_shift Y (hc U) (hd U)
  have h3 := (tendsto_snd_TH.mono_right nhdsWithin_le_nhds).mul (tendsto_shift Y (hc V) (hd V))
  have h4 := ((tendsto_mean_pd (hc X).self_of_nhds.continuousWithinAt).comp
    tendsto_fst_TH).const_mul ⟪G,Y⟫
  have h := ((h1.sub h2).sub h3).sub h4
  rw [zero_mul, sub_zero] at h
  rw [SFunc.sub, SFunc.sub, SFunc.const_mul, hX, hU, hX]
  refine h.congr' ?_
  filter_upwards [tendsto_snd_TH.eventually (eventually_mem_nhdsWithin)] with j hj
  simp only [Sampler.prod_mean, map_add, map_smul, smul_eq_mul, SFunc.add, SFunc.sub,
    SFunc.div_const, SFunc.const_mul, hX, hU, hV, Function.comp_apply]
  change 0 < j.2 at hj
  field_simp
  ring

/-- At the terminal function, backward flux limits to the common
Hessian correction in the dual variation inequality. -/
theorem tendsto_flux {m : QHerm ι → ℝ} (hm : GoodRank m)
    (hdm : ∀ X, fderiv ℝ m 0 X = m 0 * ⟪G,X⟫) :
    Tendsto (flux a G Y b μ (terminal m)) limTH
      (𝓝 (μ.mean fun w => (generalized m - m 0 • contract a G) (rankOne w.1) Y)) := by
  let L (Z : QHerm ι) :=
    (LinearMap.mulRight ℝ (m Z)).coprod (fderiv ℝ m Z).toLinearMap
  let d := (LinearMap.mulRight ℝ (fderiv ℝ m 0 Y)).coprod ((generalized m).flip Y)
  let s (w : Probe ι) := (w.2, rankOne w.1)
  let x (w : Probe ι) := s (raw G b w)
  let u (w : Probe ι) := (sigma a G Y w.1, -cross w.1 (tilt a G Y w.1))
  let v (w : Probe ι) := ((0 : ℝ), rankOne (tilt a G Y w.1))
  have lc (Z : QHerm ι) (p : ℝ × QHerm ι) :
      L Z p = p.1 * m Z + fderiv ℝ m Z p.2 := rfl
  have dc (p : ℝ × QHerm ι) :
      d p = p.1 * fderiv ℝ m 0 Y + generalized m p.2 Y := rfl
  have hx (w : Probe ι) (h : ℝ) :
      x w + h • u w + h^2 • v w = s (behind a G Y b h w) := by
    refine Prod.ext ?_ ?_ <;>
      simp [x, u, v, s, behind, raw, rankOne_sub, ← sub_eq_add_neg]
  have e (w : Probe ι) :
      (generalized m - m 0 • contract a G) (rankOne w.1) Y =
        d (x w) - L 0 (u w) - ⟪G,Y⟫ * L 0 (x w) := by
    simp only [dc, lc, x, u, s, raw, hdm, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, contract_apply, inner_neg_right, inner_cross_tilt, rankOne_inner,
      eval_cong, G.herm, sigma]
    ring
  simp only [e]
  refine (linear_limit G Y μ L d ?_ ?_ x u v).congr ?_
  · intro X
    simp only [lc]
    filter_upwards [hm.eventually_cont, hm.eventually_cont_apply X.2] with Z hmZ hdZ
    exact (continuousAt_const.mul hmZ).add hdZ
  · intro X
    simp only [lc, dc, SFunc.add, SFunc.const_mul]
    exact ((tendsto_cov_deriv hm Y).const_mul _).add (tendsto_generalized hm X.2 Y)
  · intro j
    simp only [hx]
    rfl

end OAI.NumberTheory.BSD.C10.Var
