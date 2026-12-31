module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Bounded
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Vanishing-energy case

Uncharged energy vanishes in the limit. Energy convergence holds even with charges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {I : Type*} {U : UFrame I}
  {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [CompleteLattice M] [Ranked M]
  {s : I → ℝ} {q : RankLimit U L s M}
  {ι : Type} [Fintype ι] {X Y : Test ι}

namespace Stream

variable (S : Stream q ι)

def Dry (X) := Tendsto (fun i => s i * billRaw (S.c i).reg ((S.c i).d X)) U.f (𝓝 0)

private theorem neg_test {x r : ℝ} (h : ∀ N : ℝ, 0 < N → 2*N*x - N^2*r ≤ 0) : x ≤ 0 := by
  have t : Tendsto (fun N : ℝ => N*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).mul_const r)
  have : 2*x ≤ 0 := by
    apply ge_of_tendsto t
    filter_upwards [self_mem_nhdsWithin] with N hN
    change 0 < N at hN
    apply le_of_mul_le_mul_left _ hN
    linarith [h N hN]
  linarith

variable [∀ i, CutOK (L i)] [U.CI] [CutOK M]
variable (hx : X ∈ tests ι) (dry : S.Dry X)
include hx dry

theorem rest_zero : S.rest.w X = 0 := by
  have upper (y) (hy : S.rest.reg y) : S.rest.d X y ≤ 0 := by
    obtain ⟨a,rfl,g⟩ := S.recover hy
    apply neg_test (r := rk (q a))
    intro N hn
    apply le_of_tendsto_of_tendsto
      (((g.tendsto X).const_mul _).sub ((q.tendsto_rk a).const_mul _)) dry
    filter_upwards [g.regular] with i gi
    linarith [mul_le_mul_of_nonneg_left (((S.ax i).paid hx).cash gi hn.le) (S.scale i).le]
  apply (S.rest.raw hx).fuel_zero _ upper
  apply (upper _ S.rest.reg_top).antisymm
  rw [← neg_nonpos]
  rw [← show q ⊤ = ⊤ by simp]
  have g := S.result.top
  apply neg_test (r := rk (q ⊤))
  intro N hn
  apply le_of_tendsto_of_tendsto
    (((g.tendsto X).neg.const_mul _).sub ((q.tendsto_rk ⊤).const_mul _)) dry
  apply Eventually.of_forall
  intro i
  have h := ((S.ax i).paid hx).cash_dual (S.c i).reg_bot hn.le
  simp at h
  simp only [Pi.top_apply]
  linarith [mul_le_mul_of_nonneg_left h (S.scale i).le]

open MeasureTheory Set

omit dry in
private theorem band_convergence (J : CutTilt (∀ i, L i)) (hj : (J.refMap q).Uses S.rest.reg)
    {N : ℝ} (hn : 0 ≤ N) :
    Tendsto (fun i => s i * ∫ t in Ioc 0 N, price (S.c i) X (atCharge J i) t)
      U.f (𝓝 (∫ t in Ioc 0 N, price S.rest X (J.refMap q) t)) := by
  let f := price S.rest X (J.refMap q)
  let g i := price (S.c i) X (atCharge J i)
  have cf : Continuous f := ((S.rest.raw hx).tilt _).continuous_profit
  have cg i : Continuous (g i) := (((S.c i).raw hx).tilt _).continuous_profit
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,d⟩ : ∃ δ : ℝ, 0 < δ ∧ δ*N < ε :=
    ⟨ε/(N+1),by positivity, by rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]; linarith⟩
  have : Nonempty (Icc (0:ℝ) N) := ⟨⟨0,le_rfl,hn⟩⟩
  have u : ∀ᶠ i in U.f, ∀ t : Icc (0:ℝ) N, ‖s i * g i t - f t‖ ≤ δ := by
    apply U.eventually_forall.mpr
    intro t
    obtain ⟨z,hz⟩ : ∃ z, Tendsto t U.f (𝓝 z) := ⟨_, (U.ultra.map t).le_nhds_lim⟩
    have tv := (continuous_subtype_val.tendsto z).comp hz
    have limit : Tendsto (fun i =>
        s i * rk (⊤ : L i) * |((t i):ℝ)-z| + |s i * g i z - f (t i)|) U.f (𝓝 0) := by
      have v : Tendsto (fun i => s i * g i z) U.f (𝓝 (f z)) :=
        S.covered_price (S.covered hx) hx J hj z
      simpa [Pi.top_apply, Function.comp_def] using
        (((q.tendsto_rk ⊤).mul (tv.sub_const z.val).abs).add
          (v.sub ((cf.tendsto z).comp tv)).abs)
    filter_upwards [limit.eventually (gt_mem_nhds hδ)] with i hi
    have p : |g i (t i)-g i z| ≤ rk (⊤ : L i) * |((t i):ℝ)-z| :=
      (((S.c i).raw hx).tilt _).profit_lipschitz _ _
    rw [Real.norm_eq_abs]
    apply (abs_sub_le _ (s i * g i z) _).trans
    rw [← mul_sub,abs_mul, abs_of_pos (S.scale i)]
    linarith [mul_le_mul_of_nonneg_left p (S.scale i).le]
  filter_upwards [u] with i ui
  rw [dist_eq_norm_sub, ← integral_const_mul,
    ← integral_sub (cg i |>.integrableOn_Ioc.const_mul _) cf.integrableOn_Ioc]
  apply lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (C := δ)
    measure_Ioc_lt_top (fun t ht => ui ⟨t,ht.1.le,ht.2⟩))
  simpa [Real.volume_real_Ioc_of_le hn] using d

theorem dry_convergence (J : CutTilt (∀ i, L i)) (hj : (J.refMap q).Uses S.rest.reg) :
    Tendsto (fun i => s i * billRaw (S.c i).reg ((S.c i).d X + (atCharge J i).bonus))
      U.f (𝓝 (billRaw S.rest.reg (S.rest.d X + (J.refMap q).bonus))) := by
  have hz := S.rest_zero hx dry
  unfold Chart.w at hz
  have r : Paid S.rest.reg (S.rest.d X) := ⟨S.rest.raw hx,by simp [hz]⟩
  have b0 : billRaw S.rest.reg (S.rest.d X) = 0 := by simp [billRaw,hz]
  have v := r.band_upper (J.refMap q)
  rw [b0,mul_zero,add_zero,CutTilt.weightSum_refMap] at v
  rw [v.antisymm ((r.tilt _).band_lower _)]
  have c := (S.band_convergence hx J hj J.weightSum_nonneg).const_mul 2
  have e := c.add (dry.const_mul 2)
  rw [mul_zero,add_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le c e (fun i => ?_) (fun i => ?_)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((((S.ax i).paid hx).tilt _).band_lower _) (S.scale i).le
  · have g := ((S.ax i).paid hx).band_upper (atCharge J i)
    rw [show (atCharge J i).weightSum = J.weightSum by simp [atCharge]] at g
    unfold price
    linarith only [mul_le_mul_of_nonneg_left g (S.scale i).le]

end Stream
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
