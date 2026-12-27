module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Counting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Riesz
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.MeasureTheory.Integral.Prod


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace BSD.P3.Potential


open TopologicalSpace Germ

namespace Substitution

variable {U : Opens ℂ} {g : ℂ → ℂ}

section

variable {n : ℕ}

private lemma unit_root (hn : 0 < n) {a : ℂ} (ha : ‖a‖ = 1) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ b ^ n = a := by
  let b := Complex.exp (Complex.log a / n)
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have hb : b ^ n = a := by
    rw [← Complex.exp_log ha']
    unfold b
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
  refine ⟨b,(pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp ?_,hb⟩
  rw [← norm_pow, hb, ha, one_pow]

private lemma unit_pow (hn : 0 < n) : MeasurePreserving (· ^ n) (circ 0 1) (circ 0 1) := by
  have hm : Measurable (fun a : ℂ ↦ a ^ n) := by fun_prop
  have rot {a : ℂ} (ha : ‖a‖ = 1) : MeasurePreserving (a * ·) (circ 0 1) (circ 0 1) := by
    simpa [ha] using circ_affine 0 a
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  let f := s.indicator (1 : ℂ → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map hf hm]
  calc
    _ = ∫⁻ a, ∫⁻ w, f (a * w ^ n) ∂circ 0 1 ∂circ 0 1 := by
      symm
      refine (lintegral_congr_ae ?_).trans
        (show (∫⁻ _, ∫⁻ w, f (w ^ n) ∂circ 0 1 ∂circ 0 1) = _ from by simp [f])
      filter_upwards [circ_unit] with a ha
      obtain ⟨b,hb,rfl⟩ := unit_root hn ha
      simp_rw [← mul_pow]
      exact (rot hb).lintegral_comp (hf.comp hm)
    _ = _ := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine (lintegral_congr_ae ?_).trans
        (show (∫⁻ _, ∫⁻ a, f a ∂circ 0 1 ∂circ 0 1) = _ from by simp [f])
      filter_upwards [circ_unit] with w hw
      simp_rw [mul_comm _ (w ^ n)]
      exact (rot (by simp [hw])).lintegral_comp hf

private lemma circ_pow (hn : 0 < n) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun w ↦ z + w ^ n) (circ 0 r) (circ z (r ^ n)) := by
  have hm : Measurable (fun w ↦ z + w ^ n) := by fun_prop
  have h : MeasurePreserving (fun w ↦ (r:ℂ) * w) (circ 0 1) (circ 0 r) := by
    simpa [abs_of_pos hr] using circ_affine 0 r
  refine ⟨hm, ?_⟩
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  simpa [Function.comp_def, mul_pow, abs_of_pos hr]
    using ((circ_affine z ((r:ℂ) ^ n)).comp (unit_pow hn)).map_eq

end

open Local

variable {s : Set ℂ} {f : ℂ → EReal} {μ ν : Measure ℂ} {z : ℂ}

lemma proper_comp (hg : Substitution U g) (hf : Proper f s) (h : MapsTo g U s) :
    Proper (f ∘ g) U := by
  refine ⟨hf.sh_comp U.2 hg.analytic h, fun {z} hz ↦ ?_⟩
  have hmap := (hg.analytic z hz).eventually_constant_or_nhds_le_map_nhds.resolve_left
    (hg.nonconst hz)
  exact frequently_map.mp ((hf.frequently (h hz)).filter_mono hmap)

lemma pull_inj_compact (hg : Substitution U g) (hf : Riesz f s μ)
    (h : MapsTo g U s) (hv : Riesz (f ∘ g) U ν)
    (hi : InjOn g U) {K : Set ℂ} (hc : IsCompact K) (hs : K ⊆ U) :
    ν K = μ (g '' K) := by
  obtain ⟨m,hm,hp,hn⟩ :=
    hf.curv.pullback U.2 hg.analytic (fun _ hz ↦ hg.deriv_ne hi hz) hi h
  have e := hv.curv.eval_eq hm hc hs
  rw [Mass.eval_ofMeasure, Mass.eval, measureReal_def, measureReal_def, measureReal_def,
    hp K hc hs, hn K hc hs] at e
  refine (ENNReal.toReal_eq_toReal_iff' (hv.finite hc hs).ne (hf.finite
    (hc.image_of_continuousOn (hg.analytic.mono hs).continuousOn)
    (h.mono_left hs).image_subset).ne).mp ?_
  simpa using e

lemma pull_inj (hg : Substitution U g) (hf : Riesz f s μ)
    (h : MapsTo g U s) (hv : Riesz (f ∘ g) U ν)
    (hi : InjOn g U) {A : Set ℂ} (hc : IsSigmaCompact A) (hs : A ⊆ U) :
    ν A = μ (g '' A) := by
  obtain ⟨K,hK,rfl⟩ := hc
  have hm : Monotone fun i ↦ g '' accumulate K i :=
    fun _ _ he ↦ image_mono (monotone_accumulate he)
  rw [← iUnion_accumulate] at hs ⊢
  rw [monotone_accumulate.measure_iUnion, image_iUnion, hm.measure_iUnion]
  exact iSup_congr fun i ↦ hg.pull_inj_compact hf h hv hi (isCompact_accumulate hK i)
    ((subset_iUnion _ i).trans hs)

private lemma fits {z : ℂ} {s : Set ℂ} (hs : IsOpen s) (hz : z ∈ s) :
    ∀ᶠ t in atBot, closedBall z (exp t) ⊆ s := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hz)
  exact (tendsto_exp_atBot.eventually (ge_mem_nhds hr)).mono fun _ ht ↦
    (closedBall_subset_closedBall ht).trans h

/-- Compare circle-mean slopes in the normal form coordinate. -/
private lemma atom_pow {n : ℕ} (hn : 0 < n)
    (hf : Riesz f s μ) (hz : z ∈ s)
    {t : Set ℂ} (hv : Riesz (fun w ↦ f (z + w ^ n)) t ν) (h0 : 0 ∈ t) :
    ν.real {0} = μ.real {z} * n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : Tendsto (fun x : ℝ ↦ n * x) atBot atBot :=
    tendsto_id.const_mul_atBot hn'
  have hc := hm.eventually (fits hf.isOpen hz)
  have e : ∀ᶠ x in atBot, increment (fun w ↦ f (z + w ^ n)) 0 (exp x) =
      increment f z (exp (n * x)) := by
    filter_upwards [hc] with x hx
    have hp := circ_pow hn z (exp_pos x)
    have hi := (hf.circle (exp_pos _) hx).2
    rw [← exp_nat_mul] at hp
    rw [increment, increment, zero_pow hn.ne', add_zero, ← hp.map_eq, integral_map
      hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.1)]
  obtain ⟨X,hX⟩ := eventually_atBot.mp e
  refine tendsto_nhds_unique ((hv.tends_to_atom h0).congr' ?_)
    (((hf.tends_to_atom hz).comp hm).mul_const (n:ℝ))
  filter_upwards [fits hv.isOpen h0, hc, eventually_lt_atBot X] with x hx hx' hxX
  have hd : HasDerivAt (fun x : ℝ ↦ n * x) n x := by
    simpa using (hasDerivAt_id' x).const_mul (n:ℝ)
  have hd' := (hf.deriv_right hx').comp x hd.hasDerivWithinAt
    (show MapsTo _ (Ioi x) _ from fun _ hy ↦ mul_lt_mul_of_pos_left hy hn')
  rw [← (hv.deriv_right hx).derivWithin (uniqueDiffWithinAt_Ioi _)]
  refine (hd'.congr_of_eventuallyEq ?_ (hX x hxX.le)).derivWithin (uniqueDiffWithinAt_Ioi _)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hxX)] with y hy using hX y hy

lemma pull_atom (hg : Substitution U g) (hf : Riesz f s μ)
    (h : MapsTo g U s) (hv : Riesz (f ∘ g) U ν) (hz : z ∈ U) :
    ν {z} = mult g z * μ {g z} := by
  obtain ⟨ψ,V,h0,e0,hm,ha,hi,e⟩ := hg.param hz
  have hψ := of_inj ha hi
  obtain ⟨σ,hσ⟩ := (hψ.proper_comp hv.toProper hm).exists_riesz
  have eσ := hψ.pull_inj_compact hv hm hσ hi isCompact_singleton (singleton_subset_iff.mpr h0)
  rw [image_singleton,e0] at eσ
  have ep := atom_pow (hg.mult_pos hz) hf (h hz)
    (hσ.congr (fun w hw ↦ congrArg f (e w hw))) h0
  rw [← eσ]
  refine (ENNReal.toReal_eq_toReal_iff' (hσ.atom_finite h0).ne
    (ENNReal.mul_ne_top (by simp) (hf.atom_finite (h hz)).ne)).mp ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]
  exact ep

private lemma indicator_int {A : Set ℂ} (hA : MeasurableSet A) (c : ℝ) :
    (∫⁻ w, ENNReal.ofReal (A.indicator (fun _ ↦ c) w) ∂μ) = ENNReal.ofReal c * μ A := by
  rw [show (fun w ↦ ENNReal.ofReal (A.indicator (fun _ ↦ c) w)) =
      A.indicator (fun _ ↦ ENNReal.ofReal c) by ext w; by_cases hw : w ∈ A <;> simp [hw]]
  rw [lintegral_indicator hA, setLIntegral_const]

lemma pull_piece (hg : Substitution U g) (hf : Riesz f s μ)
    (h : MapsTo g U s) (hv : Riesz (f ∘ g) U ν)
    {A : Set ℂ} (hp : Partition U g A) :
    ν A = ∫⁻ w, ENNReal.ofReal (count g A w) ∂μ := by
  induction hp with
  | @chart A hA V hv' hi hsub =>
    have hh := hg.restrict hv'
    have hc := Partition.sigmaCompact hA
    rw [hh.pull_inj hf (h.mono_left hv') (hv.mono V.2 hv') hi hc hsub,
      hh.count_inj hsub hi, indicator_int (Partition.measurableOf
        (hc.image_of_continuousOn (hh.analytic.mono hsub).continuousOn))]
    simp
  | atom hz =>
    rw [hg.pull_atom hf h hv hz, hg.count_atom hz, indicator_int (measurableSet_singleton _)]
    simp
  | union hd ha hb iha ihb =>
    rw [measure_union hd hb.measurableSet, iha, ihb, ha.count_union hb hg hd,
      ← lintegral_add_left (ha.measurable hg).ennreal_ofReal]
    exact lintegral_congr fun _ ↦ (ENNReal.ofReal_add (count_nonneg ..) (count_nonneg ..)).symm

theorem pull_riesz (hg : Substitution U g) (hf : Riesz f s μ)
    (h : MapsTo g U s) (hv : Riesz (f ∘ g) U ν)
    {D : Disk} (hD : D.set ⊆ U) :
    ν D.set = nMass g μ D :=
  hg.pull_piece hf h hv (hg.partition (isCompact_closedBall ..) hD)

end Substitution

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
