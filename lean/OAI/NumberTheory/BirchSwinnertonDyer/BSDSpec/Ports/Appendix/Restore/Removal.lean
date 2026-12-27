module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Restore.Energy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Restore.Moments
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.ExpKernel
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Removal at polar sets via truncated potentials

For `λ` the sum of our two curvature measures we use the Radon–Nikodym
density version of the differentiation argument. At a point where the
density difference is positive we thus have a strict comparison between
ball masses, with gap bounded below by a fixed fraction of λ's mass.
By layer cake this transports directly to truncated potentials on small
balls. On a polar set, λ-almost everywhere its truncated potential grows
without bound in magnitude, hence so does the truncated potential
difference. This excludes a finite approximate limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3 BSD.P4.Spec
open MeasureTheory Filter Metric Set Real Asymptotics
open Bornology Potential.Normalized
open scoped Topology ENNReal

namespace BSDSpec.Ports.Appendix.Restore
open Disk

variable {W : ℂ → ℝ} {μ : Mass} {K : Set ℂ} {z : ℂ} {θ q : ℝ}

open Potential.ExpLocal
variable {ν : Measure ℂ} [IsLocallyFiniteMeasure ν] {ρ : ℝ}

def rad (ρ t : ℝ) := min (Real.exp (-t)) ρ

def chop (z : ℂ) (n : ℕ) (a : ℂ) : ℝ :=
  -Real.log (max (Real.exp (-n)) ‖z-a‖)

def scoop (ν : Measure ℂ) (z : ℂ) (ρ : ℝ) (n : ℕ) : ℝ :=
  -cut z ρ ν (Real.exp (-n))

omit [IsLocallyFiniteMeasure ν] in
theorem scoop_eq (n : ℕ) :
    scoop ν z ρ n = ∫ a in closedBall z ρ, chop z n a ∂ν := by
  rw [scoop, cut, ← integral_neg]
  rfl

theorem chop_int (n : ℕ) : IntegrableOn (chop z n) (closedBall z ρ) ν := by
  refine ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
    (Continuous.continuousOn ?_)
  exact (Continuous.log (by fun_prop) (by intro; positivity)).neg

theorem le_chop (n : ℕ) (a : ℂ) (t : ℝ) :
    t ≤ chop z n a ↔ t ≤ n ∧ dist a z ≤ Real.exp (-t) := by
  rw [chop, ← neg_le_neg_iff, neg_neg, Real.log_le_iff_le_exp (by positivity), max_le_iff,
      (Real.exp_le_exp).trans neg_le_neg_iff, dist_comm, dist_eq_norm]

omit [IsLocallyFiniteMeasure ν] in
theorem chop_nn (h : ρ ≤ 1) (n : ℕ) :
    0 ≤ᵐ[ν.restrict (closedBall z ρ)] chop z n := by
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with a ha
  rw [Pi.zero_apply, le_chop, neg_zero, Real.exp_zero]
  exact ⟨by positivity, (mem_closedBall.mp ha).trans h⟩

def layer (ν : Measure ℂ) (z : ℂ) (ρ t : ℝ) : ℝ :=
  ν.real (closedBall z (rad ρ t))

theorem cake (h : ρ ≤ 1) (n : ℕ) :
    scoop ν z ρ n = ∫ t in Ioc 0 (n : ℝ), layer ν z ρ t := by
  have hb (a : ℂ) : chop z n a ≤ n :=
    ((le_chop n a _).mp (le_refl _)).1
  rw [scoop_eq, Integrable.integral_eq_integral_Ioc_meas_le
    (chop_int n) (chop_nn h n) (Eventually.of_forall hb)]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  rw [layer, measureReal_def, Measure.restrict_apply' measurableSet_closedBall, measureReal_def]
  congr 2
  ext a
  simp [le_chop, ht.2, rad]

theorem layer_i (ν : Measure ℂ) [IsLocallyFiniteMeasure ν] (n : ℕ) :
    IntegrableOn (layer ν z ρ) (Ioc 0 (n : ℝ)) := by
  have ha : Antitone (layer ν z ρ) := by
    intro x y h
    exact measureReal_mono (closedBall_subset_closedBall (by unfold rad; gcongr))
      measure_closedBall_lt_top.ne
  exact ha.intervalIntegrable.1

open TopologicalSpace in
theorem locally_hot (h : Polar K) (hK : MeasurableSet K) :
    ∀ᵐ z ∂ν, z ∈ K → ∀ ρ : ℝ, 0 < ρ →
      hot (ν.restrict (closedBall z ρ)) z = ∞ := by
  have hb := isBasis_countableBasis ℂ
  have hh (s : countableBasis ℂ) :
      ∀ᵐ z ∂ν, z ∈ s.val → z ∈ K → hot (ν.restrict s.val) z = ∞ :=
    (ae_restrict_iff' (hb.isOpen s.property).measurableSet).mp (h.hot hK)
  filter_upwards [ae_all_iff.mpr hh] with z hz hz' ρ hp
  obtain ⟨s,hs,hzs,hsub⟩ := hb.mem_nhds_iff.mp (closedBall_mem_nhds z hp)
  exact top_unique ((hz ⟨s,hs⟩ hzs hz').symm.le.trans
    (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl))

private theorem heat_chop (a : ℂ) :
    heat z a ≤ ⨆ n, ENNReal.ofReal (chop z n a) := by
  by_cases he : z = a
  · simp [he, heat, chop, (Real.exp_pos _).le, ENNReal.iSup_natCast]
  rw [heat_eq he]
  obtain ⟨n,hn⟩ := exists_nat_gt (-Real.log (dist z a))
  refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal ((le_chop ..).mpr ⟨hn.le, ?_⟩))
  rw [neg_neg, Real.exp_log (dist_pos.mpr he), dist_comm]

theorem unbounded_scoop (h : ρ ≤ 1) (hd : hot (ν.restrict (closedBall z ρ)) z = ∞)
    (b : ℝ) : ∃ n, b < scoop ν z ρ n := by
  by_contra! he
  apply hd.not_lt
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := b))
  refine le_trans (lintegral_mono (fun a => heat_chop a)) ?_
  rw [lintegral_iSup]
  · refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (chop_int n) (chop_nn h n), ← scoop_eq]
    exact ENNReal.ofReal_le_ofReal (he n)
  · intro n
    unfold chop
    fun_prop
  · intro m n hmn a
    refine ENNReal.ofReal_le_ofReal ((le_chop ..).mpr ?_)
    have hh := (le_chop m a _).mp (le_refl (chop z m a))
    exact ⟨hh.1.trans (by exact_mod_cast hmn), hh.2⟩

def Stable (α β : Measure ℂ) (z : ℂ) : Prop :=
  ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ b, Tendsto (fun n => scoop α z ρ n - scoop β z ρ n) atTop (𝓝 b)

theorem Stable.swap {α β : Measure ℂ} (h : Stable α β z) : Stable β α z := by
  filter_upwards [h] with ρ hρ
  obtain ⟨b,hb⟩ := hρ
  exact ⟨_, by simpa only [neg_sub] using hb.neg⟩

theorem stableNear (hc : Curvature W μ) {a : ℝ} (h : Near z W a) :
    Stable μ.pos μ.neg z := by
  filter_upwards [cut_limit (curvature.mp hc) trivial (near_iff.mp h)] with ρ hρ
  obtain ⟨b,hb⟩ := hρ
  have ht : Tendsto (fun n : ℕ => Real.exp (-n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop, Eventually.of_forall fun _ => Real.exp_pos _⟩
  unfold scoop
  exact ⟨-b, (hb.comp ht).neg.congr fun n => by dsimp; ring⟩

def ratio (α ν : Measure ℂ) (z : ℂ) (t : ℝ) : ℝ :=
  α.real (closedBall z t) / ν.real (closedBall z t)

theorem density (α : Measure ℂ) [IsLocallyFiniteMeasure α] :
    ∀ᵐ z ∂ν, α.rnDeriv ν z < ∞ ∧
      Tendsto (ratio α ν z) (𝓝[>] 0) (𝓝 (α.rnDeriv ν z).toReal) := by
  filter_upwards [α.rnDeriv_lt_top ν, Besicovitch.ae_tendsto_rnDeriv α ν] with z hf ht
  refine ⟨hf, ((ENNReal.tendsto_toReal hf.ne).comp ht).congr ?_⟩
  intro t
  exact ENNReal.toReal_div _ _

theorem stable_le (h : Polar K) (hK : MeasurableSet K)
    (α β : Measure ℂ) [IsLocallyFiniteMeasure α] [IsLocallyFiniteMeasure β] :
    ∀ᵐ z ∂ν, z ∈ K → Stable α β z → α.rnDeriv ν z ≤ β.rnDeriv ν z := by
  filter_upwards [density (ν := ν) α, density (ν := ν) β, locally_hot h hK] with
    z ha hb hh hz hs
  rw [← ENNReal.toReal_le_toReal ha.1.ne hb.1.ne]
  by_contra! hlt
  obtain ⟨c,hc,hd⟩ := exists_between (sub_pos.mpr hlt)
  obtain ⟨δ,hδ,hgap⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((ha.2.sub hb.2).eventually (lt_mem_nhds hd))
  obtain ⟨ρ,⟨hp,h1⟩,⟨_,hρ⟩,b,ht⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
      ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hδ)).and hs)).exists
  obtain ⟨d,hbnd⟩ := ht.bddAbove_range
  obtain ⟨n,hn⟩ := unbounded_scoop h1 (hh hz ρ hp) (d / c)
  apply ((div_lt_iff₀' hc).mp hn).not_ge
  refine le_trans ?_ (hbnd (mem_range_self n))
  rw [cake h1, cake h1, cake h1]
  rw [← integral_const_mul, ← integral_sub (layer_i α n) (layer_i β n)]
  refine integral_mono ((layer_i ν n).const_mul _) ((layer_i α n).sub (layer_i β n)) ?_
  intro t
  have hx : rad ρ t ∈ Ioc 0 δ :=
    ⟨lt_min (Real.exp_pos _) hp, (min_le_right _ _).trans hρ⟩
  have hl : c < (layer α z ρ t - layer β z ρ t) / layer ν z ρ t := by
    rw [sub_div]
    exact hgap hx
  rcases (show 0 ≤ layer ν z ρ t from measureReal_nonneg).eq_or_lt with he|hpos
  · rw [← he, div_zero] at hl
    exact (hc.not_gt hl).elim
  exact ((lt_div_iff₀ hpos).mp hl).le

theorem remove {E' : Set ℂ} (hc : Curvature W μ) (hn : Normalized W)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hq : 0 ≤ q) (hd : Decay W θ q)
    (hK : IsClosed K) (hp : Polar K) (ht : Tests μ K)
    (hi : Independent E' q) (ha : ∀ z ∈ K \ E', ∃ a, Near z W a) :
    W =ᵐ[volume] 0 ∧ (∀ z a, Near z W a → a = 0) := by
  suffices hs : Supported μ E' by
    have he := (compare hc hn hi.finite.isCompact hs.tests).unique θ q hθ hq hd hi
    exact ⟨he, fun z _ h => tendsto_nhds_unique
      ((near_iff.mp h).congr' (he.filter_mono (Potential.ap_le_ae z))) tendsto_const_nhds⟩
  have hm := hK.measurableSet
  have hm' := hi.finite.measurableSet.compl
  unfold Supported
  have split (ρ : Measure ℂ) :
      ρ.restrict E'ᶜ = ρ.restrict (K ∩ E'ᶜ) + (ρ.restrict Kᶜ).restrict E'ᶜ := by
    rw [← Measure.restrict_add_restrict_compl (μ := ρ.restrict E'ᶜ) hm,
      Measure.restrict_restrict hm, Measure.restrict_restrict hm.compl,
      Measure.restrict_restrict hm', inter_comm Kᶜ]
  rw [split, split μ.neg, ht.supported hK]
  congr 1
  let σ := μ.pos + μ.neg
  have : IsFiniteMeasureOnCompacts σ := ⟨fun _ h => by
    unfold σ
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨h.measure_lt_top, h.measure_lt_top⟩⟩
  have hp' : μ.pos ≪ σ := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
  have hn' : μ.neg ≪ σ := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le)
  rw [← Measure.withDensity_rnDeriv_eq _ _ hp', ← Measure.withDensity_rnDeriv_eq _ _ hn',
    restrict_withDensity (hm.inter hm'), restrict_withDensity (hm.inter hm')]
  apply withDensity_congr_ae
  rw [EventuallyEq, ae_restrict_iff' (hm.inter hm')]
  filter_upwards [stable_le hp hm μ.pos μ.neg, stable_le hp hm μ.neg μ.pos] with z hpz hnz hz
  obtain ⟨_,hz'⟩ := ha z hz
  have hs := stableNear hc hz'
  exact le_antisymm (hpz hz.1 hs) (hnz hz.1 hs.swap)

end BSDSpec.Ports.Appendix.Restore

end OAI.NumberTheory.BirchSwinnertonDyer
