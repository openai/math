module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Gale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Snow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Cut
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Shades

Sector cutoffs and tempered series. Applications:
* holomorphic variation of angular kernel integral;
* folding against fixed determinant;
* removing cutoff under absolute convergence on unfolding.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate


open Set MeasureTheory

section Bulk

variable {ι κ : Type*} {S : Set ℂ}

structure Bulk (S : Set ℂ) (f : ι → ℂ → ℂ) : Prop where
  integrable (i) : IntegrableOn (f i) S
  sum : Summable (fun i => ∫ z in S, ‖f i z‖)

variable {f : ι → ℂ → ℂ}

lemma Bulk.restrict (h : Bulk S f) {r : κ → ι} (hr : Function.Injective r) :
    Bulk S (fun i => f (r i)) :=
  ⟨fun _ => h.integrable _, h.sum.comp_injective hr⟩

lemma Bulk.prod [Fintype κ] {g : κ → ι → ℂ → ℂ} (h : ∀ i, Bulk S (g i)) :
    Bulk S (fun p : κ × ι => g p.1 p.2) := by
  refine ⟨fun p => (h p.1).integrable _, ?_⟩
  exact (summable_prod_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _))).mpr
    ⟨fun i => (h i).sum, (hasSum_fintype _).summable⟩

lemma Bulk.swept {A : ι → Mat ℤ} (h : Bulk sky f) (hA : ∀ i, 0 < (A i).det) :
    Bulk band (fun i => sweep (A i) (f i)) := by
  refine ⟨fun i => (integrableOn_sweep (hA i) _).mpr (h.integrable i), ?_⟩
  simp_rw [← sweep_norm, integral_sweep (hA _)]
  exact h.sum

lemma Bulk.integrable_tsum [Countable ι] (h : Bulk S f) :
    IntegrableOn (fun z => ∑' i, f i z) S := by
  refine ⟨.tsum (fun i => (h.integrable i).1), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun z => enorm_tsum_le_tsum_enorm) ?_
  rw [lintegral_tsum (fun i => (h.integrable i).1.enorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (h.integrable _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) h.sum]
  exact ENNReal.ofReal_lt_top


lemma Bulk.close [Countable ι] (h : Bulk S f) (hs : MeasurableSet S) {g : ℂ → ℂ}
    (hg : ∀ z ∈ S, HasSum (fun i => f i z) (g z)) :
    IntegrableOn g S ∧ HasSum (fun i => ∫ z in S, f i z) (∫ z in S, g z) := by
  have e : (fun z => ∑' i, f i z) =ᵐ[volume.restrict S] g :=
    (ae_restrict_mem hs).mono (fun z hz => (hg z hz).tsum_eq)
  refine ⟨h.integrable_tsum.congr e, ?_⟩
  rw [← integral_congr_ae e]
  exact hasSum_integral_of_summable_integral_norm h.integrable h.sum

lemma flatten [Fintype κ] {g : κ → ι → ℂ} {a : κ → ℂ} (h : ∀ i, HasSum (g i) (a i)) :
    HasSum (fun p : κ × ι => g p.1 p.2) (∑ i, a i) := by
  have hn : Summable (fun p : κ × ι => ‖g p.1 p.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun i => (h i).summable.norm, (hasSum_fintype _).summable⟩
  have hs := hn.of_norm.hasSum
  rw [← (hs.prod_fiberwise h).unique (hasSum_fintype a)]
  exact hs

end Bulk

open Sector

open Metric in
lemma diff_integral {T : Set ℂ} (hT : IsOpen T)
    {f : ℂ → ℂ → ℂ} (hc : ∀ U, U ⊆ T → IsCompact U → Hasty U f)
    (hd : ∀ s ∈ T, ∀ z ∈ wide, DifferentiableAt ℂ (fun t => f t z) s) :
    DifferentiableOn ℂ (fun s => ∫ z in wide, f s z) T := by
  intro s hs
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (hT.mem_nhds hs)
  obtain ⟨B,hBi,hB⟩ := (hc _ h (isCompact_closedBall s r)).dominator
  let F (t z) := slope (fun t => f t z) s t
  have hi (t) (ht : t ∈ T) : IntegrableOn (f t) wide :=
    (hc _ (singleton_subset_iff.mpr ht) isCompact_singleton).integrable _ rfl
  have ev : T ∈ 𝓝[≠] s := mem_nhdsWithin_of_mem_nhds (hT.mem_nhds hs)
  have lim : Tendsto (fun t => ∫ z in wide, F t z) (𝓝[≠] s)
       (𝓝 (∫ z in wide, deriv (fun t => f t z) s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => (B z + B z)/r) ?_ ?_ (((hBi.add hBi).div_const _).integrableOn) ?_

    · filter_upwards [ev] with t ht
      simp only [F,slope_def_field]
      exact (((hi t ht).sub (hi s hs)).div_const _).1
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hr)] with t ht hb
      filter_upwards [ae_restrict_mem wide_open.measurableSet] with z hz
      dsimp only [F]; rw [ ← dslope_of_ne _ ht]
      refine Complex.norm_dslope_le_div_of_mapsTo_ball ?_ ?_ hb
      · exact fun u hu => (hd _ (h (ball_subset_closedBall hu)) _ hz).differentiableWithinAt
      · exact fun u hu => (dist_le_norm_add_norm ..).trans <| add_le_add
          (hB _ (ball_subset_closedBall hu) z hz)
          (hB _ (mem_closedBall_self hr.le) z hz)
    · filter_upwards [ae_restrict_mem wide_open.measurableSet] with z hz
      exact hasDerivAt_iff_tendsto_slope.mp (hd s hs z hz).hasDerivAt
  refine DifferentiableAt.differentiableWithinAt (HasDerivAt.differentiableAt
    (hasDerivAt_iff_tendsto_slope.mpr (lim.congr' ?_)))
  filter_upwards [ev] with t ht
  simp only [F,slope_def_field]
  rw [integral_div, integral_sub (hi t ht) (hi s hs)]


variable {α ι : Type*} {T : Set α} {f : α → ℂ → ℂ}

lemma dome_puffy : Puffy T (fun _ z => (dome z : ℂ)) :=
  Puffy.bounded 1 (fun _ _ => ContinuousOn.aestronglyMeasurable
    (fun _ hz => (Complex.continuous_ofReal.continuousAt.comp (dome_cont (pos hz))).continuousWithinAt) wide_open.measurableSet)
    (fun _ _ z hz => by simpa [abs_of_nonneg (dome_nonneg z)] using dome_le (pos hz))

lemma Hasty.mul_dome (h : Hasty T f) : Hasty T (fun a z => dome z * f a z) :=
  h.mul_left dome_puffy

lemma dome_sky (f : ℂ → ℂ) :
    (∫ z in sky, dome z * f z) = ∫ z in wide, dome z * f z :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero open_sky.measurableSet
    (fun _ hz => pos hz) (fun _ hz => by simp [dome_zero hz.2])

lemma dome_bulk {a : ι → ℝ} (ha : Summable a)
    {f : ι → ℂ → ℂ} (h : Hasty univ f) :
    Bulk sky (fun i z => dome z * (a i * f i z)) := by
  have k : Hasty univ (fun i z => dome z * f i z) := h.mul_dome
  obtain ⟨b,hb,hs⟩ := k.dominator
  simp_rw [mul_left_comm (dome _ : ℂ) ((a _ : ℝ) : ℂ)]
  refine ⟨fun i => (((k.integrable i trivial).of_forall_sdiff_eq_zero
    open_sky.measurableSet (fun _ hz => by simp [dome_zero hz.2])).const_mul _),
    (ha.norm.mul_right (∫ z in wide, b z)).of_norm_bounded fun i => ?_⟩
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero open_sky.measurableSet
      (show wide ⊆ sky from fun _ hz => pos hz)]
  · simp_rw [norm_mul ((a i : ℝ) : ℂ), Complex.norm_real, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact integral_mono_ae (k.integrable i trivial).norm hb.integrableOn
      ((ae_restrict_mem wide_open.measurableSet).mono (hs i trivial))
  · exact fun _ hz => by simp [dome_zero hz.2]

variable {D : ℕ} [NeZero D]

/-- Integrate using the fixed sector partition of unity. -/
def paint (F : Label D → ℂ → ℂ) := ∑ M, ∫ z in wide, dome z * F M z

variable {F G : Label D → ℂ → ℂ}

lemma paint_congr (h : ∀ M z, z ∈ wide → F M z = G M z) : paint F = paint G :=
  Finset.sum_congr rfl (fun M _ => setIntegral_congr_fun wide_open.measurableSet
    (fun z hz => congrArg (fun c : ℂ => dome z * c) (h M z hz)))

lemma paint_mul (c : ℂ) (F : Label D → ℂ → ℂ) : paint (fun M z => c * F M z) = c * paint F := by
  simp only [paint, Finset.mul_sum]
  simp_rw [mul_left_comm _ c, integral_const_mul]

lemma paint_sum [Fintype ι] {H : ι → Label D → ℂ → ℂ}
    (h : ∀ i M, Hasty (univ : Set Unit) (fun _ => H i M)) :
    paint (fun M z => ∑ i, H i M z) = ∑ i, paint (H i) := by
  simp only [paint,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun M _ => integral_finsetSum _ (fun i _ => (h i M).mul_dome.integrable () trivial))

lemma diff_paint {T : Set ℂ} (hT : IsOpen T) {H : ℂ → Label D → ℂ → ℂ}
    (hc : ∀ M U, U ⊆ T → IsCompact U → Hasty U (fun a => H a M))
    (hd : ∀ s ∈ T, ∀ M z, z ∈ wide → DifferentiableAt ℂ (fun s => H s M z) s) :
    DifferentiableOn ℂ (fun s => paint (H s)) T :=
  .fun_sum fun M _ => diff_integral hT (fun _ hs hk => (hc M _ hs hk).mul_dome)
    (fun s hs z hz => (hd s hs M z hz).const_mul _)

lemma paint_tendsto {ℓ : Filter α} [ℓ.IsCountablyGenerated]
    {H : α → Label D → ℂ → ℂ}
    (h : ∀ M, Hasty T (fun a => H a M)) (hT : T ∈ ℓ)
    (k : ∀ M z, z ∈ wide → Tendsto (fun a => H a M z) ℓ (𝓝 (F M z))) :
    Tendsto (fun a => paint (H a)) ℓ (𝓝 (paint F)) := by
  refine tendsto_finsetSum _ fun M _ => ?_
  have m := (h M).mul_dome
  obtain ⟨b,i,d⟩ := m.dominator
  have e := ae_restrict_mem (μ := volume) wide_open.measurableSet
  exact tendsto_integral_filter_of_dominated_convergence b
    (Eventually.mono hT m.meas) (Eventually.mono hT fun a ha => e.mono (d a ha))
    i.integrableOn (e.mono fun z hz => (k M z hz).const_mul _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
