module

public import OAI.Analysis.VectorCalculus.Energy
public import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Statement
public import OAI.Analysis.Fourier.WeightedSobolev.Imports
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Dependence
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import OAI.Analysis.HeatKernel.LebesgueEstimates
import OAI.Analysis.HeatKernel.SobolevEstimates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Common tools for Leray

H⁰/L² identification, gradients, lifting and measurability,
derivatives for strong trajectories, basic energy facts, Sobolev inequality.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set _root_.MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace LerayHopf
open scoped FastVector FastLp FastSob

open TopologicalSpace

scoped instance {w : Weight} : SecondCountableTopology (HartleySpace w R3) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  exact (HartleySpace.coeffLIE ℝ).isometry.isEmbedding.toIsInducing.secondCountableTopology

scoped instance {w : Weight} : MeasurableSpace (HartleySpace w R3) := borel _
scoped instance {w : Weight} : BorelSpace (HartleySpace w R3) := ⟨rfl⟩

section

/-! ## Norms and embeddings -/

scoped instance : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

abbrev toSup : H3 →L[ℝ] Leb ⊤ R3 := HartleySpace.toLp ⊤
abbrev toSix : H3 →L[ℝ] Leb 6 R3 := HartleySpace.toLp 6

def rhs (ν c : ℝ) (v : H3) : H0 :=
  ν • HartleySpace.coordLaplacian (.polynomial 0) v - c • HartleySpace.leray
    (HartleySpace.matrixDivergence (.polynomial 0) (HartleySpace.outer v v))

/-- Weighted sup estimate allowing `t^(-1/4)` behavior near zero. -/
def Discounted (v : ℝ → H3) (T M : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, t ^ (1 / 4 : ℝ) * ‖toSup (v t)‖ ≤ M

/-! H⁰ is isometrically L² (`Fourier.WeightedSobolev.HartleySpace.toL2_surjective` for surjectivity). -/

export HartleySpace (toL2_norm toL2_inner inner_eq_integral)

lemma mass (v : H0) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_eq_integral v v

lemma mass_integrable (v : H0) : Integrable (fun x => ‖v x‖ ^ 2) :=
  v.memLp.integrable_norm_pow (by decide)

variable {k : ℕ}

lemma toH0_coe (v : Sobolev k R3) : (toH0 v : R3 → R3) = v :=
  HartleySpace.coe_toWeight (Weight.polynomial_mono (Nat.zero_le _)) v

lemma toH0_toL2 (v : Sobolev k R3) : (toH0 v).toL2 = v.toL2 :=
  HartleySpace.toL2_toWeight (Weight.polynomial_mono (Nat.zero_le _)) v

lemma physical (v : Sobolev k R3) : ‖v.toL2‖ = ‖toH0 v‖ :=
  (congrArg _ (toH0_toL2 v)).symm.trans (toL2_norm _)

lemma norm_toH0_le (v : Sobolev k R3) : ‖toH0 v‖ ≤ ‖v‖ :=
  HartleySpace.norm_toWeight_le (Weight.polynomial_mono (Nat.zero_le _)) v

lemma toH0_injective : Function.Injective (toH0 (k := k)) :=
  HartleySpace.toWeight_injective (Weight.polynomial_mono (Nat.zero_le _))

lemma toH1_coe (v : H3) : (toH1 v : R3 → R3) = v :=
  HartleySpace.coe_toWeight (Weight.polynomial_mono (by decide)) v

lemma toH0_toH1 (v : H3) : toH0 (toH1 v) = toH0 v :=
  HartleySpace.ext (by rw [toH0_coe, toH1_coe, toH0_coe]; exact fun _ => rfl)

lemma solenoidal_sub {u v : Sobolev k R3} (hu : Solenoidal u) (hv : Solenoidal v) :
    Solenoidal (u - v : Sobolev k R3) := by
  rw [HartleySpace.solenoidal_iff] at *
  rw [map_sub, hu, hv]

lemma solenoidal_add {u v : Sobolev k R3} (hu : Solenoidal u) (hv : Solenoidal v) :
    Solenoidal (u + v : Sobolev k R3) := by
  rw [HartleySpace.solenoidal_iff] at *
  rw [map_add, hu, hv]

lemma approx_compact {u : Sobolev k R3} (hu : Solenoidal u) :
    ∃ v : ℕ → Sobolev k R3, (∀ n, Solenoidal (v n)) ∧ (∀ n, ContDiff ℝ ∞ (v n)) ∧
      (∀ n, HasCompactSupport (v n)) ∧ Tendsto v atTop (𝓝 u) := by
  obtain ⟨v, hm, ht⟩ := mem_closure_iff_seq_limit.mp (HartleySpace.mem_closure_solenoidal 0 hu)
  exact ⟨v, fun n => (hm n).1, fun n => (hm n).2.1, fun n => (hm n).2.2.1, ht⟩

abbrev smoothTo (t : ℝ) : Sobolev k R3 →L[ℝ] H3 := HartleySpace.heatTo (.polynomial 3) t

lemma smoothTo_sol {u : Sobolev k R3} (hu : Solenoidal u) {t} (ht : 0 < t) :
    Solenoidal (smoothTo t u) := by
  rw [HartleySpace.solenoidal_iff] at hu ⊢
  unfold smoothTo
  rw [HartleySpace.leray_heatTo ht.le (fun h => (ht.ne' h).elim), hu]

lemma smoothTo_eq (hk : k ≤ 3) {t} (ht : 0 < t) (u : Sobolev k R3) :
    HartleySpace.toWeight (.polynomial k) (smoothTo t u) = HartleySpace.heat t u := by
  have h : Weight.polynomial k ≤ Weight.polynomial 3 := Weight.polynomial_mono hk
  unfold smoothTo
  rw [← HartleySpace.heatTo_zero h, ← HartleySpace.heatTo_add le_rfl ht.le (fun _ => h)
    (fun e => (ht.ne' e).elim), zero_add]

lemma smoothTo_limit (hk : k ≤ 3) (u : Sobolev k R3) :
    Tendsto (fun t => HartleySpace.toWeight (.polynomial k) (smoothTo t u)) (𝓝[>] 0) (𝓝 u) := by
  exact (HartleySpace.heat_limit u).congr'
    (eventually_mem_nhdsWithin.mono fun _ ht => (smoothTo_eq hk ht u).symm)

/-- Heat mollification into H³ agrees with Lᵖ mollification. -/
lemma smoothTo_leb
    {p : ENNReal} [Fact (1 ≤ p)] (hp : 2 ≤ p) {t : ℝ} (ht : 0 < t) {u : H0} {v : Leb p R3}
    (heq : v =ᵐ[volume] u) :
    HartleySpace.toLp p (smoothTo t u) = heatLp p p t v := by
  apply Lp.ext
  apply (HartleySpace.toLp_ae (by decide) hp _).trans
  rw [smoothTo, heatTo_eq _ ht, ← heat_congr (z := t) ht heq]
  exact (heatLp_ae le_rfl ht v).symm

lemma approx_H3 (hk : k ≤ 3) {u : Sobolev k R3} (hu : Solenoidal u) :
    ∃ v : ℕ → H3, (∀ n, Solenoidal (v n)) ∧
      Tendsto (fun n => HartleySpace.toWeight (.polynomial k) (v n)) atTop (𝓝 u) := by
  obtain ⟨r, -, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  exact ⟨fun n => smoothTo (r n) u, fun n => smoothTo_sol hu (hr n),
    (smoothTo_limit hk u).comp (tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall hr⟩)⟩

end

/-! ## The gradient and dissipation -/

lemma gradSq_nonneg (v : H1) : 0 ≤ gradSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gradNorm_nonneg (v : H1) : 0 ≤ gradNorm v :=
  Real.sqrt_nonneg _

lemma gradNorm_sq (v : H1) : gradNorm v ^ 2 = gradSq v :=
  Real.sq_sqrt (gradSq_nonneg v)

lemma gradNorm_smul (c : ℝ) (v : H1) : gradNorm (c • v) = |c| * gradNorm v := by
  unfold gradNorm gradSq
  simp only [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

lemma continuous_gradSq : Continuous gradSq := by
  unfold gradSq
  fun_prop

lemma continuous_gradNorm : Continuous gradNorm := continuous_gradSq.sqrt

lemma diss_nonneg (f : H0) : 0 ≤ diss f := gradSq_nonneg _

lemma norm_H1_sq (v : H1) : ‖v‖ ^ 2 = ‖toH0 v‖ ^ 2 + gradSq v :=
  HartleySpace.norm_up_sq (.polynomial 0) v

lemma gradNorm_le (v : H1) : gradNorm v ≤ ‖v‖ := by
  apply (sq_le_sq₀ (gradNorm_nonneg _) (norm_nonneg _)).mp
  rw [norm_H1_sq v, gradNorm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma liftH1_toH0 (v : H1) : liftH1 (toH0 v) = v :=
  toH0_injective (HartleySpace.realizing_spec (p := fun z : H1 => toH0 z = toH0 v) ⟨v, rfl⟩)

lemma diss_toH0 (v : H1) : diss (toH0 v) = gradSq v := by
  rw [diss, liftH1_toH0]

lemma measurable_liftH1 : Measurable liftH1 := by
  let L : H1 → H0 := toH0
  have h : liftH1 = Function.extend L id (fun _ => 0) := by
    funext f
    by_cases hr : ∃ v, L v = f
    · obtain ⟨v, rfl⟩ := hr
      exact (liftH1_toH0 v).trans (toH0_injective.extend_apply id (fun _ => 0) v).symm
    · rw [Function.extend_apply' _ _ _ hr, liftH1, HartleySpace.realizing, dite_eq_right hr]

  rw [h]
  have e : MeasurableEmbedding L := toH0.continuous.measurableEmbedding toH0_injective
  exact e.measurable_extend measurable_id measurable_const

lemma measurable_diss : Measurable diss :=
  continuous_gradSq.measurable.comp measurable_liftH1

/-! ## Strong trajectories -/

lemma lwp {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    SobolevSolution.LWP (.polynomial 3) ν c (𝕜 := ℝ) 0 :=
  SobolevSolution.lwp ℝ (by decide) hν c

private lemma rhs_eq (ν c t : ℝ) (v : H3) :
    SobolevSolution.rhs (.polynomial 0) ν c 0 t v = rhs ν c v :=
  SobolevSolution.rhs_unforced _ ν c t v

lemma continuous_rhs (ν c : ℝ) :
    Continuous (rhs ν c) := by
  rw [← show SobolevSolution.rhs (.polynomial 0) ν c 0 0 = rhs ν c from funext (rhs_eq ν c 0)]
  exact (SobolevSolution.continuous_rhs _ ν c (SobolevSolution.isDrift_zero (.polynomial 3) ℝ)).comp
    (continuous_const.prodMk continuous_id')

lemma sol_deriv {ν c : ℝ} (hν : 0 < ν)
    {g : H3} {T : ℝ} (hl : T < SobolevSolution.lifespan ν c g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => toH0 (SobolevSolution.solution ν c g s))
      (rhs ν c (SobolevSolution.solution ν c g t)) (Icc 0 T) t := by
  rw [← rhs_eq ν c t]
  have q := lwp hν c
  exact q.hasDerivWithinAt (Weight.polynomial_mono (by decide)) (q.solves hl) ht

lemma sol_right {ν : ℝ} (hν : 0 < ν) {c : ℝ} {f : H3}
    {T t : ℝ} (hl : T < SobolevSolution.lifespan ν c f)
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => toH0 (SobolevSolution.solution ν c f s))
      (rhs ν c (SobolevSolution.solution ν c f t)) (Ioi t) t :=
  (sol_deriv hν hl (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin <|
    mem_of_superset (Ioo_mem_nhdsGT ht.2) (Ioo_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl))

/-! ## Kinetic energy bound -/

lemma kinetic_le {ν s t : ℝ} {D : ℝ → ℝ} (hν : 0 < ν) (ht : s ≤ t)
    (hn : ∀ r, 0 ≤ D r) {v w : H0}
    (h : ‖w‖ ^ 2 + 2 * ν * (∫ r in s..t, D r) ≤ ‖v‖ ^ 2) :
    ‖w‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg ht fun r _ => hn r))).trans h

/-! ## Basic facts about solutions -/

lemma meas_of_weak {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] {u : ℝ → E}
    (hu : ∀ g, ContinuousOn (fun t => ⟪u t, g⟫) (Ici 0)) :
    AEStronglyMeasurable u (volume.restrict (Ici 0)) := by
  borelize E
  let P : E → ℕ → ℝ := fun x n => ⟪x, denseSeq E n⟫
  have pc : Continuous P := continuous_pi fun _ => continuous_id.inner continuous_const
  have ip : Function.Injective P := by
    intro x y h
    have e : (fun z => ⟪x, z⟫) = fun z => ⟪y, z⟫ :=
      (denseRange_denseSeq E).equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id) h
    exact ext_inner_right ℝ (congrFun e)
  have c : ContinuousOn (P ∘ u) (Ici 0) := continuousOn_pi.mpr fun _ => hu _
  exact AEMeasurable.aestronglyMeasurable
    ((pc.measurableEmbedding ip).aemeasurable_comp_iff.mp (c.aemeasurable measurableSet_Ici))

variable {ν : ℝ} {f : H0} {u : ℝ → H0}

namespace EnergySolution

lemma meas (hu : EnergySolution ν f u) : AEStronglyMeasurable u (volume.restrict (Ici 0)) :=
  meas_of_weak hu.weak

lemma bound (hu : EnergySolution ν f u) (t : ℝ) (ht : 0 ≤ t) :
    ‖u t‖ ≤ ‖f‖ := by
  rw [← hu.init]
  exact kinetic_le hu.pos ht (fun _ => diss_nonneg _) (hu.energy.2 t ht)

lemma sol_init (hu : EnergySolution ν f u) : Solenoidal f := hu.init ▸ hu.sol 0 le_rfl

end EnergySolution

lemma sup_rep (φ : H3) : toSup φ =ᵐ[volume] φ :=
  HartleySpace.toLp_ae (by decide) le_top φ

/-! ## Homogeneous Sobolev -/

open Gagliardo

theorem dirichlet_eq {v : H1} (hv : ContDiff ℝ 1 v) : Dirichlet v = gradSq v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := funext (HartleySpace.partialDeriv_apply (w := .polynomial 1)
    (f := v) (v := .polynomial 0) le_rfl i hv)
  rw [mass, e]

theorem dirichlet_h3 (v : H3) : Dirichlet v = gradSq (toH1 v) := by
  have hv : ContDiff ℝ 1 v := HartleySpace.contDiff (k := 1) (by decide) v
  rw [← dirichlet_eq (by rwa [toH1_coe]), toH1_coe]

theorem sobolev : ∃ C > 0, ∀ v : H3, ‖toSix v‖ ≤ C * gradNorm (toH1 v) := by
  obtain ⟨C, Cpos, emb⟩ := embedding
  refine ⟨C, Cpos, (HartleySpace.dense_compact 3).induction ?_ ?_⟩
  · rintro v ⟨hv, hc⟩
    have h1 := hv.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    rw [Lp.norm_def, eLpNorm_congr_ae (HartleySpace.toLp_ae (by decide) (by norm_num) v),
      gradNorm, ← dirichlet_h3 v]
    exact emb h1 hc
  · exact isClosed_le (HartleySpace.toLp 6).continuous.norm
      (continuous_const.mul (continuous_gradNorm.comp toH1.continuous))

end LerayHopf

end

end OAI.MathematicalPhysics.NavierStokes
