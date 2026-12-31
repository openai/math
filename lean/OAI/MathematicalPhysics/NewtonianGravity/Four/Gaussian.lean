module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Experiment
import OAI.MathematicalPhysics.NewtonianGravity.Four.Measure
import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open MeasureTheory ProbabilityTheory

/-- Launch distribution: all position and velocity coordinates are
independent standard Gaussians. -/
@[expose] public noncomputable def gaussianLaunch (N d : ℕ) : Measure (Phase (Fin N) d) :=
  let g := Measure.pi fun _ : Fin N => ProbabilityTheory.stdGaussian (V d)
  g.prod g

public instance (N d : ℕ) : IsProbabilityMeasure (gaussianLaunch N d) := by
  unfold gaussianLaunch
  infer_instance

namespace PosDensity

variable {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
  [MeasurableSpace α] [MeasurableSpace β] {μ ν : Measure α} {μ' ν' : Measure β}

private theorem map (h : PosDensity μ ν Set.univ)
    (e : α ≃ᵐ β) (he : Continuous e.symm) (mp : MeasurePreserving e ν ν') :
    PosDensity (μ.map e) ν' Set.univ := by
  obtain ⟨f, hm, hc, hp, rfl⟩ := h
  refine ⟨fun x => f (e.symm x), hm.comp e.symm.measurable,
    ((continuousOn_univ.mp hc).comp he).continuousOn, fun _ _ => hp _ trivial, ?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← mp.setLIntegral_comp_preimage_emb e.measurableEmbedding]
  simp only [MeasurableEquiv.symm_apply_apply]

private theorem prod [SFinite ν'] (h : PosDensity μ ν Set.univ) (h' : PosDensity μ' ν' Set.univ) :
    PosDensity (μ.prod μ') (ν.prod ν') Set.univ := by
  obtain ⟨f, hm, hc, hp, rfl⟩ := h
  obtain ⟨g, hm', hc', hp', rfl⟩ := h'
  rw [continuousOn_univ] at hc hc'
  refine ⟨fun z => f z.1 * g z.2, (hm.comp measurable_fst).mul (hm'.comp measurable_snd),
    ((hc.comp continuous_fst).mul (hc'.comp continuous_snd)).continuousOn,
    fun _ _ => mul_pos (hp _ trivial) (hp' _ trivial), ?_⟩
  rw [prod_withDensity hm.ennreal_ofReal hm'.ennreal_ofReal]
  exact congrArg _ (funext fun _ => (ENNReal.ofReal_mul (hp _ trivial).le).symm)

private theorem power [SigmaFinite μ] [SigmaFinite ν] (h : PosDensity μ ν Set.univ) (n : ℕ) :
    PosDensity (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ => ν) Set.univ := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
    refine ⟨fun _ => 1, measurable_const, continuousOn_const, fun _ _ => one_pos, ?_⟩
    simp only [ENNReal.ofReal_one]
    exact withDensity_one.symm
  | succ n ih =>
    let i : Fin (n + 1) := 0
    rw [← ((measurePreserving_piFinSuccAbove (fun _ => μ) i).symm _).map_eq]
    exact (h.prod ih).map _
      ((continuous_apply i).prodMk (continuous_pi fun j => continuous_apply (i.succAbove j)))
      ((measurePreserving_piFinSuccAbove (fun _ => ν) i).symm _)

end PosDensity

variable {o : Oracle}

private theorem comp_pdf : Comp o (gaussianPDFReal 0 1) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  effective
  all_goals intro; positivity

private theorem comp_real : Comp o (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  have hp : Comp o (gaussianPDFReal 0 1) := comp_pdf
  unfold gaussianPDF
  effective

private theorem comp_std (d : ℕ) : Comp o (stdGaussian (V d)) := by
  rw [← map_pi_eq_stdGaussian]
  exact (Comp.measure_pi_fin (fun _ => comp_real)).measure_map Comp.comp_toLp

public theorem gaussianLaunch_comp (N d : ℕ) : Comp o (gaussianLaunch N d) := by
  have h : Comp o (Measure.pi fun _ : Fin N => stdGaussian (V d)) :=
    Comp.measure_pi_fin fun _ => comp_std d
  exact h.measure_prod h

private theorem density_real : PosDensity (gaussianReal 0 1) volume Set.univ :=
  ⟨_, measurable_gaussianPDFReal 0 1, (comp_pdf (o := 0)).continuous.continuousOn,
    fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero⟩

private theorem density_std (d : ℕ) : PosDensity (stdGaussian (V d)) volume Set.univ := by
  rw [← map_pi_eq_stdGaussian]
  exact (density_real.power d).map (MeasurableEquiv.toLp 2 _)
    (PiLp.continuous_ofLp _ _) (PiLp.volume_preserving_toLp _)

public theorem gaussianLaunch_density (N d : ℕ) :
    PosDensity (gaussianLaunch N d) volume Set.univ := by
  have h := (density_std d).power N
  exact h.prod h

public theorem Setup.gaussianExperiment {N d : ℕ} {m : Mass (Fin N)} (h : Setup m d) :
    Experiment m (gaussianLaunch N d) :=
  h.experiment ((gaussianLaunch_density N d).mono (Set.subset_univ _)) (gaussianLaunch_comp N d)

public section
namespace Results

variable {N d : ℕ}

/-! ## The Gaussian example -/

@[expose] noncomputable def equalMass (N : ℕ) : Mass (Fin N) :=
  fun _ => 1 / N

lemma equal_experiment (hN : 2 ≤ N) (hd : d = 2 ∨ d = 3) :
    Experiment (equalMass N) (gaussianLaunch N d) := by
  have hn : 0 < N := by omega
  apply Setup.gaussianExperiment
  refine ⟨hN, hd, fun _ => by unfold equalMass; positivity, ?_⟩
  have : (N : ℝ) ≠ 0 := by positivity
  simp [Mass.total, Mass.weight, equalMass, this]

lemma equal_comp (N : ℕ) : Comp 0 (massOracle (equalMass N)) := by
  apply Comp.massOracle_iff.mpr
  apply Comp.pi_iff.mpr
  intro i
  change Comp 0 (1 / N : ℝ)
  effective
  have : 0 < N := Nat.zero_le i.val |>.trans_lt i.isLt
  intro _
  positivity

end Results
end
end OAI.MathematicalPhysics.NewtonianGravity.Four
