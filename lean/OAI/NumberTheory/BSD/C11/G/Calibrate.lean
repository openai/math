module
public import OAI.NumberTheory.BSD.C11.G.Balanced
public import OAI.NumberTheory.BSD.C11.Tag.Sum
import Mathlib.Probability.Independence.Integration

/-! # The penalty polynomial on words -/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open MeasureTheory ProbabilityTheory Filter Topology

private def h (i j : Fin 2) : Tag →L[ℝ] ℝ :=
  (TagLaw.entry i j).comp (ContinuousLinearMap.fst ..)

private lemma penalty (β : ℝ) (t : Tag) :
    Plane.penalty β t.g = h 0 0 t * h 1 1 t - β * (h 0 1 t * h 0 1 t) := by
  rw [Plane.penalty, sq]; rfl

variable {J : Type*} [Fintype J] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {a : ℝ} {ν : Measure Tag} [IsFiniteMeasure ν] (k : TagLaw a ν id)
variable {t : J → Ω → Tag}
variable (hm : ∀ j, MeasurePreserving (t j) μ ν) (hi : Pairwise fun i j => IndepFun (t i) (t j) μ)


-- As TagLaw.additivity
private lemma second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsFiniteMeasure ν] (k : MemLp id 2 ν) (km : ∫ z, id z ∂ν = 0)
    {t : J → Ω → E} (hm : ∀ j, MeasurePreserving (t j) μ ν)
    (hi : Pairwise fun i j => IndepFun (t i) (t j) μ)
    (p q : E →L[ℝ] ℝ) :
    (∫ x, p (∑ j, t j x) * q (∑ j, t j x) ∂μ) =
    Fintype.card J * ∫ z, p z * q z ∂ν := by
  have ht (j) : MemLp (t j) 2 μ := k.comp_measurePreserving (hm j)
  have he i j : Integrable (fun x => p (t i x) * q (t j x)) μ :=
    (p.comp_memLp' (ht i)).integrable_mul (q.comp_memLp' (ht j))
  have trans {f : E → ℝ} (hf : Continuous f) (i) :
      (∫ x, f (t i x) ∂μ) = ∫ z, f z ∂ν := by
    rw [← (hm i).map_eq, integral_map (hm i).measurable.aemeasurable hf.aestronglyMeasurable]
  simp only [map_sum, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => he i j)),
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i ii => ?_
  rw [integral_finsetSum _ (fun j _ => he i j), Finset.sum_eq_single_of_mem i ii]
  · exact trans (p.continuous.mul q.continuous) i
  · intro j _ hji
    have hp := (hi (Ne.symm hji)).comp p.continuous.measurable q.continuous.measurable
    refine (hp.integral_mul_eq_mul_integral (p.comp_memLp' (ht i)).aestronglyMeasurable
      (q.comp_memLp' (ht j)).aestronglyMeasurable).trans ?_
    have av : (∫ x, p (t i x) ∂μ) = 0 := (trans p.continuous i).trans <| by
      change (∫ z, p (id z) ∂ν) = _
      rw [p.integral_comp_comm (k.integrable (by norm_num)), km, map_zero]
    simp only [Function.comp_apply, av, zero_mul]

include k hm hi
public lemma tendsto_penalty_word {I : Type*} {u : Filter I} {K : I → Type*} [∀ i, Fintype (K i)]
    {p : ∀ i, K i → ℝ} {v : ∀ i, K i → Tag}
    (hv : ∀ f g : Tag →L[ℝ] ℝ,
      Tendsto (fun i => ∑ j, p i j * (f (v i j) * g (v i j))) u (𝓝 (∫ z, f z * g z ∂ν)))
    (β : ℝ) :
    Tendsto (fun i => Fintype.card J * ∑ j, p i j * Plane.penalty β (v i j).g) u
      (𝓝 (∫ x, Plane.penalty β (∑ j, t j x).g ∂μ)) := by
  have sr : MemLp (fun x => ∑ j, t j x) 2 μ :=
    memLp_finsetSum (f := t) (μ := μ) Finset.univ fun j _ => (show MemLp (t j) 2 μ from k.memLp.comp_measurePreserving (hm j))
  have q i j := (h i j).comp_memLp' sr
  simp_rw [penalty]
  rw [integral_sub, integral_const_mul, second k.memLp k.mean hm hi, second k.memLp k.mean hm hi]
  · refine ((tendsto_const_nhds.mul (hv _ _)).sub
      ((tendsto_const_nhds.mul (hv _ _)).const_mul β)).congr (fun i => ?_)
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · exact (q _ _).integrable_mul (q _ _)
  · exact ((q _ _).integrable_mul (q _ _)).const_mul _

end OAI.NumberTheory.BSD.C11.G
