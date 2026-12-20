module
public import OAI.NumberTheory.BSD.C11.Tag.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Tag laws on sums

In particular, the calibration law at a singleton suffices on an i.i.d.
word. Only pairwise independence is needed since the moments in the
tag law have degree at most two.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory

namespace OAI.NumberTheory.BSD.C11.TagLaw
open G

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {a : ι → ℝ} {f : ι → Ω → Tag}
variable (h : ∀ i, TagLaw (a i) μ (f i))
variable (hi : Pairwise fun i j => IndepFun (f i) (f j) μ)

public theorem memLp {b : ℝ} {g : Ω → Tag} (k : TagLaw b μ g) : MemLp g 2 μ :=
  memLp_prod_iff.mpr ⟨k.memLg, k.memLp_T id⟩

public theorem mean {b : ℝ} {g : Ω → Tag} (k : TagLaw b μ g) : ∫ x, g x ∂μ = 0 := by
  change ∫ x, ((g x).g,(g x).T) ∂μ = _
  rw [integral_pair k.integrable_g k.integrable_T, k.mean_g, k.mean_T]
  rfl

private abbrev CL := Tag →L[ℝ] ℝ

include h hi in
private theorem additivity (p q : CL) :
    rawMean μ (fun x => p (∑ i, f i x) * q (∑ i, f i x)) =
      ∑ i, rawMean μ (fun x => p (f i x) * q (f i x)) := by
  simp only [map_sum, Finset.sum_mul_sum, RawMean.sum]
  refine Finset.sum_congr rfl fun i ii => Finset.sum_eq_single_of_mem i ii fun j _ hji => ?_
  have h' := (hi (Ne.symm hji)).comp p.continuous.measurable q.continuous.measurable
  have hp := p.comp_memLp' (h i).memLp
  have hq := q.comp_memLp' (h j).memLp
  change rawMean μ ((p ∘ f i) * (q ∘ f j)) = 0
  rw [raw_eq (hp.integrable_mul hq), h'.integral_mul_eq_mul_integral
    hp.aestronglyMeasurable hq.aestronglyMeasurable]
  simp only [Function.comp_apply]
  rw [p.integral_comp_comm ((h i).memLp.integrable (by norm_num)), (h i).mean, map_zero,
    zero_mul]

private def aEntry (i j : Fin 2) : CL := (entry i j).comp (ContinuousLinearMap.snd ..)

private theorem det_expand (t : Tag) :
    t.T.det = aEntry 0 0 t * aEntry 1 1 t - aEntry 0 1 t * aEntry 1 0 t := by
  rw [Herm.det_eq, Matrix.det_fin_two]
  rfl

include h hi in
private theorem det_zero : ∫ x, (∑ i, f i x).T.det ∂μ = 0 := by
  have hs : MemLp (fun x => ∑ i, f i x) 2 μ :=
    memLp_finsetSum (f := f) (μ := μ) Finset.univ (fun i _ => (h i).memLp)
  have he (i j) := (aEntry i j).comp_memLp' hs
  simp_rw [det_expand]
  rw [← raw_eq]
  · rw [RawMean.sub, additivity h hi, additivity h hi, ← Finset.sum_sub_distrib]
    simp_rw [← RawMean.sub, ← det_expand]
    exact Finset.sum_eq_zero fun i _ => (h i).raw_det
  · exact ((he 0 0).integrable_mul (he 1 1)).sub ((he 0 1).integrable_mul (he 1 0))

include h hi in
public theorem sum : TagLaw (∑ i, a i) μ (fun x => ∑ i, f i x) := by
  have hs : MemLp (fun x => ∑ i, f i x) 2 μ :=
    memLp_finsetSum (f := f) (μ := μ) Finset.univ (fun i _ => (h i).memLp)
  refine ⟨?_, (memLp_prod_iff.mp hs).1, ?_, ?_, ?_, det_zero h hi, ?_⟩
  · exact Finset.measurable_fun_sum _ fun i _ => (h i).measurable
  · choose s hf ha using fun i => (h i).T_fin
    refine ⟨_, (Set.Finite.pi' hf).image (fun t => ∑ i, t i), ?_⟩
    filter_upwards [ae_all_iff.mpr ha] with x hx
    exact ⟨_, hx, Prod.snd_sum.symm⟩
  · simp_rw [Tag.g, Prod.fst_sum]
    rw [integral_finsetSum _ (fun i _ => (h i).integrable_g)]
    exact Finset.sum_eq_zero fun i _ => (h i).mean_g
  · simp_rw [Tag.T, Prod.snd_sum]
    rw [integral_finsetSum _ (fun i _ => (h i).integrable_T)]
    exact Finset.sum_eq_zero fun i _ => (h i).mean_T
  · intro u w
    let p : CL := (quad u).comp (ContinuousLinearMap.fst ..)
    let q : CL := (quad w).comp (ContinuousLinearMap.snd ..)
    change ∫ x, p (∑ i, f i x) * q (∑ i, f i x) ∂μ = _
    rw [← raw_eq]
    · rw [additivity h hi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (h i).raw_cross u w
    · exact (p.comp_memLp' hs).integrable_mul (q.comp_memLp' hs)

public theorem sum_const {b : ℝ}
    (h : ∀ i, TagLaw b μ (f i)) (hi : Pairwise fun i j => IndepFun (f i) (f j) μ) :
    TagLaw (b * Fintype.card ι) μ (fun x => ∑ i, f i x) := by
  simpa [mul_comm] using sum h hi

public theorem add {x y : Ω → Tag} {b c : ℝ}
    (hx : TagLaw b μ x) (hy : TagLaw c μ y) (hi : IndepFun x y μ) :
    TagLaw (b + c) μ (fun z => x z + y z) := by
  let a (i : Bool) := if i then b else c
  let f (i : Bool) := if i then x else y
  have h (i) : TagLaw (a i) μ (f i) := by
    cases i
    · exact hy
    · exact hx
  have hh : Pairwise fun i j => IndepFun (f i) (f j) μ := by
    rintro (_|_) (_|_) hne
    · contradiction
    · exact hi.symm
    · exact hi
    · contradiction
  simpa [Fintype.sum_bool, f, a] using sum h hh

end OAI.NumberTheory.BSD.C11.TagLaw
