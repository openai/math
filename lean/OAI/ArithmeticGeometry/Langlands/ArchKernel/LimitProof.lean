module

public import OAI.ArithmeticGeometry.Langlands.ArchKernel.Angular
public import OAI.ArithmeticGeometry.Langlands.ArchKernel.Limit
public import OAI.NumberTheory.Langlands.ArchBasic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The cutoff limit given the radial kernel identity
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ArchKernel

open NumberTheory.Langlands

open Set _root_.MeasureTheory LocalWeil Filter
open scoped ContDiff Topology ComplexConjugate

/-- Target expression for the radial density. -/
def radialKernel (s : Multiset ℂ) (x : ℝ) : ℂ :=
  (s.map (fun μ => archKernel (1/2+μ) x)).sum

lemma radialKernel_add (s t : Multiset ℂ) (x : ℝ) :
    radialKernel (s+t) x = radialKernel s x + radialKernel t x := by
  simp [radialKernel]

private lemma archKernel_one (x : ℝ) : archKernel 1 x = archDensity 1 x := by
  simp [archKernel, archDensity]

variable {h : ℝ → ℂ}


private lemma integral_kernel (s : Multiset ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) :
    let f := fun x => radialKernel s x * h x - archDensity 1 x * (s.card : ℂ) * h 0
    IntegrableOn f (Ioi 0) ∧
    (∫ x in Ioi 0, f x) = archHalf s h + (s.card : ℂ) * digammaℝ 1 * h 0 := by
  obtain ⟨C, hC⟩ := hh.lipschitzWith_of_hasCompactSupport hc (by simp)
  induction s using Multiset.induction with
  | empty => simp [radialKernel, archHalf]
  | @cons μ s ih =>
    have hi := archIntegrable_of_compact (C := C) μ hh.continuous.measurable hc
      (fun x => by simpa [dist_eq_norm] using hC.dist_le_mul x 0)
    rw [show (fun x => radialKernel (μ ::ₘ s) x * h x -
        archDensity 1 x * ((μ ::ₘ s).card : ℂ) * h 0) =
        (fun x => archIntegrand μ h x +
          (radialKernel s x * h x - archDensity 1 x * (s.card : ℂ) * h 0)) by
      ext x : 1
      simp [radialKernel, archIntegrand_eq, archKernel_one]
      ring]
    refine ⟨Integrable.add hi ih.1, ?_⟩
    dsimp only
    rw [integral_add hi ih.1, ih.2,
      show archHalf (μ ::ₘ s) h = archDist μ h + archHalf s h by simp [archHalf],
      archDist, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring

private lemma tendsto_Ioi {f : ℝ → ℂ} (hi : IntegrableOn f (Ioi 0)) :
    Tendsto (fun δ => ∫ x in Ioi δ, f x) (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, f x)) := by
  have : Tendsto (fun δ => ∫ x in Ioi 0, (Ioi δ).indicator f x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi 0, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.integrable.norm ?_
    · exact Eventually.of_forall fun δ => hi.integrable.aestronglyMeasurable.indicator measurableSet_Ioi
    · exact Eventually.of_forall fun δ => ae_of_all _ fun x => norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with δ hδ
      exact (indicator_of_mem (show x ∈ Ioi δ from hδ) _).symm
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi (le_of_lt hδ))]

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

lemma positiveLimit_of_radial {f : LocalWeil K → ℂ} {s : Multiset ℂ}
    (hf : Continuous f) (hc : (s.card : ℂ) = absDegree K * f 1)
    (hr : ∀ x : ℝ, 0 < x → radialValue f x = radialKernel s x) :
    PositiveLimit f s := by
  intro h hh hs
  obtain ⟨hi, he⟩ := integral_kernel s hh hs
  have ht := (tendsto_Ioi hi).sub_const ((s.card : ℂ) * digammaℝ 1 * h 0)
  rw [he, add_sub_cancel_right] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hj := (integrableOn_archLaw K hδ hh.continuous hs hf).mono_set
    (show clock K ⁻¹' Ioi δ ⊆ _ from fun w hw =>
      lt_of_lt_of_le (show δ < clock K w from hw) (le_abs_self _))
  change _ = (∫ w in clock K ⁻¹' Ioi δ, h (clock K w) * f w ∂archLaw K) - _
  have hi₂ : IntegrableOn (fun x => (archDensity 1 x : ℂ) * (s.card : ℂ) * h 0) (Ioi δ) :=
    (((integrable_archDensity_Ioi zero_lt_one hδ).integrable.ofReal).mul_const _).mul_const _
  rw [integral_cut measurableSet_Ioi f h hj, show (∫ x in Ioi δ, radialValue f x * h x) =
      ∫ x in Ioi δ, radialKernel s x * h x - archDensity 1 x * (s.card : ℂ) * h 0 +
        archDensity 1 x * (s.card : ℂ) * h 0 by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [hr x (lt_trans hδ hx), sub_add_cancel],
    integral_add (hi.mono_set (Ioi_subset_Ioi (le_of_lt hδ))) hi₂, ← hc,
    integral_mul_const, integral_mul_const, integral_complex_ofReal, normConst]
  ring

lemma PositiveLimit.full (hr : conj (digammaℝ 1) = digammaℝ 1)
    {f : LocalWeil K → ℂ} {s : Multiset ℂ}
    (hp : PositiveLimit f s) (hc : Continuous f) (hf : ∀ w, f w⁻¹ = conj (f w)) :
    FullLimit f s := by
  intro h hh hs
  have hn := hp (fun x => conj (h (-x)))
    (Complex.conjCLE.contDiff.comp (hh.comp (by fun_prop)))
    ((hs.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero (starRingEnd ℂ)))
  apply ((hp h hh hs).add ((Complex.continuous_conj.tendsto _).comp hn)).congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  let p := {w | δ < (ntime K w).toAdd}
  let n := Inv.inv ⁻¹' p
  have he : {w | δ < |(ntime K w).toAdd|} = p ∪ n := by
    ext; simp [p, n, lt_abs]
  have hd : Disjoint p n := by
    rw [disjoint_left]
    simp only [p, n, mem_preimage, mem_ofPred_eq, map_inv, toAdd_inv]
    exact fun w h h' => by linarith
  have hm : MeasurableSet n :=
    measurable_inv (measurableSet_lt measurable_const (continuous_clock K).measurable)
  have hi : IntegrableOn (fun w => h (ntime K w).toAdd * f w) (p ∪ n) (archLaw K) := by
    rw [← he]; exact integrableOn_archLaw K hδ hh.continuous hs hc
  have h1 : conj (f 1) = f 1 := by simpa using (hf 1).symm
  have hn' : conj (∫ w in p, conj (h (-(ntime K w).toAdd)) * f w ∂archLaw K) =
      ∫ w in n, h (ntime K w).toAdd * f w ∂archLaw K := by
    rw [← integral_conj, ← (Measure.measurePreserving_inv (archLaw K)).setIntegral_preimage_emb
      (Homeomorph.inv _).measurableEmbedding]
    simp [hf, n]
  rw [he, setIntegral_union hd hm (hi.mono_set subset_union_left) (hi.mono_set subset_union_right),
      Function.comp_apply, map_sub, hn']
  have hdg : conj (normConst δ) = normConst δ := by simp [normConst, hr]
  simp only [map_mul, Complex.conj_natCast, h1, hdg, neg_zero, starRingEnd_self_apply]
  ring

end OAI.ArithmeticGeometry.Langlands.ArchKernel
