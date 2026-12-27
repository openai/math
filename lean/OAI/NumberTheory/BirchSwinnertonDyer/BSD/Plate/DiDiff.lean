module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Gateaux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Parameter integrals and divided difference of analytic functions. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter
open scoped Topology

namespace BSD.Plate

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

open MeasureTheory

section interval

variable (a b : ℝ)

local instance : CompactSpace ↥(uIcc a b) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private abbrev clamp : ℝ → uIcc a b :=
  Set.projIcc _ _ ((min_le_left _ _).trans (le_max_left _ _))

omit [NormedSpace ℂ F] in
private lemma clamped (f : C(uIcc a b, F)) :
    IntervalIntegrable (fun t => f (clamp a b t)) volume a b :=
  (f.continuous.comp continuous_projIcc).intervalIntegrable _ _

private def lineInt : C(uIcc a b, F) →L[ℂ] F :=
  let L : C(uIcc a b, F) →ₗ[ℂ] F := {
    toFun f := ∫ t in a..b, f (clamp a b t)
    map_add' f g := intervalIntegral.integral_add (clamped a b f) (clamped a b g)
    map_smul' z f := intervalIntegral.integral_smul z (fun t => f (clamp a b t)) }
  L.mkContinuous |b-a| fun f => (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => f (clamp a b t)) (fun _ _ => f.norm_coe_le_norm _)).trans_eq (mul_comm _ _)

/-- Integral of a continuous family of analytic functions is analytic.
Assumptions hold on some neighborhood of each point along the interval. -/
theorem analyticAt_intervalIntegral [FiniteDimensional ℂ E] [CompleteSpace F]
    {f : E → ℝ → F} {x : E}
    (hf : ∀ t ∈ uIcc a b, ∀ᶠ p in 𝓝 (x,t), ContinuousAt (fun p => f p.1 p.2) p ∧
      DifferentiableAt ℂ (fun y => f y p.2) p.1) :
    AnalyticAt ℂ (fun y => ∫ t in a..b, f y t) x := by
  let g (p : E × uIcc a b) := f p.1 p.2
  have hc (p : E × uIcc a b) : ContinuousAt (fun p => (p.1,p.2.val)) p := by fun_prop
  obtain ⟨k,hk,he⟩ := analyticAt_curry (x := x) (f := g) fun t =>
    ((hc (x,t)).eventually (hf _ t.property)).mono fun p hp =>
      ⟨hp.1.comp (f := fun p : E × uIcc a b => (p.1,p.2.val)) (hc p), hp.2⟩
  apply (((lineInt a b).analyticAt _).comp hk).congr
  filter_upwards [he] with y hy
  show (∫ t in a..b, k y (clamp a b t)) = _
  apply intervalIntegral.integral_congr
  intro t ht
  simpa only [clamp, Set.projIcc_of_mem _ ht] using hy (clamp a b t)

end interval

/-- Divided difference in several variables via straight segment. -/
def diDiff (f : E → F) (y z : E) : E →L[ℂ] F :=
  ∫ t in (0:ℝ)..1, fderiv ℂ f (z + t • (y-z))

variable [CompleteSpace F] {f : E → F} {x y z : E}

theorem diDiff_sub (hf : ∀ t ∈ uIcc (0:ℝ) 1, AnalyticAt ℂ f (z + t • (y-z))) :
    f y - f z = diDiff f y z (y-z) := by
  let g (t : ℝ) := z + t • (y-z)
  have hc : ContinuousOn (fun t => fderiv ℂ f (g t)) (uIcc 0 1) :=
    fun t ht => ((hf t ht).fderiv.continuousAt.comp (f := g)
      (show ContinuousAt g t by unfold g; fun_prop)).continuousWithinAt
  let ev := ContinuousLinearMap.apply ℂ F (y-z)
  have hd (t) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (f ∘ g) (ev (fderiv ℂ f (g t))) t := by
    have hg : HasDerivAt g (y-z) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y-z)).const_add z
    exact HasFDerivAt.comp_hasDerivAt t
      ((hf t ht).differentiableAt.hasFDerivAt.restrictScalars ℝ) hg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ev.continuous.comp_continuousOn hc).intervalIntegrable
  rw [ev.intervalIntegral_comp_comm hc.intervalIntegrable] at h
  simpa [g,ev,diDiff] using h.symm

theorem analyticAt_diDiff [FiniteDimensional ℂ E]
    (hf : ∀ t ∈ uIcc (0:ℝ) 1, AnalyticAt ℂ f (z + t • (y-z))) :
    AnalyticAt ℂ (fun p : E × E => diDiff f p.1 p.2) (y,z) := by
  let a (p : (E × E) × ℝ) := p.1.2 + p.2 • (p.1.1 - p.1.2)
  have ha : Continuous a := by unfold a; fun_prop
  apply analyticAt_intervalIntegral 0 1
    (f := fun p t => fderiv ℂ f (a (p,t)))
  intro t ht
  filter_upwards [(ha.tendsto ((y,z),t)).eventually (hf t ht).eventually_analyticAt] with p hp
  let b (q : E × E) := a (q,p.2)
  have hb : DifferentiableAt ℂ b p.1 := by
    have h : b = fun q => q.2 + (algebraMap ℝ ℂ p.2) • (q.1 - q.2) := rfl
    rw [h]
    fun_prop
  exact ⟨hp.fderiv.continuousAt.comp (f := a) ha.continuousAt,
    hp.fderiv.differentiableAt.comp (f := b) p.1 hb⟩

@[simp] theorem diDiff_diag (f : E → F) (x : E) : diDiff f x x = fderiv ℂ f x := by
  simp [diDiff]

theorem eventually_diDiff (hf : AnalyticAt ℂ f x) :
    ∀ᶠ p : E × E in 𝓝 (x,x), f p.1 - f p.2 = diDiff f p.1 p.2 (p.1 - p.2) := by
  let a (p : (E × E) × ℝ) := p.1.2 + p.2 • (p.1.1 - p.1.2)
  have ha : Continuous a := by unfold a; fun_prop
  have hs : {(x,x)} ×ˢ uIcc 0 1 ⊆ a ⁻¹' {z | AnalyticAt ℂ f z} := by
    rintro ⟨p,t⟩ ⟨hp,-⟩
    change p = (x,x) at hp
    subst p
    simpa [a]
  obtain ⟨U,V,ho,-,hx,hV,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    ((isOpen_analyticAt ℂ f).preimage ha) hs
  filter_upwards [ho.mem_nhds (hx rfl)] with p hp
  exact diDiff_sub fun t ht => @h (p,t) ⟨hp,hV ht⟩

/-- Analytic divided difference near the diagonal. -/
theorem analytic_diDiff [FiniteDimensional ℂ E] (hf : AnalyticAt ℂ f x) :
    ∃ g : E × E → (E →L[ℂ] F), AnalyticAt ℂ g (x,x) ∧
      ∀ᶠ p in 𝓝 (x,x), f p.1 - f p.2 = g p (p.1 - p.2) :=
  ⟨_, analyticAt_diDiff (fun _ _ => by simpa), eventually_diDiff hf⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
