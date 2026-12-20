module

public import OAI.NumberTheory.BSD.C10.Variation.SamplerCalc
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.NumberTheory.BSD.C10.Stage.Sample

public section
noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.BSD.C10.Sampler

open MeasureTheory

private theorem boxHasD (μ : Sampler ℝ) (hs : μ.supp = Icc 0 1)
    (hm : ∀ f : ℝ → ℝ, Continuous f → μ.mean f = ∫ x in (0:ℝ)..1, f x) :
    μ.HasD 1 ((dirac 1).mean - (dirac 0).mean) where
  bound := by
    refine ⟨2, by norm_num, fun r f _ hf => ?_⟩
    rw [hs] at hf
    rw [LinearMap.sub_apply, dirac_mean, dirac_mean, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf 1 (by simp)) (hf 0 (by simp)))
  deriv {f} hf := by
    have he (t : ℝ) : μ.mean (fun x => f (x + t • 1)) =
        ∫ x in (0+t)..(1+t), f x := by
      rw [hm _ (by fun_prop)]
      simp
    simp_rw [he]
    have h := intervalIntegral.integral_hasFDerivAt (hf.intervalIntegrable (0+0) (1+0))
      (hf.stronglyMeasurableAtFilter ..) (hf.stronglyMeasurableAtFilter ..)
      hf.continuousAt hf.continuousAt
    simpa using! h.comp_hasDerivAt (f := fun t => (0+t, 1+t)) 0
      (((hasDerivAt_id' _).const_add 0).prodMk ((hasDerivAt_id' _).const_add 1))

section Dilations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Dilation about zero by a real scalar. -/
@[expose]
def dilate (μ : Sampler X) (c : ℝ) : Sampler X :=
  μ.push (fun x => c • x)

theorem dilate_supp (μ : Sampler X) (c : ℝ) :
    (μ.dilate c).supp = (fun x => c • x) '' μ.supp := rfl

theorem dilate_mean (μ : Sampler X) (c : ℝ) (f : X → ℝ) :
    (μ.dilate c).mean f = μ.mean (fun x => f (c • x)) := rfl

theorem HasD.dilate {μ : Sampler X} {v : X} {T : SFunc X}
    (h : μ.HasD v T) {c : ℝ} (hc : c ≠ 0) :
    (μ.dilate c).HasD v (c⁻¹ • (T.push (fun x => c • x))) := by
  have h' : (μ.dilate c).HasD (c • v) (T.push (fun x => c • x)) :=
    h.push (by fun_prop) fun x t => by rw [smul_add, smul_comm c t]
  simpa only [inv_smul_smul₀ hc] using h'.smul c⁻¹

theorem Derivable.dilate {μ : Sampler X} {v : X}
    (h : μ.Derivable v) {c : ℝ} (hc : c ≠ 0) :
    (μ.dilate c).Derivable v := (h.hasD.dilate hc).derivable

theorem Derivable.dilate_D {μ : Sampler X} {v : X}
    (h : μ.Derivable v) {c : ℝ} (hc : c ≠ 0)
    {f : X → ℝ} (hf : ContinuousOn f (μ.dilate c).supp) :
    (μ.dilate c).D v f = c⁻¹ * μ.D v (fun x => f (c • x)) :=
  (h.hasD.dilate hc).eq_on hf

theorem eventually_dilate_supp (μ : Sampler X) {s : Set X} (hs : s ∈ 𝓝 0) :
    ∀ᶠ c : ℝ in 𝓝 0, (μ.dilate c).supp ⊆ s := by
  have h : ∀ᶠ c : ℝ in 𝓝 0, ∀ x ∈ μ.supp, c • x ∈ s := by
    refine μ.compact.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous (fun p : ℝ × X => p.1 • p.2) := by fun_prop
    exact hc.tendsto ((0:ℝ),x) (show s ∈ 𝓝 ((0:ℝ) • x) by simpa)
  filter_upwards [h] with c hc
  rw [dilate_supp]
  exact image_subset_iff.mpr hc

theorem tendsto_dilate_mean (μ : Sampler X) {f : X → ℝ} (hf : ContinuousAt f 0) :
    Tendsto (fun c : ℝ => (μ.dilate c).mean f) (𝓝 0) (𝓝 (f 0)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r,hr,hr'⟩ := exists_between hε
  have h : ∀ᶠ x in 𝓝 0, |f x - f 0| < r := Metric.tendsto_nhds.1 hf.tendsto r hr
  filter_upwards [μ.eventually_dilate_supp h] with c hc
  rw [Real.dist_eq, ← (μ.dilate c).mean_const (f 0), ← SFunc.sub]
  exact lt_of_le_of_lt ((μ.dilate c).abs_mean_le
    (fun x hx => (show |f x - f 0| < r from hc hx).le)) hr'

theorem shrink (μ : Sampler X) {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ ν : Sampler X, ν.supp ⊆ s ∧ ∀ v, μ.Derivable v → ν.Derivable v := by
  have he : Tendsto (x + ·) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (x + ·) := by fun_prop
    simpa using hc.tendsto 0
  obtain ⟨c,hc,h⟩ := ((show ∀ᶠ c : ℝ in 𝓝[≠] 0, c ≠ 0 from self_mem_nhdsWithin).and
    ((μ.eventually_dilate_supp (he hs)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)))).exists
  refine ⟨(μ.dilate c).push (x + ·), image_subset_iff.2 h,
    fun v hv => (hv.dilate hc).push _ (fun _ _ => (add_assoc ..).symm)⟩

end Dilations


private abbrev unitSample : Sample where
  pts := unitInterval
  law := volume

private def box : Sampler ℝ where
  supp := Icc 0 1
  compact := isCompact_Icc
  mean := SFunc.push unitSample.mean (fun x => x.val)
  range_bound {_ a b} h :=
    ⟨(unitSample.mean_const a).symm.trans_le (unitSample.mean_mono_bound (b-a)
        (fun x => (h x.val x.property).1)
        (fun x => sub_le_sub_right (h x.val x.property).2 _)),
      (unitSample.mean_mono_bound (b-a)
        (fun x => (h x.val x.property).2)
        (fun x => sub_le_sub_left (h x.val x.property).1 _)).trans_eq (unitSample.mean_const b)⟩

private theorem box_mean (f : ℝ → ℝ) (hf : Continuous f) :
    box.mean f = ∫ x in (0:ℝ)..1, f x := by
  change unitSample.mean (fun x => f x.val) = _
  rw [unitSample.mean_eq_cont (hf.comp' continuous_subtype_val),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype measurableSet_Icc f

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Average over the segment from zero to v. -/
def seg (v : X) : Sampler X :=
  box.push (fun t => t • v)

theorem seg_supp (v : X) : (seg v).supp = (fun t : ℝ => t • v) '' Icc 0 1 := by rfl

theorem seg_hasD (v : X) : (seg v).HasD v ((dirac v).mean - (dirac 0).mean) := by
  have he : ((dirac (1:ℝ)).mean - (dirac 0).mean).push (fun t => t • v) =
      (dirac v).mean - (dirac 0).mean := by
    exact LinearMap.ext fun f => by simp [SFunc.push_apply]
  rw [← he]
  exact (boxHasD box rfl box_mean).push (by fun_prop) fun x t => by simp [add_smul]

theorem seg_derivable (v : X) : (seg v).Derivable v :=
  (seg_hasD v).derivable

theorem seg_D (v : X) {f : X → ℝ} (hf : Continuous f) :
    (seg v).D v f = f v - f 0 :=
  (seg_hasD v).eq hf

/-- Samplers derivable along any requested finite family of directions. -/
theorem exists_derivable_finset (d : Finset X) :
    ∃ μ : Sampler X, ∀ v ∈ d, μ.Derivable v := by
  classical
  induction d using Finset.induction_on with
  | empty => exact ⟨dirac 0, by simp⟩
  | @insert v d _ ih =>
    obtain ⟨μ, hμ⟩ := ih
    refine ⟨(seg v).conv μ, fun w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact (seg_derivable w).conv_left μ
    · exact (hμ w hw).conv_right _

/-- Samplers derivable along all directions in finite dimensions, supported
in an arbitrarily small neighborhood. -/
theorem exists_derivable [FiniteDimensional ℝ X] {x : X} {s : Set X}
    (hs : s ∈ 𝓝 x) :
    ∃ μ : Sampler X, μ.supp ⊆ s ∧ ∀ v, μ.Derivable v := by
  classical
  let b := Module.finBasis ℝ X
  obtain ⟨μ, hμ⟩ := exists_derivable_finset (Finset.univ.image b)
  obtain ⟨ν, hν, h⟩ := μ.shrink hs
  refine ⟨ν, hν, fun v => h v ?_⟩
  rw [← b.sum_repr v]
  exact derivable_sum fun i hi => (hμ (b i) (Finset.mem_image_of_mem _ hi)).smul _

end OAI.NumberTheory.BSD.C10.Sampler
