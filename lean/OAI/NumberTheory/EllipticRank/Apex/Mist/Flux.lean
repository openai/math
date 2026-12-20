module
public import OAI.NumberTheory.EllipticRank.Apex.Mist.Halo
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Tilt
public import OAI.NumberTheory.RankCircuits.DeskTheory.Marginal

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

open Filter Topology

namespace Mist

open Momentum MeasureTheory
open scoped ENNReal

variable (a) (k : Sector ι) (b : Band)

local notation "μ" => Λ (Space ι)
local notation "R" => Frame.slab (frame a) b

/-- Flux by polar measure. -/
lemma through :
    (frame a).moment (R ∩ mom ι ⁻¹' k.cone) = b.ell * k.mass := by
  let f := (Ioo b.a b.b).indicator ENNReal.ofReal
  let γ := (∫⁻ r, ENNReal.ofReal ((r^2)⁻¹) * f r).toReal
  have slice (U : Set (Slope ι)) (m : MeasurableSet U) :
      (frame a).moment (R ∩ (Wind.slope ∘ mom ι) ⁻¹' U) =
        γ * (angular ι).real U := by
    let g := U.indicator (fun _ => (1:ℝ≥0∞))
    let V : Set (Space ι) := R ∩ (Wind.slope ∘ mom ι) ⁻¹' U
    have mV : MeasurableSet V := ((frame a).slab_cell b).isOpen.measurableSet.inter
      (m.preimage (measurable_slope.comp (mom ι).continuous.measurable))
    change (∫ p in V, mom ι p none ∂μ) = _
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun p => mom ι p none) ((ae_restrict_mem mV).mono
      fun p hp => (b.pos.trans hp.1.1).le) (by fun_prop),← lintegral_indicator mV]
    have fun_eq :
        V.indicator (fun p => ENNReal.ofReal (mom ι p none)) =
        fun p => f (mom ι p none) * g (slope (mom ι p)) := by
      ext p
      rw [show V = (fun p => mom ι p none) ⁻¹' Ioo b.a b.b ∩
        (Wind.slope ∘ mom ι) ⁻¹' U by rfl]
      simp only [indicator,mem_inter_iff,mem_preimage,Function.comp_apply,g,f]
      split_ifs with h <;> simp_all only [mul_one,mul_zero] <;> aesop
    rw [fun_eq,lambda_mul (f := f) (g := g) (Measurable.indicator (by fun_prop) measurableSet_Ioo)
      (fun r hr => indicator_of_notMem (fun h : r ∈ Ioo b.a b.b => (b.pos.trans h.1).not_ge hr) _)
      (by unfold g; fun_prop), ENNReal.toReal_mul]
    unfold g
    rw [lintegral_indicator m,setLIntegral_const,one_mul]
    rfl
  have e : b.ell = γ := by
    simpa [Frame.moment_slab] using slice _ MeasurableSet.univ
  have eq : R ∩ mom ι ⁻¹' k.cone = R ∩ (Wind.slope ∘ mom ι) ⁻¹' (k : Set (Slope ι)) := by
    ext p
    rw [mem_inter_iff,mem_inter_iff,mem_preimage]
    exact and_congr_right fun hp => Sector.cone_iff (b.pos.trans hp.1)
  rw [eq,e]
  exact slice _ k.compact.measurableSet

/-- Inflated flux by dominated convergence `d → 0+`. -/
lemma through_limit :
    Tendsto (fun d => (frame a).moment (R ∩ halo k d))
      (𝓝[>] (0:ℝ)) (𝓝 (b.ell*k.mass)) := by
  let f (p : (frame a).M) := mom ι p none
  have mf : Measurable f := by change Measurable (fun p : Space ι => mom ι p none); fun_prop
  have repr (U : Set (frame a).M) (m : MeasurableSet U) :
      (frame a).moment (R ∩ U) = ∫ p in R, U.indicator f p ∂Λ (frame a).M := by
    rw [integral_indicator m,Measure.restrict_restrict m,inter_comm U]
    rfl
  have mh (d : ℝ) : MeasurableSet (halo k d) :=
    isOpen_interior.measurableSet.preimage
      (measurable_const.add (mom ι).continuous.measurable)
  rw [← through a k b]
  simp_rw [fun d => repr _ (mh d)]
  rw [repr _ (k.cone_closed.measurableSet.preimage (mom ι).continuous.measurable)]
  have top : Λ (frame a).M R ≠ ⊤ := by
    rw [Frame.measure_slab]; exact ENNReal.ofReal_ne_top
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => b.b)
    (Eventually.of_forall fun d => (mf.indicator (mh d)).aestronglyMeasurable)
    (Eventually.of_forall fun d => ?_)
    (integrableOn_const top)
    (Eventually.of_forall fun p => tendsto_const_nhds.congr'
      ((halo_settles k p).mono fun d e => ?_))
  · refine (ae_restrict_mem ((frame a).slab_cell b).isOpen.measurableSet).mono
      fun p hp => ?_
    rw [Real.norm_eq_abs]
    by_cases hm : p ∈ halo k d
    · rw [Set.indicator_of_mem hm]
      rw [abs_of_pos (show 0 < f p from b.pos.trans hp.1)]
      exact hp.2.le
    · rw [Set.indicator_of_notMem hm, abs_zero]
      exact b.pos'.le
  · simp only [indicator]
    exact if_congr e.symm rfl rfl

end Mist
end OAI.NumberTheory.EllipticRank.Apex
