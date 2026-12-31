module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairSparse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResidualConsequences
public import OAI.NumberTheory.Langlands.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique
import OAI.NumberTheory.Langlands.Beta
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelMode
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment

/-!
# Spectral data: compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate



open ProbabilityTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Spectral data (M,r,pair,η,probability kernel). -/
structure SpectralData (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (k : Kernel ℝ G) : Prop where
  sparse : IsSparse S
  prob (p) : IsProbabilityMeasure (h p)
  pair (ρ) : IsSpectralPair S (poleCoeff ρ) (traceCoeff h ρ)
    (modeMeasure S h ρ) (modeResidual S h ρ)
  law : HasFullLaw S h k

variable [IsTopologicalGroup G] [BorelSpace G]
  {S T : Set Nat.Primes} {h : Nat.Primes → Measure G} {k : Kernel ℝ G}

theorem IsSpectrum.spectralData (hs : IsSpectrum S h) : ∃ k, SpectralData S h k :=
  hs.fullLaw.imp fun _ hw => ⟨hs.sparse,hs.prob,hs.pair,hw⟩

namespace SpectralData

open MeasureTheory.Langlands

open Complex Set

/-- Enlarge the omissions keeping the very same full kernel, in particular the
prime-power probabilities and all coefficients. Atomic measures stay the same. -/
theorem enlarge (h₁ : SpectralData S h k) (sub : S ⊆ T) (st : IsSparse T) :
    SpectralData T h k ∧ modeMeasure T h = modeMeasure S h := by
  have := h₁.prob
  have := h₁.law.prob

  let d (X) := weightedCoeff T (traceCoeff h X) - weightedCoeff S (traceCoeff h X)
  have hp (X) : IsSpectralPair T (poleCoeff X) (traceCoeff h X)
      (modeMeasure S h X) (modeResidual S h X + coeffSeries (d X)) :=
    (h₁.pair X).change_fast (fastWeights_of_cosparse
      (fun _ _ => norm_traceCoeff_le ..) (fun _ _ => norm_traceCoeff_le ..)
      st sub Subset.rfl (fun _ _ => rfl))
  refine ⟨⟨st,h₁.prob, fun X => (hp X).canonical, ?_⟩,
    funext fun X => (hp X).eq_spectralMeasure.symm⟩
  refine { h₁.law with variation := ?_, atPrime := fun m hm => h₁.law.atPrime m (fun h => hm (sub h)) }
  intro X t
  let b (x) := charMoment (k x) X
  let P := primeMeasure (T \ S)
  have : IsFiniteMeasure P := (st.mono sdiff_subset).finite_primeMeasure
  let f (t : ℝ) (x : ℝ) := exp (-I * t * x) * b x
  have rate := h₁.law.toHasResidualLaw.rate h₁.sparse X
  have hi (t) : Integrable (f t) P := by
    apply Integrable.of_bound (show Measurable (f t) from Measurable.mul
      (by fun_prop) rate.measurable).aestronglyMeasurable 1
    filter_upwards with x
    simpa [f, norm_exp] using rate.bound x
  have cs (u) : coeffSeries (d X) u = ∫ x, -(2 * (f u x).re) ∂P := by
    have hi' : Integrable (fun x => -(2 * (f u x).re)) P := ((hi u).re.const_mul _).neg
    rw [integral_primeMeasure hi']
    refine Eq.trans ?_ (tsum_subtype {m | m.1 ∈ T \ S}
      (fun m => primeWeight m • -(2 * (f u (primeTime m)).re))).symm

    apply tsum_congr
    intro m
    by_cases hS : m.1 ∈ S
    · simp [d, weightedCoeff, hS, sub hS]
    by_cases hT : m.1 ∈ T
    · simp only [d, weightedCoeff, Pi.sub_apply]
      rw [mul_right_comm (-I) _ (u : ℂ)]
      simp [hT, hS, f, b, h₁.law.atPrime m hS, traceCoeff]
      ring
    · simp [d, weightedCoeff, hT, hS]
  have ht : betaMeasure T = betaMeasure S + P := by
    unfold betaMeasure P
    rw [add_assoc, ← primeMeasure_union disjoint_sdiff_self_right, union_sdiff_cancel sub]
  let g (x : ℝ) := (exp (-I * t * x) - 1) * b x
  have e : g = fun x => f t x - f 0 x := funext fun x => by simp [g, f, sub_mul]
  have ig : Integrable g P := e ▸ (hi t).sub (hi 0)
  have ie : ∫ x, g x ∂P = (∫ x, f t x ∂P) - (∫ x, f 0 x ∂P) := by
    rw [e, integral_sub (hi t) (hi 0)]
  have hr : modeResidual T h X = _ := (hp X).eq_spectralResidual.symm
  rw [hr, Pi.add_apply, Pi.add_apply, h₁.law.variation X t, cs, cs, ht,
    integral_add_measure (rate.integrable t) ig, ie]
  have ir (u) : (∫ x, (f u x).re ∂P) = (∫ x, f u x ∂P).re := integral_re (hi u)
  simp only [integral_neg, integral_const_mul, ir, add_re, sub_re]
  ring

variable {J : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [MeasurableSpace J] [BorelSpace J]
  {h' : Nat.Primes → Measure J} {k' : Kernel ℝ J}

omit [IsTopologicalGroup G] [IsTopologicalGroup J] in
/-- A single mode: uniqueness from retained data. For the η-density, uniqueness
even among general compatible bounded densities follows by HasBetaVariation.unique. -/
theorem determined (h₁ : SpectralData S h k) (h₂ : SpectralData S h' k')
    (X : UDual G) (Y : UDual J) (pole : poleCoeff X = poleCoeff Y)
    (hc : ∀ m, m.1 ∉ S → traceCoeff h X m = traceCoeff h' Y m) :
    modeMeasure S h X = modeMeasure S h' Y ∧ modeResidual S h X = modeResidual S h' Y ∧
    (∀ᵐ x ∂betaMeasure S, charMoment (k x) X = charMoment (k' x) Y) ∧
    ∀ m, charMoment (k (primeTime m)) X = charMoment (k' (primeTime m)) Y := by
  have e : weightedCoeff S (traceCoeff h' Y) - weightedCoeff S (traceCoeff h X) = 0 := by
    rw [sub_eq_zero]
    funext m
    by_cases hm : m.1 ∈ S
    · simp [weightedCoeff, hm]
    · rw [weightedCoeff, weightedCoeff, hc m hm]
  have hp := h₁.pair X
  rw [pole] at hp
  obtain ⟨eM,er⟩ := hp.unique_of_fast (h₂.pair Y) (by rw [e]; intro n; simp)
  rw [e, show coeffSeries 0 = 0 by ext; simp [coeffSeries], add_zero] at er
  have a := h₁.law.toHasResidualLaw.rate h₁.sparse X
  rw [er] at a
  have ae := a.unique (h₂.law.toHasResidualLaw.rate h₂.sparse Y)
  refine ⟨eM,er,ae,fun m => ?_⟩
  by_cases hm : m.1 ∈ S
  · have hh : betaMeasure S {primeTime m} ≠ 0 := by
      rw [betaMeasure_singleton, primeMeasure_primeTime_of_mem hm]
      exact (ENNReal.ofReal_pos.mpr (primeWeight_pos _)).ne'
    by_contra ne
    apply hh
    exact measure_mono_null (singleton_subset_iff.mpr ne) ae
  · rw [h₁.law.atPrime m hm, h₂.law.atPrime m hm]
    exact hc m hm

theorem prime_unique [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : Kernel ℝ G} (h₁ : SpectralData S h k) (h₂ : SpectralData S h l) (m) :
    k (primeTime m) = l (primeTime m) :=
  letI := h₁.law.prob
  letI := h₂.law.prob
  (h₁.law.central _).ext (h₂.law.central _) fun X =>
    (h₁.determined h₂ X X rfl (fun _ _ => rfl)).2.2.2 m

variable [CompactSpace G] [CompactSpace J] (q : G →ₜ* J) (hq : Surjective q)

omit [CompactSpace G] [CompactSpace J] [IsTopologicalGroup G] [IsTopologicalGroup J] in
theorem project_moment (Y : UDual J) (μ : Measure G) :
    charMoment (μ.map q) Y = charMoment μ (Y.comp q hq) := by
  rw [charMoment, charMoment, UDual.dim_comp, integral_map]
  · simp_rw [UDual.char_comp]
  · exact q.continuous.measurable.aemeasurable
  · exact Y.urep.continuous_char.aestronglyMeasurable

theorem project_pole (Y : UDual J) :
    poleCoeff (Y.comp q hq) = poleCoeff Y := by
  have e := project_moment q hq Y (haarProb G)
  rw [(haarProb_preserving q hq).map_eq, charMoment_haarProb, charMoment_haarProb] at e
  exact_mod_cast e.symm

omit [CompactSpace G] [CompactSpace J] in
private theorem push_pow (μ : Measure G) (n : ℕ) :
    mapOrZero (· ^ n) (μ.map q) = (mapOrZero (· ^ n) μ).map q := by
  rw [mapOrZero_eq_map (by fun_prop), mapOrZero_eq_map (by fun_prop), Measure.map_map, Measure.map_map]
  · simp only [Function.comp_def, map_pow]
  all_goals fun_prop

omit [CompactSpace G] [CompactSpace J] in
theorem project_trace (h : Nat.Primes → Measure G) (Y : UDual J) :
    traceCoeff (fun p => (h p).map q) Y = traceCoeff h (Y.comp q hq) := by
  funext m
  rw [traceCoeff, push_pow, project_moment q hq]
  rfl

theorem project_modes (Y : UDual J) :
    modeMeasure S (fun p => (h p).map q) Y = modeMeasure S h (Y.comp q hq) ∧
    modeResidual S (fun p => (h p).map q) Y = modeResidual S h (Y.comp q hq) := by
  rw [modeMeasure, modeMeasure, modeResidual, modeResidual, project_pole, project_trace q hq]
  exact ⟨rfl,rfl⟩

include hq in
theorem project (h₁ : SpectralData S h k) :
    SpectralData S (fun p => (h p).map q) (k.map q) := by
  have hm : Measurable q := q.continuous.measurable
  have := h₁.prob
  have := h₁.law.prob
  refine ⟨h₁.sparse, fun _ => (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,
    fun Y => ?_, ⟨⟨⟨fun x => ?_⟩,fun x a => ?_,fun Y t => ?_⟩,fun m mh => ?_⟩⟩
  · rw [(project_modes q hq Y).1, (project_modes q hq Y).2, ← project_pole q hq, project_trace q hq]
    exact h₁.pair _
  · rw [Kernel.map_apply _ hm]
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  · obtain ⟨a,rfl⟩ := hq a
    rw [Kernel.map_apply _ hm, mapOrZero_eq_map (by fun_prop), Measure.map_map, ← show (q ∘ fun g => a*g*a⁻¹) =
      ((fun g => q a * g * (q a)⁻¹) ∘ q) by ext; simp, ← Measure.map_map,
      (mapOrZero_eq_self_iff.mp (h₁.law.central x a)).2]
    all_goals fun_prop
  · simp_rw [(project_modes q hq Y).2, Kernel.map_apply k hm, project_moment q hq Y]
    exact h₁.law.variation ..
  · rw [Kernel.map_apply _ hm, h₁.law.atPrime m mh, push_pow]

end SpectralData
end OAI.NumberTheory.Langlands.ArithmeticIntersections
