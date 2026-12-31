module

public import OAI.NumberTheory.Langlands.TimeGroup.TintWave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinComparison.ArtinAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.RealizationAggregate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsLieWave.Expansion
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.WeilTest
import OAI.NumberTheory.Langlands.ArchBasic
import OAI.NumberTheory.Langlands.LFieldConjugations

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped ContDiff ComplexConjugate BigOperators
open TimeGroup Multiplicative Price

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]

attribute [local instance 100] LieRing.ofAssociativeRing
private theorem slice {f : TimeGroup G → ℂ} (hf : IsGroupTest f) (g : G) :
    ContDiff ℝ ∞ (fun t => f (ofAdd t,g)) ∧ HasCompactSupport (fun t => f (ofAdd t,g)) := by
  constructor
  · have d : ContDiff ℝ ∞ (fun t => (LieAlg.prodEquiv (Multiplicative ℝ) G).symm
        (LieAlg.equivReal.symm t,0)) :=
      (LieAlg.prodEquiv _ _).symm.toLinearEquiv.toContinuousLinearEquiv.contDiff.comp
        (LieAlg.equivReal.symm.toLinearEquiv.toContinuousLinearEquiv.contDiff.prodMk contDiff_const)
    simpa [Function.comp_def, LieAlg.exp_prod, LieAlg.exp_real, Prod.mk_mul_mk]
      using (hf.smooth (1,g)).comp d
  · refine .of_support_subset_isCompact
      (hf.hasCompactSupport.image (show Continuous (fun z : TimeGroup G => z.1.toAdd) by fun_prop)) ?_
    exact fun t ht => ⟨_, subset_tsupport f ht,rfl⟩

end

public theorem IsLieWave.lambda [AggregateTheory] [ArtinComparison]
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCompactLie Gal(K/ℚ)]
    {S h} {W : LieWave Gal(K/ℚ)}
    (hw : IsLieWave S h W) (hm : MatchesFrob K S h) :
    lambda W.Ω = artinLambda K := by
  obtain ⟨c,hc⟩ := conjugations_nonempty K
  apply intensity_via_tint hw.toIsWaveForm hc
  obtain ⟨φ,hc'⟩ := hc
  intro f hf f0
  have t := (tint_test hf).ofReal
  have cd g : ContDiff ℝ ∞ (tintC f g) := (slice t g).1
  have cs g : HasCompactSupport (tintC f g) := (slice t g).2
  have wt g := IsWeilTest.of_contDiff (cd g) (cs g)
  have md ρ : ContDiff ℝ ∞ (modeTest (tintC f) ρ) := by
    unfold modeTest
    simp only [Finset.expect_eq_sum_div_card]
    apply ContDiff.div_const
    exact ContDiff.sum (fun g _ => contDiff_const.mul (cd g))
  have ms ρ : HasCompactSupport (modeTest (tintC f) ρ) := by
    refine .of_support_subset_isCompact
      (t.hasCompactSupport.image (show Continuous (fun z : TimeGroup Gal(K/ℚ) => z.1.toAdd)
        by fun_prop)) ?_
    intro x hx
    by_contra h
    have z g : tintC f g x = 0 := by
      by_contra n
      exact h ⟨(ofAdd x,g), subset_tsupport _ n, rfl⟩
    exact hx (show modeTest (tintC f) ρ x = 0 by simp [modeTest,z])
  let agg := AggregateTheory.aggregate K
  refine ⟨?_, agg.finite cs, ?_⟩
  · intro g
    obtain ⟨C,_,l⟩ := (wt g).lip
    exact ⟨archIntegrable_of_compact _ (wt g).continuous.measurable (cs g) l,
      archIntegrable_of_compact _ (wt g).continuous.measurable (cs g) l⟩
  have ex : W.L (fun z => tintC f z.2 z.1.toAdd) =
      ∑' ρ : UDual Gal(K/ℚ), (artinExplicit ρ.char).trace (modeTest (tintC f) ρ) :=
    (hw.characters t _ (fun _ _ => rfl) md ms).trans <| tsum_congr fun ρ =>
      ArtinComparison.smooth hw.spectrum hm ρ (md ρ) (ms ρ)
  rw [ex, agg.formula hc' wt (tintC_herm f), Complex.ofReal_re, tintC_one f f0,
    Complex.zero_re, mul_zero, sub_zero]
  apply congrArg (· + _)
  simp [aggArch, archPay, Finset.expect_add_distrib]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
