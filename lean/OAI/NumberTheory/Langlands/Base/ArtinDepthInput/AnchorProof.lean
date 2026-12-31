module

public import OAI.NumberTheory.Langlands.Base.ArtinDepthInput.PrimeDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealRay
public import OAI.NumberTheory.Langlands.Prelim
import OAI.NumberTheory.Langlands.FiniteOffOne.AnchorDensity
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
import OAI.NumberTheory.Langlands.LFieldConjugations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import all OAI.NumberTheory.Langlands.Base.Compact

/-!
# Existence of anchor at infinity

Paper 2 `fc:O10:infinity`.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith _root_.MeasureTheory Set TimeGroup GField Filter
open scoped ENNReal

variable {B : Base} [IsCompactLie qi.G]
  (h : B.ArtinDepthInput qi)

include h

lemma ArtinDepthInput.anchored [LinesInvertible B.R] :
    B.Anchored B.infinity := by
  obtain ⟨f,c,n,p,i⟩ := (finiteOffOne_archMean qi).exists_pos
  let r := ∫ z, f z ∂archMean qi
  have hr : 0 < r := by
    apply (integral_pos_iff_support_of_nonneg n i).2
    obtain ⟨g,hg⟩ := conjugations_nonempty qi
    refine (archMean_pos ..).2 ⟨g,hg,archLambda_pos _ (isOpen_ne_fun c continuous_const)
      (z := (Multiplicative.ofAdd 1, 1)) ?_ (Or.inl rfl)⟩
    exact (p _ (by
      intro e; exact one_ne_zero (α := ℝ) (congrArg (fun z => z.1.toAdd) e))).ne'
  let b (z) := r⁻¹ * f z
  have bn : 0 ≤ b := fun z => mul_nonneg (by positivity) (n z)
  let a := (archSet _).indicator b
  have ac : InCone (B.artin qi).intensity a := by
    refine ⟨fun z => indicator_nonneg (fun x _ => bn x) z, ?_⟩
    unfold a
    rw [h.intensity, integrable_indicator_iff (measurable_archSet _), IntegrableOn,
      restrict_artinLambda_archSet]
    exact i.const_mul _
  have am : ∫ z, a z ∂(B.artin qi).intensity = 1 := by
    unfold a
    rw [h.intensity, integral_indicator (measurable_archSet _), restrict_artinLambda_archSet]
    unfold b
    rw [integral_const_mul, inv_mul_cancel₀ hr.ne']
  obtain ⟨v,w,e⟩ := h.law.ideal.toIdealLaw.place ac am
  have : ∃ v, B.Anchored v :=
    ⟨v,w,b,continuous_const.mul c,bn,
      fun z hz => mul_pos (by positivity) (p z hz), ac.integrable,am,e⟩
  exact Classical.epsilon_spec this

lemma ArtinDepthInput.compactLaw [B.Regular] [B.R.TotalOnKit]
    (an : B.Anchored B.infinity) : B.CompactLaw := by
  obtain ⟨w,b,_,n,_,i,_,e⟩ := an
  let a := (archSet _).indicator b
  have ac : InCone (B.artin qi).intensity a :=
    ⟨indicator_nonneg (fun z _ => n z),i⟩
  have cp (p) : B.infinity.Coprime (B.prime p) := by
    apply Arith.Place.coprime_of_path
    intro s hs
    refine ⟨_, e s hs, le_antisymm (ENNReal.ofReal_eq_zero.mp ?_)
      ((B.prime p).isBoundedSize_total.nonneg _)⟩
    rw [← h.law.mean_eq (B.weight_prime p)]
    have k (j : (B.prime p).Eval) : (B.artin qi).contactDepth j (s • a) = 0 :=
      h.arch_part_zero p j (ac.smul hs) (by intro z hz; simp [a,hz])
    unfold a at k
    simp [PrimeMotion.depthMean, k]
  constructor
  · rintro (_|p)
    · exact w
    exact B.weight_prime p
  · rintro (_|p) (_|q) ne
    · contradiction
    · exact cp q
    · exact (cp p).symm
    · exact B.coprime_prime (fun e => ne (congrArg some e))

end OAI.NumberTheory.Langlands.Base
