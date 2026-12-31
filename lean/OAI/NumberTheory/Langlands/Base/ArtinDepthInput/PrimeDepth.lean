module

public import OAI.NumberTheory.Langlands.SplitMean
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactLaw.DepthAtomic
public import OAI.NumberTheory.Langlands.Base.LegMatch
import OAI.NumberTheory.Langlands.LegPitch
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas

/-!
# The prime-place moment law

Given contact theory, matched crossings, and the intensity formula,
prove the pointwise formula on the whole positive cone of L¹.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Base

open _root_.MeasureTheory TimeGroup ArithmeticIntersections Arith Filter Set
open scoped ENNReal

variable (B : Base) (F : GField) [IsCompactLie F.G]

/-- Inputs at a finite Artin level. -/
structure ArtinDepthInput : Prop where
  law : (B.artin F).ContactLaw
  intensity : (B.artin F).intensity = artinLambda F
  leg : B.HasLegMatch F

namespace ArtinDepthInput

open Langlands

variable {B F} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  [B.R.TotalOnKit] (h : B.ArtinDepthInput F)
  {f : TimeGroup F.G → ℝ}

include h
/-- Single atom lower bound on all positive inputs. -/
lemma pitch_le (p : Nat.Primes) (e : (B.prime p).Eval)
    (hf : InCone (B.artin F).intensity f) (j : ℤ) (g : F.G) :
    ENNReal.ofReal ((B.sector p e F).pitchWeight j g) *
      ENNReal.ofReal (f ((B.sector p e F).pitchPoint j g)) ≤
        (B.artin F).contactDepth e f := by
  let η (v : FinPlace F) := v.primeLambda.restrict {v.pitchPoint j g}
  let ν (e : (B.prime p).Eval) := η (B.sector p e F)
  rw [mul_comm, ← FinPlace.primeLambda_singleton,
    ← lintegral_singleton (fun z => ENNReal.ofReal (f z))]
  apply h.law.le_depth_of_test (B.weight_prime p) (ν := ν) _ _ _ hf e
  · exact fun b _ => ((B.isLocallyConstant_sector p F).comp
      (fun v => coneInt (η v) b)).continuous
  · intro b _
    unfold coneInt
    refine le_trans ?_ (lintegral_mono' (μ := primeMean F p)
      (h.intensity.symm ▸ primeMean_le _) le_rfl)
    rw [← B.lintegral_sector_primeLambda]
    exact lintegral_mono fun _ => lintegral_mono' Measure.restrict_le_self le_rfl
  · intro a ha e'
    obtain ⟨_,_,_,hl,hm⟩ := h.leg
    have low := (hm p e').pitch_lower (h.law.braid hl) rfl (B.p_sector ..) ha j g
    unfold ν η coneInt
    rw [lintegral_singleton, FinPlace.primeLambda_singleton,
      ← ENNReal.ofReal_mul (a.nonneg _)]
    exact low
lemma prime_le (p : Nat.Primes) (e : (B.prime p).Eval)
    (hf : InCone (B.artin F).intensity f) :
    coneInt (B.sector p e F).primeLambda f ≤ (B.artin F).contactDepth e f := by
  rw [coneInt, FinPlace.lintegral_primeLambda]
  simp_rw [← tsum_fintype (L := SummationFilter.unconditional Gal(F.Carrier/ℚ))]
  rw [← ENNReal.tsum_prod]
  refine le_trans ?_ (h.law.tsum_atoms_le e
    (B.sector p e F).pitchEmbedding.injective hf)
  refine ENNReal.tsum_le_tsum (fun ⟨j,g⟩ => ?_)
  have hh := h.pitch_le p e
    (hf.indicator (measurableSet_singleton ((B.sector p e F).pitchPoint j g))) j g
  rw [indicator_of_mem (mem_singleton _)] at hh
  exact hh

lemma prime_mean_le (p : Nat.Primes)
    (hf : InCone (B.artin F).intensity f) :
    coneInt (primeMean F p) f ≤ (B.artin F).depthMean (B.prime p) f := by
  rw [coneInt, ← B.lintegral_sector_primeLambda]
  exact lintegral_mono fun e => h.prime_le p e hf
omit [B.R.Grouping] [B.R.GroupingEval] in
/-- Non-prime-times part has no depth at primes. -/
lemma arch_part_zero (p : Nat.Primes) (e : (B.prime p).Eval)
    (hf : InCone (B.artin F).intensity f) (hs : ∀ z ∉ archSet _, f z = 0) :
    (B.artin F).contactDepth e f = 0 := by
  refine h.law.depth_zero_on_open (B.weight_prime p)
    ((closed_pitch p).isOpen_compl.preimage continuous_fst.toAdd)
    (fun hz => hz ⟨0,by simp⟩) ?_ hf ?_ e
  · intro e'
    obtain ⟨_,_,_,hl,hm⟩ := h.leg
    exact disjoint_left.mpr (fun _ hz hu =>
      hu ((hm p e').support_pitch (h.law.braid hl) hz))
  · intro z hz
    refine hs z (fun harch => hz ?_)
    rintro ⟨j,hj⟩
    exact harch ⟨p,j,hj.symm⟩

omit [B.R.Grouping] [B.R.GroupingEval] in
lemma prime_ignore_arch (p : Nat.Primes) (e : (B.prime p).Eval)
    (hf : InCone (B.artin F).intensity f) :
    (B.artin F).contactDepth e f =
    (B.artin F).contactDepth e ((archSet _)ᶜ.indicator f) := by
  classical
  have ha := measurable_archSet F.G
  have hb := h.law.depth_add e (hf.indicator ha) (hf.indicator ha.compl)
  rwa [indicator_add_compl_eq_piecewise, piecewise_same,
      h.arch_part_zero p e (hf.indicator ha) (fun _ hz => indicator_of_notMem hz _),
      zero_add] at hb
omit [B.R.Grouping] [B.R.GroupingEval] in
lemma prime_sum_le (hf : InCone (B.artin F).intensity f) :
    (∑' p, (B.artin F).depthMean (B.prime p) f) ≤ ∑' p, coneInt (primeMean F p) f := by
  have ha := (measurable_archSet F.G).compl
  have hsum := h.law.sum_mean_le B.coprime_prime B.weight_prime (hf.indicator ha)
  rw [coneInt_indicator ha, h.intensity, restrict_artinLambda_compl, coneInt,
      lintegral_sum_measure] at hsum
  exact le_trans (ENNReal.tsum_le_tsum (fun p =>
    lintegral_mono (fun e => (h.prime_ignore_arch p e hf).le))) hsum

lemma prime_mean (p : Nat.Primes) (hf : InCone (B.artin F).intensity f) :
    (B.artin F).depthMean (B.prime p) f = coneInt (primeMean F p) f := by
  refine le_antisymm ?_ (h.prime_mean_le p hf)
  by_contra! hbad
  have low := fun p => h.prime_mean_le p hf
  have fin := ((ENNReal.tsum_le_tsum low).trans
    (h.law.sum_mean_le B.coprime_prime B.weight_prime hf)).trans_lt hf.finite
  exact (h.prime_sum_le hf).not_gt (ENNReal.tsum_lt_tsum fin.ne low hbad)

/-- Moment formula at every prime-place evaluation. -/
lemma prime_depth (p : Nat.Primes) (e : (B.prime p).Eval)
    (hf : InCone (B.artin F).intensity f) :
    (B.artin F).contactDepth e f = coneInt (B.sector p e F).primeLambda f := by
  refine h.law.depth_eq_of_mean_le (B.weight_prime p) hf ?_
    (fun e => h.prime_le p e hf) ?_ e
  · exact ((B.isLocallyConstant_sector p F).comp
      (fun v => coneInt v.primeLambda f)).continuous
  rw [h.prime_mean p hf, coneInt, ← B.lintegral_sector_primeLambda]
  exact le_rfl

omit [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [B.R.TotalOnKit] in
lemma integrable_prime (hf : Integrable f (B.artin F).intensity) (v : FinPlace F) :
    Integrable f v.primeLambda := by
  have : Nonempty (AbovePrime F v.p) := ⟨⟨v,rfl⟩⟩
  rw [h.intensity] at hf
  exact (integrable_measureAvg _).mp (hf.mono_measure (primeMean_le v.p)) ⟨v,rfl⟩

lemma prime_finite (p : Nat.Primes) : (B.artin F).FiniteDepth (B.prime p) := by
  intro e f hf
  rw [h.prime_depth _ _ (h.law.cone hf)]
  exact InCone.finite ⟨(h.law.cone hf).nonneg, h.integrable_prime (h.law.cone hf).integrable _⟩

lemma budget (hf : InCone (B.artin F).intensity f) :
    coneInt (B.artin F).intensity f =
      coneInt (archMean F) f + ∑' p, (B.artin F).depthMean (B.prime p) f := by
  rw [tsum_congr (fun p => h.prime_mean p hf), h.intensity, coneInt, artinLambda,
      lintegral_add_measure, lintegral_sum_measure]
  rfl

end ArtinDepthInput
end OAI.NumberTheory.Langlands.Base
