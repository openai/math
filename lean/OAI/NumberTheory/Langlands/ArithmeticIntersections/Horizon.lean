module

public import OAI.NumberTheory.Langlands.ArtinLaw
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev

import OAI.NumberTheory.Langlands.PNT.Rational
import OAI.NumberTheory.Langlands.PNT.Vague
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import Mathlib.MeasureTheory.Integral.Prod

/-! Chebotarev gives Artin horizon laws. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands
open PNT TimeGroup

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem haarPoint (g : G) : (haarProb G).real {g} = (Fintype.card G : ℝ)⁻¹ := by
  have eqp (x y : G) : (haarProb G).real {x} = (haarProb G).real {y} := by
    have h : (fun z => (y * x⁻¹) * z) ⁻¹' {y} = {x} := by
      ext z
      simp [mul_assoc, inv_mul_eq_iff_eq_mul]
    rw [← h, measureReal_def, measure_preimage_mul]
    rfl
  apply eq_inv_of_mul_eq_one_right
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    Finset.sum_congr rfl (fun x _ => eqp g x), sum_measureReal_singleton]
  simp

theorem horizon_discrete (ν : Nat.Primes → Measure G) [∀ p, IsFiniteMeasure (ν p)]
    (h : ∀ g : G, HasPrimeLaw .std primes (fun p => (ν p).real {g}) (Fintype.card G : ℝ)⁻¹) :
    HorizonLaw ν := by
  intro f hf hc
  let k (g : G) (t : ℝ) := f (Multiplicative.ofAdd t, g)
  have hck (g) : HasCompactSupport (k g) :=
    hc.comp_isClosedEmbedding
      (Function.LeftInverse.isClosedEmbedding (f := fun x : TimeGroup G => Multiplicative.toAdd x.1)
        (fun _ => rfl) continuous_fst
        ((show Continuous (Multiplicative.ofAdd : ℝ → _) from continuous_id).prodMk continuous_const))
  unfold kappa
  rw [integral_prod_symm _ (hf.integrable_of_hasCompactSupport hc),
      integral_fintype Integrable.of_finite]
  let F (g) (y : ℝ) (p) := deltaPrime p * k g (logPrime p - y) * (ν p).real {g}
  have hlim (g) : Tendsto (fun y => ∑' p, F g y p) atTop
      (𝓝 ((haarProb G).real {g} • ∫ t, k g t)) := by
    rw [haarPoint, smul_eq_mul, mul_comm]
    exact (h g).vague_nonneg (fun _ => measureReal_nonneg)
      (hf.comp (continuous_id.prodMk continuous_const)) (hck g)
  refine (tendsto_finsetSum _ (fun g _ => hlim g)).congr ?_
  intro y
  have hs (g) : Summable (F g y) := by
    obtain ⟨b,hb⟩ := (hck g).bddAbove
    apply summable_of_hasFiniteSupport
    refine (primes.finite_window (bddAbove_Iic (a := b + y))).subset fun p hp => ?_
    have hne : k g (logPrime p - y) ≠ 0 := fun he => hp (by simp [F, he])
    exact sub_le_iff_le_add.mp (hb (subset_closure hne))
  rw [← Summable.tsum_finsetSum (fun g _ => hs g)]
  refine tsum_congr fun p => ?_
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by simp [F, k]; ring

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

lemma frobProb (p : Nat.Primes) : IsProbabilityMeasure (frobLaw K p) := by
  have : Nonempty (AbovePrime K p) := by
    by_contra! hem
    simpa using FinPlace.sum_weight_abovePrime K p
  constructor
  rw [frobLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, Nat.card_eq_fintype_card]
  simp
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

lemma frobPoint (g : Gal(K/ℚ)) (v : FinPlace ℚ) :
    (frobLaw K v.p).real {g} = elementWeight g v := by
  classical
  let H (w : FinPlace K) := if w.arFrob ℚ = g then (1 : ℝ) else 0
  have sum (h : FinPlace K → ℝ) :
      ∑ w ∈ FinPlace.placesOver K v.p, h w = ∑ w : AbovePrime K v.p, h w :=
    Finset.sum_subtype _ (by simp) _
  have card : ((FinPlace.placesOver K v.p).card : ℝ) = Nat.card (AbovePrime K v.p) := by
    simpa [Nat.card_eq_fintype_card] using sum (fun _ => 1)
  rw [elementWeight, FinPlace.over_rat, sum H, card, measureReal_def, frobLaw, Measure.smul_apply,
    Measure.finsetSum_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_inv_mul, ENNReal.toReal_sum (by intros; finiteness)]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  by_cases hw : w.val.arFrob ℚ = g <;> simp [H, hw]

public theorem horizonFrob [Chebotarev] {s : Set Nat.Primes} (hs : sᶜ.Finite) :
    HorizonLaw (s.indicator (frobLaw K)) := by
  have hp := frobProb (K := K)
  have hi (p) : IsFiniteMeasure (s.indicator (frobLaw K) p) := by
    by_cases he : p ∈ s
    · rw [Set.indicator_of_mem he]; infer_instance
    · rw [Set.indicator_of_notMem he]; infer_instance
  refine horizon_discrete _ fun g => HasPrimeLaw.of_rat ?_
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  refine Chebotarev.standard.model (s := hs.toFinset) (g := g) ⟨fun _ => measureReal_nonneg, ?_, ?_⟩
  · intro v
    by_cases hv : v.p ∈ s
    · rw [Set.indicator_of_mem hv, frobPoint]
      apply elementWeight_le_one
    · simp [hv]
  · intro v _ _ h
    rw [Set.indicator_of_mem (by simpa using h), frobPoint]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
