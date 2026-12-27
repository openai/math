module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Character
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.Audio
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Projected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import Mathlib.Analysis.Meromorphic.Order


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open Abelian BSD.Sonar

variable {I : Type} [Fintype I]

private theorem log_series (V : Voice) (z : ℂ) (hz : 1/2 < z.re) :
    HasSum (fun j => atom q (tones V.D) j * Complex.exp (-z * time q j))
      (logDeriv (fun w => V.D.L (1+w)) z) := by
  have h := V.av.wellTuned_proj V.idem V.proj
  exact (played h).derivative ((band ℚ).carrier h) z hz

theorem zero_of_tones (X : I → Voice) (a : I → ℂ)
    (ht : ∀ v j, ∑ i, a i * tones (X i).D v (j+1) = 0) :
    mix X a = 0 := by
  choose Q hq eq lim using fun i => (X i).marks
  let F (z : ℂ) := ∑ i, a i * Q i z
  have zero (z : ℂ) (hz : 1/2 < z.re) : F z = 0 := by
    have hh (i) : HasSum (fun j => a i * (atom q (tones (X i).D) j *
        Complex.exp (-z * time q j))) (a i * Q i z) := by
      rw [eq i hz]
      exact (log_series (X i) z hz).mul_left _
    refine (hasSum_sum (s := Finset.univ) (fun i _ => hh i)).unique ?_
    convert (hasSum_zero (α := ℂ)) using 1
    funext j
    simp only [atom, ← mul_assoc, ← Finset.sum_mul, ← mul_div_assoc, ← Finset.sum_div]
    simp_rw [fun (i : I) (x : ℂ) => mul_right_comm (a i) (-↑(Real.log (q j.1))) x, ← Finset.sum_mul, ht]
    simp
  have hf : Meromorphic F := by
    refine Meromorphic.fun_sum (fun i _ z => ?_)
    exact analyticAt_const.meromorphicAt.mul (hq i z)
  have hg : meromorphicOrderAt F 1 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [Complex.continuous_re.continuousWithinAt.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)/2 < (1:ℂ).re))] with z hz
    exact zero z hz
  funext z
  have hz : meromorphicOrderAt F z = ⊤ := by
    by_contra h
    exact hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ _) (mem_univ _) h hg
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finsetSum Finset.univ (fun i _ => (lim i z).const_mul (a i)))
    tendsto_const_nhds ?_
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz] with w (hw : F w = 0)
  simp_rw [mul_left_comm _ (w-z), ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ hw

open Trace BSD BSD.Common Polynomial

private def factor (v : FPlace ℚ) (V : Rho (GalAbs ℚ)) : Polynomial ℂ :=
  (frobPoly true V.ρ v).reverse.comp (C (v.q : ℂ) * X)

private theorem frob_additive (v : FPlace ℚ) (j : ℕ) :
    SplitStatistic (fun V => jet (factor v V) j) where
  iso e := by
    obtain ⟨e⟩ := e
    rw [factor, factor, frobPoly_equiv true e v]
  prod V W := by
    have ne (V : Rho (GalAbs ℚ)) : (factor v V).reverse ≠ 0 := by
      have one : (factor v V).eval 0 = 1 := by
        rw [factor, eval_comp, eval_mul, eval_X, mul_zero,
          ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
        exact frobPoly_monic true V.ρ v
      intro h
      rw [reverse_eq_zero.mp h, eval_zero] at one
      exact zero_ne_one one
    have mul : factor v (V.prod W) = factor v V * factor v W := by
      unfold factor
      rw [frobPoly_prod true V.ρ W.ρ, reverse_mul_of_domain, mul_comp]
    simp only [jet, reciprocalRoots, mul, reverse_mul_of_domain,
      roots_mul (mul_ne_zero (ne V) (ne W)), Multiset.map_add, Multiset.sum_add]

private theorem simultaneous (X : I → Voice) (v : FinitePrime ℚ) :
    HasFeatures X ∧
    ∀ a, (pairing X a a).re = 0 → ∀ j, ∑ i, a i * tones (X i).D v j = 0 := by
  obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
  obtain ⟨ℓ,hℓ⟩ := exists_ne v.p
  let := padicComplex ℓ
  obtain ⟨V,hv,hm,he⟩ := Moment.realize _ _ _
    (fun i => (X i).av) (fun i => (X i).idem) (fun i => (X i).proj) ℓ
  obtain ⟨feat,rad⟩ := features_of_semisimple X V hv hm
  refine ⟨feat, fun a ha j => ?_⟩
  change ∑ i, a i * jet ((X i).D v.toPrime) j = 0
  simp_rw [fun i => he i v hℓ]
  exact rad a ha _ (frob_additive v j)

theorem features (X : I → Voice) : HasFeatures X :=
  (simultaneous X (FPlace.equivPrime (⟨2, Nat.prime_two⟩ : Nat.Primes))).1

theorem radical_tones_aux (X : I → Voice) (a : I → ℂ) (ha : (pairing X a a).re = 0)
    (v : FinitePrime ℚ) (j : ℕ) : ∑ i, a i * tones (X i).D v j = 0 :=
  (simultaneous X v).2 a ha j

theorem radical (X : I → Voice) (a : I → ℂ) (ha : (pairing X a a).re = 0) :
    mix X a = 0 := zero_of_tones X a (fun _ _ => radical_tones_aux X a ha _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
