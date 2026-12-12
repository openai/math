module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Tangent
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Reduction inequality from the product formula

For every residue homomorphism, product formula yields a cold price dominating
a cold price on the residue field along that homomorphism, on integral
tensors. In fact, we don't need the archimedean estimate here -- only
the existence of a thermal sample.

See the paper at `r:residue`. For this application we state the bound on
**globally** integral tensors, which suffices here. The general residue
price construction in `Price.Tangent` also works with local integral
lifts.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open NumberField OAI.NumberTheory.Transcendence Arith Tensor

variable {A K F : Type} [Field A] [Field K] [NumberField K] [Field F]

public theorem ProductFormulaAt.exists_reduction {H : ColdPrice A} {i : K →+* A} (h : H.ProductFormulaAt i)
    (ρ : 𝓞 K →+* F) (hρ : Function.Surjective ρ) :
    ∃ J : ColdPrice F, ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K),
      J.val L (ρ ∘ T) ≤ H.val L (fun x => i (T x)) := by
  have hmax := RingHom.ker_isMaximal_of_surjective ρ hρ
  let v : FinPlace K :=
    ⟨RingHom.ker ρ, hmax.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hmax (RingOfIntegers.not_isField K)⟩
  obtain ⟨P⟩ := h.sample_nonempty zero_lt_one v
  let j := i.comp (algebraMap (𝓞 K) K)
  have hj r : P.av (j r) = v.abv r := (P.av_map r).trans (Real.rpow_one _)
  have hi r : P.av (j r) ≤ 1 := (hj r).trans_le (v.abv_le_one r)
  have hv r : P.av (j r) < 1 ↔ ρ r = 0 := by
    rw [hj, v.abv_lt_one_iff]; rfl
  obtain ⟨J,hJ⟩ := P.price.exists_residue j ρ hρ hi hv
  exact ⟨J, fun L T => (hJ L T).trans (P.upper L (fun _ => hi _))⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
