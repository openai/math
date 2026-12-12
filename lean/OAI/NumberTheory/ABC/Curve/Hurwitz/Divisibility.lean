module

public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.LocalProperties.Basic

/-!
# A divisibility test on a regular curve

We isolate a small bit of ideal theory needed to bound the poles in the
dual lattice. In a noetherian domain with principal cotangent spaces
at maximal ideals, localization at each such ideal makes divisibility
total. We package this to test `p ∣ x` on a curve using its opposite
quotient ideal. It suffices that all `s` with `x ∣ s * p` vanish on `p`.

This formulation avoids globally choosing uniformizers. Locally we use
Nakayama and standard DVR theory from
`Mathlib.RingTheory.DiscreteValuationRing.TFAE`.
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz.Local

open IsLocalRing

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]

lemma isValuationRing [IsLocalRing A] {z : A}
    (hz : maximalIdeal A = Ideal.span {z} ⊔ maximalIdeal A ^ 2) :
    ValuationRing A := by
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 2 5).mpr
  refine ⟨z, le_antisymm ?_ (le_sup_left.trans hz.ge)⟩
  rw [pow_two] at hz
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (maximalIdeal_le_jacobson _) hz.le

/-- If `x ∣ s * p` only for `s` vanishing along `p`, then `p ∣ x`. -/
public theorem dvd_of_colon
    (hA : ∀ m : Ideal A, m.IsMaximal → ∃ z ∈ m, m = Ideal.span {z} ⊔ m ^ 2)
    (p x : A) (h : ∀ s : A, x ∣ s * p → ∃ n : ℕ, p ∣ s ^ n) :
    p ∣ x := by
  apply Ideal.mem_span_singleton.mp
  refine Ideal.mem_of_localization_maximal fun m hm => ?_
  let B := Localization.AtPrime m
  let f := algebraMap A B
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  change f p ∣ f x
  have : ValuationRing B := by
    obtain ⟨z, -, hz⟩ := hA m hm
    apply isValuationRing (z := f z)
    simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_pow,
      IsLocalization.AtPrime.map_eq_maximalIdeal] using congrArg (Ideal.map (algebraMap A B)) hz
  rcases ValuationRing.dvd_total (f p) (f x) with d | d
  · exact d
  have hmem : f p ∈ Ideal.map f (Ideal.span {x}) := by
    rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  obtain ⟨s, hs, hs'⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl B _ p).mp hmem
  obtain ⟨n, hn⟩ := h s (Ideal.mem_span_singleton.mp hs')
  exact (map_dvd f hn).trans (IsLocalization.map_units B
    (⟨_, m.primeCompl.pow_mem hs n⟩ : m.primeCompl)).dvd

end OAI.NumberTheory.ABC.Curve.Hurwitz.Local
