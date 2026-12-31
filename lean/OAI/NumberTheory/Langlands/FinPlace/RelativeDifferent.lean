module

public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.LocalDifferent
public import Mathlib.RingTheory.DedekindDomain.Different
import OAI.NumberTheory.Langlands.PlaceFamily.TensorNorm
import OAI.NumberTheory.Langlands.PlacesTensor
import OAI.NumberTheory.Langlands.LocalNorm
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox
import OAI.NumberTheory.Langlands.FinPlace.Multiplicity

/-!
# Relative different and its local exponents

Membership of x in the global codifferent is equivalent to membership
in every local codifferent: trace splits as the sum of local traces,
and one may approximate a single component in the product by global
integers. Strong approximation identifies the exponents.
-/

public section

open NumberField FractionalIdeal
open scoped nonZeroDivisors OAI.NumberTheory.Langlands.Place.CompAlgebra

namespace OAI.NumberTheory.Langlands.FinPlace

variable {L : Type} (K : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

private lemma dual_iff (x : L) :
    x ∈ (differentIdeal (𝓞 K) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)⁻¹ ↔
      ∀ y : 𝓞 L, ∀ v : FinPlace K,
        algebraMap K v.Comp (Algebra.trace K L (x * y)) ∈ integers v.Comp := by
  rw [coeIdeal_differentIdeal _ K, inv_inv, mem_dual (by simp)]
  simp only [mem_one_iff, Algebra.traceForm_apply, RingHom.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, integral_iff (K := K)]

private lemma above_iff (x : L) (v : FinPlace K) :
    (∀ y : 𝓞 L, algebraMap K v.Comp (Algebra.trace K L (x * y)) ∈ integers v.Comp) ↔
    ∀ w : v.Above L, ↑(-(diffExp v.Comp w.1.Comp : ℤ)) ≤ ord _ (algebraMap L w.1.Comp x) := by
  classical
  simp_rw [← trace_dual_iff, (v.placeFamily L).map_trace, map_mul]
  let T (w : v.Above L) (z : integers w.1.Comp) :=
    Algebra.trace v.Comp w.1.Comp (algebraMap L w.1.Comp x * z)
  have hc (w : v.Above L) : Continuous (T w) :=
    (continuous_trace _ _).comp (continuous_const.mul continuous_subtype_val)
  constructor
  · intro h w z hz
    have H (y : Π w : v.Above L, integers w.1.Comp) :
        ∑ w, T w (y w) ∈ integers v.Comp :=
      (denseRange_pi_int _ Subtype.val_injective).induction_on y
        ((integers.isClosed _).preimage (continuous_finsetSum _ fun w _ =>
          (hc w).comp (continuous_apply w))) h
    specialize H (Pi.single w ⟨z, hz⟩)
    rw [Finset.sum_eq_single w, Pi.single_eq_same] at H
    · exact H
    · intro u _ hu
      rw [Pi.single_eq_of_ne hu]
      simp [T]
    · simp
  · intro h y
    exact sum_mem fun w _ => h w _ (algebraMap (𝓞 L) (integers w.1.Comp) y).property

lemma mem_rel_codifferent (x : L) :
    x ∈ (differentIdeal (𝓞 K) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)⁻¹ ↔
      ∀ w : FinPlace L, ↑(-(diffExp (w.restrict (algebraMap K L)).Comp w.Comp : ℤ)) ≤
        ord _ (algebraMap L w.Comp x) := by
  rw [dual_iff, forall_comm]
  simp_rw [above_iff]
  constructor
  · intro h w
    exact h _ ⟨w, rfl⟩
  · rintro h v ⟨w, hw⟩
    subst v
    exact h w

lemma multiplicity_rel_different (w : FinPlace L) :
    multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 L)) =
      diffExp (w.restrict (algebraMap K L)).Comp w.Comp :=
  ord_bounds_unique _ _
    (fun x => (mem_inverse_iff differentIdeal_ne_bot x).symm.trans (mem_rel_codifferent K x)) w

end OAI.NumberTheory.Langlands.FinPlace
