module

public import OAI.NumberTheory.Langlands.CoefficientComparison
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Fixed field of uncountable algebraically closed field over countable subfield
-/

public section

namespace OAI.FieldTheory.Langlands

open NumberTheory.Langlands

open Cardinal Polynomial

variable {K L : Type} [Field K] [Field L] [Countable K] [Algebra K L]
  [IsAlgClosed L]

theorem countable_of_isAlgebraic (F E : Type) [Field F] [Countable F]
    [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] : Countable E :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max F E).trans
    (max_le mk_le_aleph0 le_rfl))

omit [Countable K] in
private theorem fixed_image {R : Type} [CommRing R] [Nontrivial R] [Countable R] [Algebra K R]
    (hL : ℵ₀ < #L) (x : L) (hx : ∀ e : L ≃ₐ[K] L, e x = x)
    (σ τ : R →ₐ[K] L) (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    {a : R} (ha : σ a = x) : τ a = x := by
  obtain ⟨ι, hι⟩ := exists_countable_comparison_injective σ.toRingHom τ.toRingHom hσ hτ hL rfl
  have hcomm (k : K) : ι (algebraMap K L k) = algebraMap K L k := by
    simpa using hι (algebraMap K R k)
  let e : L ≃ₐ[K] L := { ι with commutes' := hcomm }
  calc τ a = e (σ a) := (hι a).symm
       _ = e x := congrArg _ ha
       _ = x := hx e

theorem isAlgebraic_of_fixed (hL : ℵ₀ < #L) (x : L)
    (hx : ∀ e : L ≃ₐ[K] L, e x = x) : IsAlgebraic K x := by
  by_contra ht
  have ht' : Transcendental K (x + 1) := fun h => ht (by simpa using h.sub isAlgebraic_one)
  have : Countable K[X] := mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le mk_le_aleph0 le_rfl))
  have := fixed_image hL x hx (aeval x) (aeval (x + 1))
    (transcendental_iff_injective.mp ht)
    (transcendental_iff_injective.mp ht') (aeval_X x)
  simp at this

theorem mem_range_of_fixed [CharZero K] (hL : ℵ₀ < #L) (x : L)
    (hx : ∀ e : L ≃ₐ[K] L, e x = x) : x ∈ Set.range (algebraMap K L) := by
  let A := algebraicClosure K L
  let a : A := ⟨x, mem_algebraicClosure_iff.mpr (isAlgebraic_of_fixed hL x hx)⟩
  have := countable_of_isAlgebraic K A
  have ha : a ∈ Set.range (algebraMap K A) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr
    intro σ
    let τ := A.val.comp σ.toAlgHom
    exact Subtype.ext (fixed_image hL x hx A.val τ A.val.injective τ.injective (a := a) rfl)
  obtain ⟨k, hk⟩ := ha
  exact ⟨k, congrArg A.val hk⟩

theorem mem_complex_range_of_fixed {F : Type} [Field F] [Countable F] [CharZero F]
    (σ : F →+* ℂ) (x : ℂ)
    (hx : ∀ e : ℂ ≃+* ℂ, (∀ k, e (σ k) = σ k) → e x = x) :
    x ∈ Set.range σ := by
  let := σ.toAlgebra
  apply mem_range_of_fixed (K := F) (by rw [mk_complex]; exact aleph0_lt_continuum) x
  intro e
  exact hx e.toRingEquiv e.commutes

end OAI.FieldTheory.Langlands
