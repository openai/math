module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.Nonvanishing
public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
import OAI.NumberTheory.Transcendence.Arith.CFT.Field
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticLead

/-!
# Propagating the vanishing of L-function orders

Here we formalize the argument for Corollary 1.2 for L-functions.
This is done in the OAI.NumberTheory.Transcendence library's setting of fields embedded
in ℂ, finite-order Hecke characters, and Artin representations over
the algebraic numbers of absolute Galois groups.

* `heckeNonvanishing_of_trivial`. For finite-order Hecke characters we deduce
  nonvanishing at a point in the strip from nonvanishing of Dedekind
  zetas there. We use the abelian factorization (cyclic case suffices):
  via global class field theory, the Hecke character corresponds to a
  Galois character. By inducing from its cyclic field and taking orders,
  we get the zeta order as a sum of Hecke orders, nonnegative in the
  strip, including the one of interest.

* `artinNonvanishing_of_hecke`. Brauer induction gives the vanishing of the
  order for any Artin representation if this holds for all characters,
  hence if this holds for Hecke L-functions by global class field theory.
  Here we use the meromorphic continuation for Artin L-functions itself
  already obtained by Brauer induction in OAI.NumberTheory.Transcendence.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Arith NumberField Artin CFT

variable {K : IntermediateField ℚ ℂ} [NumberField K]

section Hecke

/-- The induced character of the trivial representation over the
cyclic field `χ.H` is the sum of the powers of `χ`. -/
private theorem cyclic_character (χ : GalChar K) :
    ((1 : GalChar χ.H).toArtin.ind χ.le_H).character =
      ∑ j : Fin (orderOf χ), (χ ^ (j.val + 1)).toArtin.character := by
  simp only [Char.toArtin_character]
  refine character_ind_sum χ.le_H (fun j : Fin (orderOf χ) => χ ^ (j.val + 1)) 1 ?_ ?_ ?_
  · intro j
    apply CFT.Char.ext
    intro g
    have hg : inclusion_GK χ.le_H g ∈ χ.ker := by
      rw [← χ.GKrel_H]
      exact g.property
    change (χ ^ (j.val + 1)) (inclusion_GK χ.le_H g) = 1
    rw [Char.pow_apply, χ.mem_ker.mp hg, one_pow]
  · intro j k hjk
    change χ ^ (j.val + 1) = χ ^ (k.val + 1) at hjk
    rw [pow_succ, pow_succ] at hjk
    exact Fin.ext (pow_injOn_Iio_orderOf j.isLt k.isLt (mul_right_cancel hjk))
  · exact (Fintype.card_fin _).trans χ.finrank_H.symm

variable [ComplexTheory]

/-- Factorization, at the level of orders. -/
private theorem cyclic_order (χ : GalChar K) (S : Finset (FinPlace K)) (s : ℂ) :
    (1 : GalChar χ.H).toArtin.ordL (overPlaces (inc χ.le_H) S) s =
      ∑ j : Fin (orderOf χ), (χ ^ (j.val + 1)).toArtin.ordL S s := by
  rw [← ordL_ind]
  exact (isAdditive_ordL S s).of_sum Finset.univ
    (fun j : Fin (orderOf χ) => (χ ^ (j.val + 1)).toArtin)
    (cyclic_character χ)

variable [Thesis.LTheory.{0}] [Reciprocity]

private theorem ordL_nonneg (χ : GalChar K) (S : Finset (FinPlace K)) {s : ℂ} (hs : s ≠ 1) :
    0 ≤ χ.toArtin.ordL S s := by
  rw [← WithTop.coe_nonneg, ← ordL_eq, Euler.complex_char _ χ.match_hecke]
  exact (χ.hecke.L_analyticAt S (fun _ => hs)).meromorphicOrderAt_nonneg

/-- A single character's order is bounded by the zeta order
(with corresponding omissions). -/
private theorem ordL_le (χ : GalChar K) (S : Finset (FinPlace K)) {s : ℂ} (hs : s ≠ 1) :
    χ.toArtin.ordL S s ≤
      (1 : GalChar χ.H).toArtin.ordL (overPlaces (inc χ.le_H) S) s := by
  rw [cyclic_order]
  simpa using Finset.single_le_sum
    (f := fun j : Fin (orderOf χ) => (χ ^ (j.val + 1)).toArtin.ordL S s)
    (fun _ _ => ordL_nonneg _ S hs) (Finset.mem_univ ⟨0, χ.orderOf_pos⟩)

/-- The Hecke part, using class field theory and cyclic factorization. -/
public theorem heckeNonvanishing_of_trivial [Existence]
    (h : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (s : ℂ),
      0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → (1 : Hecke F).L ∅ s ≠ 0) :
    HeckeNonvanishing := by
  intro K inst ψ S s hlo hhi hoff
  have hs : s ≠ 1 := by rintro rfl; exact lt_irrefl _ hhi
  obtain ⟨χ, hm⟩ := Existence.exists_match ψ
  rw [← Euler.complex_char _ hm, complexL_val_ne_iff]
  apply le_antisymm ((ordL_le χ S hs).trans _) (ordL_nonneg χ S hs)
  refine le_of_eq ?_
  rw [← complexL_val_ne_iff, Euler.complex_char _ Match.one, Hecke.L_excision]
  refine mul_ne_zero (h _ _ hlo hhi hoff) ?_
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => Hecke.eulerDen_ne_zero _ _ hlo.ne'

end Hecke

/-- The Artin part, by applying Brauer induction to the additive
invariant “order of the L-function”. -/
public theorem artinNonvanishing_of_hecke [Thesis.LTheory.{0}] [Reciprocity] [ComplexTheory]
    (h : HeckeNonvanishing) : ArtinNonvanishing := by
  intro K inst ρ S s hlo hhi hoff
  rw [complexL_val_ne_iff]
  apply (isAdditive_ordL S s).twoOfThree.brauer
  intro F inst' e χ
  rw [ordL_ind, ← complexL_val_ne_iff, Euler.complex_char _ χ.match_hecke]
  exact h _ _ _ _ hlo hhi hoff

end OAI.NumberTheory.ExtendedRiemannHypothesis
