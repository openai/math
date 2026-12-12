module

import all OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.ImageDegree
public import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeBase
import Mathlib.RingTheory.Nullstellensatz
import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Presentation

/-!
# Degree lower bound for hypersurfaces
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace Degree

open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner Groups Filter MvPolynomial

variable {I : Type} [Finite I]

-- Pre-Hilbert computation adapted from `ImageDegree.bezout`.
lemma deg_univ : deg (univ : Set (I → ℂ)) = 1 := by
  let t := (univ : Set (I → ℂ))
  have ai : AlgebraicIndependent ℂ (tuple t) := by
    intro p q e
    apply MvPolynomial.funext
    intro x
    simpa only [tuple_eval,aeval_eq_eval] using
      congrArg (fun v => v.val ⟨x,trivial⟩) e
  have h : HP t = Polynomial.preHilbertPoly ℚ (Nat.card I) 0 :=
    IsHilbertPoly.unique ℂ (hp t) (.of_forall (fun n => by
      rw [hilbert_ai _ _ ai, Polynomial.preHilbertPoly_eq_choose_add_sub _ _ (Nat.zero_le (n + Nat.card I)),
        tsub_zero]))
  rw [← Nat.cast_inj (R := ℚ), deg_cast, show univ = t by rfl, h, projectiveDegree,
    Polynomial.leadingCoeff, Polynomial.natDegree_preHilbertPoly,
    Polynomial.coeff_preHilbertPoly_self]
  simp [Nat.factorial_ne_zero]

variable {s : Set (I → ℂ)} {p : MvPolynomial I ℂ}

private lemma dvd (hp : Irreducible p) (q : MvPolynomial I ℂ)
    (h : ∀ x, eval x p = 0 → aeval x q = 0) : p ∣ q := by
  rw [← Ideal.mem_span_singleton, ← ((Ideal.span_singleton_prime hp.ne_zero).mpr
    hp.prime).radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  exact fun x hx => h x (by simpa only [aeval_eq_eval] using hx p (Ideal.subset_span rfl))

private lemma rank {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (V W : Submodule ℂ A) [Module.Finite ℂ V] [Module.Finite ℂ W]
    (f : A →ₗ[ℂ] B) (l : A →ₗ[ℂ] A)
    (h : ∀ x ∈ V, f x = 0 → x ∈ W.map l) :
    Module.finrank ℂ V ≤ Module.finrank ℂ (V.map f) + Module.finrank ℂ W := by
  rw [← (f.domRestrict V).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  rw [← (Submodule.equivMapOfInjective V.subtype V.subtype_injective
    (f.domRestrict V).ker).finrank_eq.symm]
  exact add_le_add le_rfl ((Submodule.finrank_mono (t := W.map l)
    (by rintro _ ⟨⟨_,hx⟩,he,rfl⟩; exact h _ hx he)).trans (Submodule.finrank_map_le ..))

private lemma rank_le (hp : Irreducible p) (hs : s = {x | eval x p = 0}) (n : ℕ) :
    let t := (univ : Set (I → ℂ))
    hilbert ℂ (tuple t) (n + p.totalDegree) ≤
      hilbert ℂ (tuple s) (n + p.totalDegree) + hilbert ℂ (tuple t) n := by
  intro t
  let i : s ⊆ t := subset_univ s
  unfold hilbert
  rw [← res_products i]
  refine rank _ _ _ (LinearMap.mulLeft ℂ (aeval (tuple t) p)) ?_
  rintro z hz (e : res i z = 0)
  obtain ⟨q,hq,rfl⟩ := mem_productsLe.mp hz
  obtain ⟨r,rfl⟩ := dvd hp q fun x hx => by
    let y : s := ⟨x, by rwa [hs]⟩
    rw [← tuple_eval (Set.inclusion i y)]
    exact congrArg (fun v => v.val y) e
  have hr : r.totalDegree ≤ n := by
    by_cases hr : r = 0
    · simp [hr]
    rw [totalDegree_mul_of_isDomain hp.ne_zero hr] at hq
    omega
  exact ⟨_,aeval_productsLe hr _,(map_mul ..).symm⟩

lemma totalDegree_le (hp0 : Irreducible p) (hs : s = {x | eval x p = 0})
    (hd : Nat.card I = dimZ s + 1) :
    p.totalDegree ≤ deg s := by
  let t := (univ : Set (I → ℂ))
  have h := ImageDegree.cut_coeff (D := (p.totalDegree : ℚ)) (p := -HP t)
    (q := -Polynomial.taylor (p.totalDegree : ℚ) (HP s)) (by
      simpa only [Polynomial.natDegree_neg, Polynomial.natDegree_taylor, hp_dim, t,
        dimZ_univ_pi_complex] using hd) (by
      have lim := tendsto_add_atTop_nat p.totalDegree
      filter_upwards [hp t, lim.eventually (hp t), lim.eventually (hp s)] with n a b c
      rw [Polynomial.eval_neg, Polynomial.taylor_eval, Polynomial.eval_neg, Polynomial.eval_neg,
        ← Nat.cast_add, a, b, c]
      linarith [show (hilbert ℂ (tuple t) (n + p.totalDegree) : ℚ) ≤
        hilbert ℂ (tuple s) (n + p.totalDegree) + (hilbert ℂ (tuple t) n : ℚ)
        from by exact_mod_cast rank_le hp0 hs n])
  simp only [projectiveDegree, Polynomial.natDegree_neg, Polynomial.natDegree_taylor,
    Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_taylor, mul_neg] at h
  change -projectiveDegree (HP s) ≤ -projectiveDegree (HP univ) * _ at h
  rw [← deg_cast, ← deg_cast, deg_univ, Nat.cast_one, neg_one_mul, neg_le_neg_iff] at h
  exact_mod_cast h

end Degree

end OAI.AlgebraicGeometry.ZilberPink.AG
