module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ComparisonSample
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Vector
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Tiny independent parameters

Also externally independent.
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard MvPolynomial AG

theorem surjective_atIdx :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → Function.Surjective (atIdx (i := i)) := by
  eventually M =>
  have := ‡indexWorld
  intro i hi
  have := Ix.finite hi
  exact ‡(asVec_surjective ℂ) i.E

theorem Captures.free_generic :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ {x : Space i} {r}, Captures l r x →
        ∀ {p : MP ☆(r.σ)}, MPay l p → p.eval (r.params x) = 0 →
          ∀ t, p.eval t = 0 := by
  eventually M =>
  intro i hi l gl x r cap p pay zero
  have gen := fun (f) inj =>
    ‡Captures.generic hi gl cap (‡MPay.rename pay f inj)
  have hx := cap.mem
  transfer [gen,hx,zero]
  have h := gen _ r.inj (by rw [eval_rename]; exact zero)
  simp_rw [eval_rename] at h
  have all : (Set.univ : Set (r.σ → ℂ)) ⊆ {t | eval t p = 0} := by
    rw [← r.zcl_param hx]
    exact zcl_minimal (Set.image_subset_iff.mpr h)
      (zc_singleton.preimage (Morph.aeval Morph.id.apply p))
  exact fun _ => all trivial

theorem Captures.tiny_independent :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {x : Space i} {r}, Captures (.tiny u) r x →
        AlgebraicIndependent (tinyField u) (atIdx (r.params x)) := by
  eventually M =>
  intro i hi u hu x r cap
  have hk := ‡StdArity.params hi r
  apply algebraicIndependent_iff.mpr
  intro P zero
  obtain ⟨p,pay,e⟩ := ‡tiny_translate hk hu P
  rw [e] at zero
  refine MvPolynomial.funext fun t => ?_
  let f := algebraMap (tinyField u) (★ ℂ)
  obtain ⟨t',ht⟩ := ‡surjective_atIdx hk (f ∘ t)
  apply f.injective
  rw [map_zero,map_zero,map_eval,← ht,eval_map]
  change aeval (atIdx t') P = 0
  rw [e]
  exact ‡Captures.free_generic hi (strongTiny hu) cap pay zero t'

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
