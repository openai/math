module

public import Mathlib.LinearAlgebra.Trace

/-!
# Images in a common space

Small semilinear comparison lemmas for Hodge traces.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Images

open Function Module

set_option autoImplicit false

variable {k : Type*} [Field k] {σ : k →+* k}
variable {V : Type*} [AddCommGroup V] [Module k V]
    {W : Type*} [AddCommGroup W] [Module k W]
    {P : Type*} [AddCommGroup P] [Module k P]
    (f : V →ₛₗ[σ] P) (g : W →ₗ[k] P) (hg : Injective g)
    (h : ∀ y, ∃ x, f x = g y)

section

variable {ι : Type*} [Fintype ι] (b : Basis ι k W) (v : ι → V)
    (hv : ∀ i, f (v i) = g (b i))

include hv

private lemma lin (s : ι → k) :
    f (∑ i, s i • v i) = g (∑ i, σ (s i) • b i) := by
  simp only [map_sum,map_smulₛₗ f,hv,g.map_smul]

include hg

private lemma li : LinearIndependent k v := by
  refine Fintype.linearIndependent_iff.mpr fun s hs i => σ.injective ?_
  rw [map_zero]
  refine Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => σ (s i)) (hg ?_) i
  rw [← lin f g b v hv s, hs, map_zero, map_zero]

end

variable [FiniteDimensional k W]
include hg h

lemma match_of_finrank [FiniteDimensional k V]
    (hr : finrank k V = finrank k W) :
    Injective f ∧ ∀ x, ∃ y, f x = g y := by
  let b := finBasis k W
  choose v hv using (fun i => h (b i))
  have hl := li f g hg b v hv
  have hs : Submodule.span k (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hl,Fintype.card_fin,hr]
  let a := Basis.mk hl hs.ge
  have e (x : V) : f x = g (∑ i, σ (a.repr x i) • b i) := by
    nth_rw 1 [← a.sum_repr x]
    exact lin f g b a (by simpa [a] using hv) _
  refine ⟨fun x z hx => ?_, fun x => ⟨_,e x⟩⟩
  rw [e x,e z] at hx
  have eq := congrArg (fun y => (b.repr y : _ → k)) (hg hx)
  rw [b.repr_sum_self,b.repr_sum_self] at eq
  exact a.ext_elem (fun i => σ.injective (congrFun eq i))

lemma trace (hσ : Surjective σ) (hf : Injective f) (h' : ∀ x, ∃ y, f x = g y)
    (S : End k V) (T : End k W) (eqn : ∀ x y, f x = g y → f (S x) = g (T y)) :
    σ (LinearMap.trace _ _ S) = LinearMap.trace _ _ T := by
  let b := finBasis k W
  choose v hv using (fun i => h (b i))
  have hl := li f g hg b v hv
  have hs : ⊤ ≤ Submodule.span k (Set.range v) := by
    intro x _
    obtain ⟨y,hy⟩ := h' x
    choose s hs using (fun i => hσ (b.repr y i))
    have e := lin f g b v hv s
    simp only [hs,b.sum_repr] at e
    rw [hf (hy.trans e.symm)]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  let a := Basis.mk hl hs
  have ha : ∀ i, f (a i) = g (b i) := by simpa [a] using hv
  rw [LinearMap.trace_eq_matrix_trace k a, LinearMap.trace_eq_matrix_trace k b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := lin f g b a ha (a.repr (S (a i)))
  rw [a.sum_repr, eqn _ _ (ha i)] at e
  rw [hg e,b.repr_sum_self]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Images
