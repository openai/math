/-
Parts adapted from Mathlib.AlgebraicTopology.AlternatingFaceMapComplex.
Copyright (c) 2021 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Adam Topaz, Johan Commelin
This file was modified.
-/
module

public import OAI.AlgebraicTopology.SingularChains.Complex
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import OAI.AlgebraicTopology.SimplexGeometry.Coordinates

/-! Singular chains on the standard simplices, with the alternating face differential. -/

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
# The linear singular complex

Closed standard simplex, ALL continuous simplices (not mod degenerate),
integer or ring coefficients. Use Fin succAbove maps. Our combinatorics lemma for
cancellation is adapted from Mathlib `AlternatingFaceMapComplex.d_squared`, splitting
both sums. We also use it with subdivision relations.
-/
namespace AlgebraicTopology.SingularChains
open Set Function Topology
noncomputable section
variable (R X Y Z : Type*) [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
abbrev DomainSimplex (n : ℕ) := ↥(simplexSet (Fin (n+1)))
abbrev SingularSimplex n := C(DomainSimplex n, X)
abbrev Chains (n) := (SingularSimplex X n) →₀ R

variable {m n : ℕ}
def facet (i : Fin (n+2)) : C(DomainSimplex n, DomainSimplex (n+1)) :=
    ⟨_, simplexSet.continuous_map i.succAbove⟩
abbrev vertex (i : Fin (n+1)) : DomainSimplex n := simplexSet.vertex i
lemma face_vertex (i : Fin (n+2)) j : facet i (vertex j) = vertex (i.succAbove j) :=
    simplexSet.map_vertex ..
-- proof of commutation by inequality plucking.
lemma facet_facet {i j : Fin (n+2)} (h : j ≤ i) :
     (facet j.castSucc).comp (facet i) = (facet i.succ).comp (facet j) := by
 have hh : j.castSucc.succAbove ∘ i.succAbove = i.succ.succAbove ∘ j.succAbove := by
   funext l; have : l.succ.val = l.castSucc.val+1 := rfl; by_cases t : l.castSucc<j
   · rw [Function.comp_apply, Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ (t.trans_le h), Fin.succAbove_of_castSucc_lt _ _ t, Fin.succAbove_castSucc_of_lt _ _ t, Fin.succAbove_succ_of_le _ _ (le_trans t.le h)]
   by_cases u : l.castSucc< i
   · rw [comp_apply, comp_apply, Fin.succAbove_of_castSucc_lt _ _ u, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt t), Fin.succAbove_castSucc_of_le _ _ (le_of_not_gt t), Fin.succAbove_succ_of_le _ _ (by omega)]; rfl
   rw [comp_apply, comp_apply, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt u), Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt t), Fin.succAbove_castSucc_of_le _ _ (by omega), Fin.succAbove_succ_of_lt _ _ (by omega)]
 apply ContinuousMap.ext; intro x; change simplexSet.map _ (simplexSet.map _ x) = simplexSet.map _ (simplexSet.map _ x); rw [simplexSet.map_comp_apply, simplexSet.map_comp_apply, hh]
namespace Cancel
variable {M : Type*} [AddCommGroup M] [Module R M]
theorem alternating_sum_eq_zero (F : Fin (n+3) → Fin (n+2) → M)
    (h : ∀ j i : Fin (n+2), j ≤ i → F j.castSucc i = F i.succ j) :
     ∑ j, (-1 : R)^j.val • (∑ i, (-1 : R)^i.val • F j i) = 0 := by
 simp_rw [Finset.smul_sum]; rw [Finset.sum_comm,← Finset.sum_product']
 let S : Finset (Fin (n+2) × Fin (n+3)) := { ij | ij.2.val ≤ ij.1.val }
 rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
     ← Finset.sum_neg_distrib]
 let g : ∀ ij : Fin (n+2) × Fin (n+3), ij ∈ S → Fin (n+2) × Fin (n+3) := fun ij h =>
   (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp h).2 ij.1.isLt), ij.1.succ)
 apply Finset.sum_bij g
 · intro p t; simp only [S, g, Finset.mem_compl, Finset.mem_filter_univ, Fin.val_castLT, Fin.val_succ] at t ⊢; omega
 · rintro ⟨i, j⟩ v ⟨a, b⟩ w e; have i₁ := congrArg (fun p : Fin (n+2)×Fin (n+3) => p.2.val) e; have i₂ := congrArg (fun p : Fin (n+2)×Fin (n+3) => p.1.val) e; simp [g] at i₁ i₂; rw [Fin.ext i₁, Fin.ext i₂]
 · rintro ⟨i, j⟩ t; simp [S] at t; refine ⟨(⟨j.val-1, by omega⟩, i.castSucc),?_,?_⟩
   · simp [S]; omega
   · apply Prod.ext; rfl; exact Fin.ext (by simp only [g, Fin.val_succ]; omega)
 · rintro ⟨i, j⟩ t; specialize h (g (i, j) t).1 i (by exact (Finset.mem_filter.mp t).2); rw [show (g (i, j) t).1.castSucc = j from Fin.ext rfl] at h
   simp only [g] at *; rw [h, smul_smul, smul_smul]; simp [pow_succ, mul_comm]
end Cancel
namespace Chains
variable {X Y R Z}
def generator (f : SingularSimplex X n) : Chains R X n := Finsupp.single f 1
def linearExtend {M : Type*} [AddCommGroup M] [Module R M] (f : SingularSimplex X n→ M) :
    Chains R X n →ₗ[R] M := Finsupp.linearCombination R f
@[simp] lemma linearExtend_generator {M : Type*} [AddCommGroup M] [Module R M] (g : SingularSimplex X n → M) (x : SingularSimplex X n) : linearExtend g (generator (R := R) x) = g x := by simp [linearExtend, generator]
@[elab_as_elim] lemma induction_on (x : Chains R X n) {p : Chains R X n → Prop} (z : p 0)
    (add : ∀ x y, p x → p y → p (x+y)) (unit : ∀ (f : SingularSimplex X n) (r : R), p (r • generator (R := R) f)) : p x := by
 induction x using Finsupp.induction_linear with
 | zero => exact z
 | add x y hx hy => exact add x y hx hy
 | single f r => simpa [generator, Finsupp.smul_single] using unit f r
lemma ext {M : Type*} [AddCommGroup M] [Module R M] {f g : Chains R X n →ₗ[R] M}
   (h : ∀ t, f (generator t) = g (generator t)) : f = g := by
 apply LinearMap.ext; intro x; induction x using induction_on with
 | z => simp
 | add x y u v => rw [map_add, map_add, u, v]
 | unit t r => rw [map_smul, map_smul, h]
variable (R)
/-- boundary -/
def boundary (n) : Chains R X (n+1) →ₗ[R] Chains R X n :=
    linearExtend fun f=>∑ i, (-1 : R) ^ i.val • (generator (f.comp (facet i)))
@[simp] lemma boundary_generator (f : SingularSimplex X (n+1)) : boundary R n (generator f) =∑ i, (-1 : R) ^ i.val • generator (f.comp (facet i)) := by simp [boundary]
def singular : ChainComplex R where
 M := Chains R X
 d := boundary R
 sq n x := by
   refine DFunLike.congr_fun (show (boundary R n).comp (boundary (X := X) R (n+1)) = 0 from ext ?_) x; intro t; rw [LinearMap.comp_apply, boundary_generator, map_sum, LinearMap.zero_apply]; simp_rw [map_smul, boundary_generator]; refine Cancel.alternating_sum_eq_zero R (fun i j => _) ?_; intro i j h; simp only [ContinuousMap.comp_assoc, facet_facet h]
variable (f : C(X, Y))
def pushforward (n) : Chains R X n →ₗ[R] Chains R Y n := linearExtend (fun g=> generator (f.comp g))
@[simp] lemma pushforward_generator (t : SingularSimplex X n) : pushforward R f n (generator t) = generator (f.comp t) := by simp [pushforward]
lemma commutes_boundary (n x) : pushforward R f n (boundary R n x) = boundary R n
    (pushforward R f (n+1) x) := by
 refine DFunLike.congr_fun (show (pushforward R f n).comp (boundary R n) = (boundary R n).comp (pushforward R f (n+1)) from ext ?_) x; intro t; simp [LinearMap.comp_apply, map_sum, ContinuousMap.comp_assoc]
end Chains
open Chains

abbrev singularComplex := Chains.singular (X := X) R
abbrev Homology (n) := (singularComplex R X).H n
variable {X Y Z}
def inducedMap (f : C(X, Y)) : ChainMap (singularComplex R X) (singularComplex R Y) :=
    ⟨pushforward R f, commutes_boundary R f⟩
lemma inducedMap_comp (f : C(X, Y)) (g : C(Y, Z)) : inducedMap R (g.comp f) =
    (inducedMap R g).comp (inducedMap R f) := by
 apply ChainMap.ext; funext n; change pushforward R (g.comp f) n = (pushforward R g n).comp (pushforward R f n); apply Chains.ext; simp [ContinuousMap.comp_assoc]
lemma inducedMap_id (X : Type*) [TopologicalSpace X] : inducedMap R
    (ContinuousMap.id X) = ChainMap.id (singularComplex R X) := by
 apply ChainMap.ext; funext n; change pushforward R (ContinuousMap.id X) n = LinearMap.id; apply Chains.ext; simp
end
end AlgebraicTopology.SingularChains

end

end OAI
