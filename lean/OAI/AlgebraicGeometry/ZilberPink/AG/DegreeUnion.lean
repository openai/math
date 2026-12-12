module

public import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeBase
import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Presentation
import Mathlib.Algebra.Polynomial.Taylor
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ

/-!
# Additive lower bound for a union
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace Degree

open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner Groups Filter MvPolynomial

private lemma rank {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C]
    (V : Submodule ℂ A) [Module.Finite ℂ V] (W : Submodule ℂ C)
    (f : A →ₗ[ℂ] B) (g : A →ₗ[ℂ] C) (l : C →ₗ[ℂ] C) (i : Function.Injective l)
    (h : ∀ x ∈ W, ∃ a ∈ V, f a = 0 ∧ g a = l x) :
    Module.finrank ℂ (V.map f) + Module.finrank ℂ W ≤ Module.finrank ℂ V := by
  rw [← (f.domRestrict V).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  apply add_le_add le_rfl
  rw [(Submodule.equivMapOfInjective l i W).finrank_eq]
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_map_le (g.domRestrict V) _)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,f0,e⟩ := h x hx
  exact ⟨⟨a,ha⟩,f0,e⟩

variable {I : Type} {s t u : Set (I → ℂ)}

lemma res_aeval (i : s ⊆ u) (p : MvPolynomial I ℂ) :
    res i (aeval (tuple u) p) = aeval (tuple s) p :=
  DFunLike.congr_fun (show (res i).comp (aeval (tuple u)) = aeval (tuple s) by
    ext; simp; rfl) p

variable [Finite I]

private lemma hilbert_two (hs : ZI s) (ht : ZC t) (h : ¬ s ⊆ t) (i : s ⊆ u) (j : t ⊆ u) :
    ∃ d : ℕ, ∀ n : ℕ, hilbert ℂ (tuple t) (n+d) + hilbert ℂ (tuple s) n ≤
      hilbert ℂ (tuple u) (n+d) := by
  obtain ⟨P,hP⟩ := ht.equations Imm.id
  obtain ⟨x,hx,hxt⟩ := not_subset.mp h
  rw [hP,mem_ofPred_eq] at hxt
  push Not at hxt
  obtain ⟨p,hp,hxp⟩ := hxt
  have ne : aeval (tuple s) p ≠ 0 := by
    intro he
    rw [← aeval_eq_eval, ← tuple_eval (⟨x,hx⟩ : s), he] at hxp
    exact hxp rfl
  have eq : aeval (tuple t) p = 0 := by
    ext y
    rw [tuple_eval, aeval_eq_eval]
    exact hP.subset y.property p hp
  have := domain hs
  refine ⟨p.totalDegree,fun n => ?_⟩
  unfold hilbert
  rw [← res_products j]
  apply rank _ _ _ (res i).toLinearMap
    (LinearMap.mulRight ℂ (aeval (tuple s) p)) (fun _ _ => mul_right_cancel₀ ne)
  rw [← res_products i]
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨_, productsLe_mul hz (aeval_productsLe (p := p) le_rfl _), ?_, ?_⟩
  · rw [AlgHom.toLinearMap_apply,map_mul,res_aeval,eq,mul_zero]
  · rw [AlgHom.toLinearMap_apply,map_mul,res_aeval]
    rfl

lemma deg_union (hs : ZI s) (ht : ZC t) (h : ¬ s ⊆ t) (hd : dimZ s = dimZ t) :
    deg s + deg t ≤ deg (s ∪ t) := by
  obtain ⟨d,k⟩ := hilbert_two hs ht h subset_union_left subset_union_right
  have st : (HP t).natDegree = (HP s).natDegree := by rw [hp_dim,hp_dim,hd]
  have su : (HP (s ∪ t)).natDegree = (HP s).natDegree := by
    rw [hp_dim,hp_dim,dimZ_union,hd,max_self]
  have h := Growth.compare_coeff (d := (HP s).natDegree)
    (p := HP s + Polynomial.taylor (d : ℚ) (HP t))
    (q := Polynomial.taylor (d : ℚ) (HP (s ∪ t)))
    ((Polynomial.natDegree_add_le ..).trans (by simp [st]))
    (by simp [su]) (by
      have l := tendsto_add_atTop_nat d
      filter_upwards [hp s, l.eventually (hp t), l.eventually (hp (s ∪ t))] with n a b c
      rw [Polynomial.eval_add,Polynomial.taylor_eval,Polynomial.taylor_eval,a,
        ← Nat.cast_add,b,c,add_comm]
      exact_mod_cast k n)
  rw [Polynomial.coeff_add, ← Polynomial.leadingCoeff, ← st,
    Polynomial.coeff_taylor_natDegree, st, ← su, Polynomial.coeff_taylor_natDegree] at h
  rw [← Nat.cast_le (α := ℚ),Nat.cast_add,deg_cast,deg_cast,deg_cast,
    projectiveDegree,projectiveDegree,projectiveDegree,st,su,← mul_add]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

lemma deg_components_le (hs : ZC s) (hd : ∀ t, Comp s t → dimZ t = dimZ s) :
    ∑ t ∈ components s, deg t ≤ deg s := by
  classical
  suffices ∀ U ⊆ components s, ∑ t ∈ U, deg t ≤ deg (⋃ t ∈ U, t) by
    simpa only [iUnion_components] using this _ le_rfl
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert t U h ih =>
    intro i
    obtain ⟨ht,i⟩ := Finset.insert_subset_iff.mp i
    rw [mem_components] at ht
    rw [Finset.sum_insert h, Finset.set_biUnion_insert]
    rcases U.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · simp
    have H (w) (hw : w ∈ U) := mem_components.mp (i hw)
    have closed w hw := (H w hw).zc hs
    refine (Nat.add_le_add_left (ih i) _).trans (deg_union ht.zi
      (zc_biUnion U.finite_toSet closed) ?_ ?_)
    · intro sub
      obtain ⟨w,hw,k⟩ := ht.zi.subset_biUnion U.finite_toSet closed sub
      obtain rfl := ht.eq_of_subset (H w hw) k
      exact h hw
    · rw [hd _ ht]
      apply le_antisymm
      · rw [← hd _ (H v hv)]
        exact dimZ_mono (fun _ hx => mem_iUnion₂.mpr ⟨v,hv,hx⟩)
      · exact dimZ_mono (iUnion₂_subset fun _ hw => (H _ hw).subset)

end Degree

end OAI.AlgebraicGeometry.ZilberPink.AG
