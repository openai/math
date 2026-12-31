module

public import OAI.NumberTheory.Langlands.CompactURep
public import Mathlib.Algebra.BigOperators.Expect

import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-!
# Finite group character expansion

From compact Peter–Weyl. Normalization with character (not normalized character)
and average (not sum).
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands

open MeasureTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory
open scoped BigOperators ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Fintype G]

private def proj (X : UDual G) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun f := 𝔼 g, conj (X.char g) * f g
  map_add' := by intros; simp [mul_add, Finset.expect_add_distrib]
  map_smul' := by
    intro c f
    simpa [mul_left_comm _ c] using
      (Finset.mul_expect (s := Finset.univ) (f := fun g => conj (X.char g) * f g) c).symm

private lemma proj_char (X Y : UDual G) [Decidable (X = Y)] :
    proj X Y.char = if X = Y then 1 else 0 := by
  classical
  borelize G
  have h := Y.char_orthonormal X
  rw [integral_fintype Integrable.of_finite] at h
  change (𝔼 g, conj (X.char g) * Y.char g) = _
  simpa [haarProb_real_singleton, Nat.card_eq_fintype_card, Complex.real_smul,
    Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum, mul_comm, eq_comm] using h

lemma char_independent : LinearIndependent ℂ (fun X : UDual G => (X.char : G → ℂ)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs X hx
  simpa [map_sum,proj_char,hx] using congrArg (proj X) hs

lemma finiteUDual_of_finite : Finite (UDual G) := char_independent.finite

omit [DiscreteTopology G] in
private lemma proj_centralize (f : G → ℂ) (X : UDual G) :
    proj X (fun g => 𝔼 s, f (s * g * s⁻¹)) = proj X f := by
  let h := fun g => conj (X.char g)
  change (𝔼 g, h g * 𝔼 s, f (s * g * s⁻¹)) = 𝔼 g, h g * f g
  have e (s : G) : (𝔼 g, h g * f (s * g * s⁻¹)) = 𝔼 g, h g * f g := by
    refine (Fintype.expect_equiv (MulAut.conj s).toEquiv _ _ fun g => ?_)
    change _ = h (s*g*s⁻¹) * _
    dsimp only [h]
    rw [show X.char (s*g*s⁻¹) = X.char g from X.urep.char_conj ..]
    rfl
  simp_rw [Finset.mul_expect]
  rw [Finset.expect_comm]
  simp [e]

lemma central_expansion (f : G → ℂ) (hf : ∀ s g, f (s*g*s⁻¹) = f g) (g : G) :
    f g = ∑' X : UDual G, X.char g * 𝔼 h, conj (X.char h) * f h := by
  have : Finite (UDual G) := finiteUDual_of_finite
  let := Fintype.ofFinite (UDual G)
  rw [tsum_fintype]
  let D : (G → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.proj g - ∑ X : UDual G, X.char g • proj X
  have hh (a : G → ℂ) : D a = a g - ∑ X : UDual G, X.char g * proj X a := by
    simp [D,LinearMap.sum_apply]
  have closed : IsClosed {a | D a = 0} := isClosed_eq D.continuous_of_finiteDimensional continuous_const
  apply sub_eq_zero.mp
  change f g - ∑ X : UDual G, X.char g * proj X f = 0
  rw [← hh]
  apply closed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s,c,hs⟩ := approx_char ⟨f,continuous_of_discreteTopology⟩ hf hε
  refine ⟨∑ X ∈ s, c X • (X.char : G → ℂ), ?_, ?_⟩
  · classical
    rw [Set.mem_ofPred_eq,map_sum]
    refine Finset.sum_eq_zero fun X _ => ?_
    rw [map_smul, hh]
    simp [proj_char]
  · rw [dist_pi_lt_iff hε]
    simpa [dist_eq_norm, Finset.sum_apply] using hs


theorem avg_conj_expansion (f : G → ℂ) (g : G) :
    (𝔼 s, f (s*g*s⁻¹)) = ∑' X : UDual G, X.char g * 𝔼 h, conj (X.char h) * f h := by
  have h (s x : G) : (𝔼 t, f (t * (s*x*s⁻¹) * t⁻¹)) = 𝔼 t, f (t*x*t⁻¹) :=
    Fintype.expect_equiv (Equiv.mulRight s) _ _ fun t => by
      rw [Equiv.coe_mulRight, mul_inv_rev]
      simp only [mul_assoc]
  refine (central_expansion (fun x => 𝔼 t, f (t*x*t⁻¹)) h g).trans (tsum_congr fun X => ?_)
  exact congrArg (X.char g * ·) (proj_centralize f X)

end OAI.GroupTheory.Langlands
