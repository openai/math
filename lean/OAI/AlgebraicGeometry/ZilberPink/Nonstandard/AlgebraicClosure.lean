module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Algebraically closed fields
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open Filter Polynomial
universe u

theorem infinite_event (K : Type u) [Core.Fits.{u}] [Infinite K] :
    World.good.Eventually fun [World] => Infinite (★ K) := by
  let i := Infinite.natEmbedding K
  eventually M =>
  have : Infinite (★ ℕ) := by
    constructor
    intro _
    have hi : Function.Injective (fun n : ★ ℕ => ☆n.succ) := by
      unfold Function.Injective
      transfer
      exact @Nat.succ.inj
    obtain ⟨x,h⟩ := Finite.surjective_of_injective hi 0
    transfer [h]
    exact x.succ_ne_zero h
  refine Infinite.of_injective (fun n : ★ ℕ => ☆(i n)) ?_
  unfold Function.Injective
  transfer
  exact i.injective

theorem poly_event (K : Type u) [Core.Fits.{u}] [Semiring K] :
    World.good.Eventually fun [M : World] =>
    ∀ [HasSemiring M K] (p : Polynomial (★ K)),
      ∃ q : ★ (Polynomial K), ∀ x : ★ K, ☆(q.eval x) = p.eval x := by
  eventually M =>
  intro _ p
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨q,hq⟩ := hp
    obtain ⟨s,hs⟩ := hr
    refine ⟨q+s, fun x => ?_⟩
    rw [eval_add, ← hq, ← hs]
    transfer
    exact eval_add
  | monomial n a =>
    refine ⟨☆(monomial ⬡(n : ★ ℕ) a), fun x => ?_⟩
    rw [eval_monomial]
    transfer
    simp

theorem closed_event (K : Type u) [Core.Fits.{u}] [Field K] [IsAlgClosed K] :
    World.good.Eventually fun [M : World] =>
    ∀ [HasField M K], IsAlgClosed (★ K) := by
  eventually M =>
  intro _
  have := ‡(infinite_event K)
  refine IsAlgClosed.of_exists_root _ fun p _ hp => ?_
  obtain ⟨q,hq⟩ := ‡(poly_event K) p
  obtain ⟨x,hx⟩ : ∃ x, p.eval x ≠ p.eval 0 := by
    by_contra! h
    have e : p = C (p.eval 0) := Polynomial.funext (by intro y; simpa using h y)
    exact (degree_pos_of_irreducible hp).not_ge (e ▸ degree_C_le)
  rw [← hq, ← hq] at hx
  obtain ⟨y,hy⟩ : ∃ y : ★ K, ☆(q.eval y) = 0 := by
    transfer [hx]
    refine IsAlgClosed.exists_root q ?_
    intro h
    rw [eq_C_of_degree_le_zero h.le] at hx
    simp at hx
  exact ⟨y, (hq y).symm.trans hy⟩

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
