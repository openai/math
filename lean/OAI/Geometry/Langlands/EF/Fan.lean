module

public import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Fan-out constraints as permutation constraints

A repeated-index tensor diagonal (all bits in each fiber agree) may also be
imposed by requiring invariance under a permutation.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

private theorem existsCycle (X : Type) [Finite X] :
    ∃ σ : Equiv.Perm X, ∀ {α : Type} (x : X → α),
      (∀ i, x (σ i) = x i) → ∀ i j, x i = x j := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨σ, h, -⟩ := Finset.exists_cycleOn (Finset.univ : Finset X)
  refine ⟨σ, fun x he i j => ?_⟩
  have e (n : ℕ) : x ((σ ^ n) j) = x j := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, he, ih]
  obtain ⟨n, -, h⟩ := h.exists_pow_eq (Finset.mem_univ j) (Finset.mem_univ i)
  rw [← h]
  exact e n

theorem exists_fiber_fan {I J : Type} [Finite J] (r : J → I) :
    ∃ σ : Equiv.Perm J, ∀ {α : Type} (x : J → α),
      ((∀ j, x (σ j) = x j) ↔ ∀ j k, r j = r k → x j = x k) := by
  choose s hs using fun i => existsCycle {j // r j = i}
  let e := Equiv.sigmaFiberEquiv r
  let σ := e.symm.trans ((Equiv.sigmaCongrRight s).trans e)
  have hσ (i : I) (j : {j // r j = i}) : σ j.val = (s i j).val := by
    change σ (e ⟨i,j⟩) = _
    unfold σ
    rw [Equiv.trans_apply, e.symm_apply_apply]
    rfl
  refine ⟨σ, fun x => ⟨fun h j k hjk => ?_, fun h j => h _ _ ?_⟩⟩
  · refine hs (r k) (fun y => x y.val) ?_ ⟨j,hjk⟩ ⟨k,rfl⟩
    exact fun y => by rw [← hσ, h]
  · have := hσ (r j) ⟨j,rfl⟩
    rw [show σ j = _ from this]
    exact (s (r j) ⟨j,rfl⟩).property

theorem exists_fan {I J : Type} [Finite I] [Finite J] (r : J → I) :
    ∃ σ : Equiv.Perm (I ⊕ J), ∀ {α : Type} (x : I → α) (y : J → α),
      ((∀ k, Sum.elim x y (σ k) = Sum.elim x y k) ↔ y = x ∘ r) := by
  obtain ⟨σ,h⟩ := exists_fiber_fan (Sum.elim id r)
  refine ⟨σ, fun x y => (h _).trans ⟨fun e => ?_, fun e => ?_⟩⟩
  · funext j
    exact e (.inr j) (.inl (r j)) rfl
  · have f : Sum.elim x y = x ∘ Sum.elim id r := by
      subst y
      exact funext (fun | .inl _ => rfl | .inr _ => rfl)
    rw [f]
    exact fun j k h => congrArg x h

end OAI.Geometry.Langlands.EF
