module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Reprint
import Mathlib.Algebra.Colimit.Module

/-!
# Countable increasing chain in clear modules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Module DirectLimit

variable {E : Point} (A : ℕ → Chest E)
  (g : ∀ n, (A n).A →ₗ[E.R] (A (n+1)).A)

theorem bind (inj : ∀ n, Function.Injective (g n)) :
    ∃ (C : Chest E) (j : ∀ n, (A n).A →ₗ[E.R] C.A),
      (∀ n, Function.Injective (j n)) ∧
      (∀ n, (j (n+1)).comp (g n) = j n) ∧
      ∀ x, ∃ n y, j n y = x := by
  let X := fun n => (A n).A
  let f (n k) (h : n ≤ k) : X n →ₗ[E.R] X k :=
    Nat.leRec (motive := fun k _ => X n →ₗ[E.R] X k)
      LinearMap.id (fun {k} _ a => (g k).comp a) h
  have base (n) : f n n le_rfl = LinearMap.id := by simp [f]
  have step {n k} (h : n ≤ k) : f n (k+1) (Nat.le.step h) = (g k).comp (f n k h) := by
    unfold f
    rw [Nat.leRec_succ _ _ h]
  have fi {n k} (h : n ≤ k) : Function.Injective (f n k h) := by
    induction k, h using Nat.le_induction with
    | base => rw [base]; exact fun _ _ e => e
    | succ k h ih => rw [step h]; exact (inj k).comp ih
  let : DirectedSystem X (fun i k h => (f i k h : X i → X k)) := by
    constructor
    · intro i x
      rw [base]; rfl
    · intro k j i h l x
      induction k, l using Nat.le_induction with
      | base => rw [base]; rfl
      | succ k l ih => rw [step l,step (h.trans l)]; exact congrArg (g k) ih
  let j := Module.DirectLimit.of E.R ℕ X f
  have ji (n) : Function.Injective (j n) := by
    intro x y e
    obtain ⟨k,h,l⟩ := exists_eq_of_of_eq e
    exact fi h l
  let : Clear E (Module.DirectLimit X f) := by
    apply clear_elem
    intro x
    obtain ⟨n,y,rfl⟩ := exists_of x
    let eq := LinearEquiv.ofInjective (j n) (ji n)
    exact ⟨(j n).range, ⟨y,rfl⟩,
      clear_of_injective eq.symm.toLinearMap eq.symm.injective⟩
  refine ⟨⟨Module.DirectLimit X f⟩,j,ji,fun n => ?_, exists_of⟩
  ext x
  have e : j (n+1) (f n _ (Nat.le_succ n) x) = j n x := of_f
  rw [step le_rfl,base] at e
  exact e

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
