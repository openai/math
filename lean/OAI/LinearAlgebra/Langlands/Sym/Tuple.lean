module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic

/-! Tuple presentation of `Sym`. -/

@[expose] public section
noncomputable section

namespace OAI.LinearAlgebra.Langlands.Sym
open scoped _root_.Sym

variable {α : Type*} {n : ℕ}

/-- Multiset underlying a tuple. -/
def ofTuple (f : Fin n → α) : Sym α n :=
  ⟨Finset.univ.val.map f, by simp⟩

theorem coe_ofTuple (f : Fin n → α) :
    (ofTuple f : Multiset α) = Finset.univ.val.map f := rfl

theorem ofTuple_surjective : Function.Surjective (@ofTuple α n) := by
  rintro ⟨s, h⟩
  induction s using Quotient.inductionOn with
  | _ l =>
    change l.length = n at h
    subst n
    exact ⟨l.get, Subtype.ext ((Fin.univ_val_map _).trans
      (congrArg ((↑) : List α → Multiset α) (List.ofFn_get l)))⟩

@[simp] theorem ofTuple_perm (f : Fin n → α) (e : Equiv.Perm (Fin n)) :
    ofTuple (f ∘ e) = ofTuple f := by
  apply Subtype.ext
  change (ofTuple (f ∘ e) : Multiset α) = (ofTuple f : Multiset α)
  rw [coe_ofTuple, coe_ofTuple, Fin.univ_val_map, Fin.univ_val_map]
  exact Quotient.sound (e.ofFn_comp_perm f)

theorem count_ofTuple [DecidableEq α] (f : Fin n → α) (a : α) :
    Multiset.count a (ofTuple f : Multiset α) = Fintype.card {i // f i = a} := by
  rw [coe_ofTuple, Multiset.count_map, Fintype.card_subtype]
  simp only [eq_comm (a := a)]
  rfl

theorem ofTuple_eq_iff {f g : Fin n → α} :
    ofTuple f = ofTuple g ↔ ∃ e : Equiv.Perm (Fin n), g ∘ e = f := by
  classical
  constructor
  · intro h
    let e (a : α) : {i // f i = a} ≃ {i // g i = a} :=
      Fintype.equivOfCardEq (by rw [← count_ofTuple f a, ← count_ofTuple g a, h])
    exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩
  · rintro ⟨e, rfl⟩
    exact ofTuple_perm ..

end OAI.LinearAlgebra.Langlands.Sym
