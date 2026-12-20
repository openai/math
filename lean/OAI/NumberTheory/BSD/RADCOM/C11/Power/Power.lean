module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Tensor

/-!
# Power filtrations under good splits

Peeling the head: the power filtration is literally the lex product
(up to reindexing), and its thin counterpart the tensor product.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Finset

variable {C : Sheet} [C.Tensor] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {e : J ⊕ K ≃ I}

namespace Stack
variable {γ : I → Type*} [∀ i, Finite (γ i)] (s : ∀ i, C.Stack (γ i))

theorem tensors_unique [Unique I] :
    tensors s = (s default).reindex (Equiv.piUnique γ) := by
  refine Stack.ext (funext fun _ => ?_) ?_ (funext fun _ => ?_) (funext fun _ => ?_) <;>
    simp [univ_unique]

theorem tensors_good (h : GoodSplit e) :
    tensors s =
      ((tensors fun j => s (e (.inl j))).tensor
        (tensors fun k => s (e (.inr k)))).reindex (splitPi e γ) := by
  refine Stack.ext (funext fun _ => ?_) ?_ (funext fun _ => ?_) (funext fun _ => ?_) <;>
    simp [h.ten]

end Stack

namespace Slice

theorem lexList_singleton (s : C.Slice) : lexList [s] = s := by rw [lexList]; simp

theorem lexList_unique [Unique I] (s : I → C.Slice) :
    lexList (univ.toList.map s) = s default := by
  rw [univ_unique, toList_singleton, List.map_singleton, lexList_singleton]

theorem lexList_good [Nonempty K] (s : I → C.Slice) (h : GoodSplit e) :
    lexList (univ.toList.map s) =
      (lexList (univ.toList.map fun j => s (e (.inl j)))).lex
        (lexList (univ.toList.map fun k => s (e (.inr k)))) := by
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h.card
  rw [h.list, List.map_append, List.map_map, List.map_map,
    univ_unique, toList_singleton, List.map_singleton, List.singleton_append, lexList]
  simp [univ_nonempty.ne_empty, lexList_singleton, Function.comp_def]

end Slice

namespace Fil
variable {γ : Type} [Finite γ] (f : C.Fil γ)

section
variable (I)
theorem power_base : (f.power I).base = (univ.ten fun _ : I => f.base) := rfl
theorem power_gr : (f.power I).gr = (univ.ten fun _ : I => f.gr) := rfl
theorem power_stack : (f.power I).stack = f.stack.word I := rfl
theorem thin_base : (f.thin I).base = (univ.ten fun _ : I => f.base) := rfl
theorem thin_gr : (f.thin I).gr = (univ.ten fun _ : I => f.gr) := rfl
theorem thin_stack : (f.thin I).stack = f.stack.word I := rfl

theorem power_unique [Unique I] :
    f.power I = f.reindex (Equiv.piUnique _) := by
  refine Fil.ext ?_ (funext fun x => ?_) (Stack.tensors_unique _)
  · simp [power_base, univ_unique]
  · exact Slice.lexList_unique _

theorem thin_unique [Unique I] :
    f.thin I = f.reindex (Equiv.piUnique _) := by
  refine Fil.ext ?_ (funext fun x => ?_) (Stack.tensors_unique _)
  · simp [thin_base, univ_unique]
  · simp [thin, univ_unique]
end

theorem power_good [Nonempty K] (h : GoodSplit e) :
    f.power I = ((f.power J).lex (f.power K)).reindex (splitPi e _) :=
  Fil.ext (h.ten (fun _ => f.base))
    (funext fun x => Slice.lexList_good (fun i => f.cell (x i)) h)
    (Stack.tensors_good (fun _ => f.stack) h)

theorem thin_good (h : GoodSplit e) :
    f.thin I = ((f.thin J).tensor (f.thin K)).reindex (splitPi e _) :=
  Fil.ext (h.ten (fun _ => f.base))
    (funext fun x => h.ten (fun i => f.cell (x i)))
    (Stack.tensors_good (fun _ => f.stack) h)

variable {f} [C.Biexact] [C.Reg]

/-- Comparison between rectangular cells and lex power, over identities. -/
theorem Valid.over_power (hf : f.Valid) :
    ∀ (I : Type) [Fintype I] [Nonempty I],
      (f.thin I).Over (f.power I) (f.thin I).base.id (f.thin I).gr.id := by
  refine GoodSplit.induction _ ?_ ?_
  · intro I _ _
    rw [power_unique, thin_unique]
    exact (hf.reindex _).over_id
  · intro I J K _ _ _ _ _ _ hj hk e he
    rw [power_good _ he, thin_good _ he]
    have h := hj.tensor hk
    rw [← Ob.id_mul, ← Ob.id_mul] at h
    have k := (hj.tgt.over_lex hk.tgt).comp h
    erw [Arr.id_comp h.arr.tgt, Arr.id_comp h.gr.tgt] at k
    exact k.reindex _

theorem Valid.power (hf : f.Valid) (I : Type) [Fintype I] [Nonempty I] : (f.power I).Valid :=
  (hf.over_power I).tgt

theorem Valid.thin (hf : f.Valid) (I : Type) [Fintype I] [Nonempty I] : (f.thin I).Valid :=
  (hf.over_power I).src

theorem Chainable.power [C.Rectangle] (hf : f.Chainable) :
    ∀ (I : Type) [Fintype I] [Nonempty I], (f.power I).Chainable := by
  refine GoodSplit.induction _ ?_ ?_
  · intro I _ _
    rw [power_unique]
    exact hf.reindex _
  · intro I J K _ _ _ _ _ _ hj hk e he
    rw [power_good _ he]
    exact (hj.lex hk).reindex _

end Fil
end OAI.NumberTheory.BSD.RADCOM.Sheet
