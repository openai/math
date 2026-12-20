module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten
public import Mathlib.Data.Fintype.Pi
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.GoodSplit

/-! # Distributing arbitrary finite tensors over stacks -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open Finset
universe u
variable {C : Sheet} [C.Tensor] {I : Type} [Fintype I] {γ : I → Type u} [∀ i, Finite (γ i)]

@[expose] public section
namespace TensorsAux

abbrev Build {α : Type u} [Finite α] (part : α → C.Ob) (total : C.Ob)
    (inc pr : α → C.Arr) : Prop :=
  ∃ s : C.Stack α, s.part = part ∧ s.total = total ∧ s.inc = inc ∧ s.pr = pr

omit [C.Tensor] in
theorem build_spec {α : Type u} [Finite α] {part : α → C.Ob} {total : C.Ob}
    {inc pr : α → C.Arr} (h : Build part total inc pr) :
    (∀ i, inc i :ₒ part i ⟶ total) ∧
    (∀ i, pr i :ₒ total ⟶ part i) ∧
    (∀ i, pr i ⊚ inc i = (part i).id) ∧
    (∀ ⦃i j⦄, i ≠ j → pr i ⊚ inc j = (part j).zero (part i)) ∧
    total.sumAll total (fun i => inc i ⊚ pr i) = total.id := by
  obtain ⟨s,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨s.inc_on, s.pr_on, s.pr_inc, fun {_ _} h => s.pr_inc_ne h, s.sum_inc_pr⟩


abbrev Recipe (C : Sheet) [C.Tensor] (I : Type) [Fintype I] :=
  ∀ (γ : I → Type u) [∀ i, Finite (γ i)] (s : ∀ i, C.Stack (γ i)),
    Build (α := ∀ i, γ i)
      (fun x => univ.ten fun i => (s i).part (x i))
      (univ.ten fun i => (s i).total)
      (fun x => univ.ten fun i => (s i).inc (x i))
      (fun x => univ.ten fun i => (s i).pr (x i))

theorem build : Recipe.{u} C I := by
  cases isEmpty_or_nonempty I
  · intro γ _ s
    refine ⟨unique _ 1, ?_⟩
    simp [Ob.id_one]
  refine GoodSplit.induction (fun I _ _ => Recipe.{u} C I) ?_ ?_ I
  · intro I _ _ γ _ s
    refine ⟨(s default).reindex (Equiv.piUnique γ), ?_⟩
    simp [univ_unique]
  · intro I J K _ _ _ _ _ _ hJ hK e he γ _ s
    obtain ⟨u, pu, tu, iu, ru⟩ := hJ _ (fun j => s (e (.inl j)))
    obtain ⟨v, pv, tv, iv, rv⟩ := hK _ (fun k => s (e (.inr k)))
    refine ⟨(u.tensor v).reindex (splitPi e γ), ?_⟩
    simp [pu, pv, tu, tv, iu, iv, ru, rv, he.ten]

end TensorsAux

open TensorsAux

/-- Tensor product decomposition for a small finite family of stacks. -/
def tensors (s : ∀ i, C.Stack (γ i)) : C.Stack (∀ i, γ i) where
  part x := univ.ten fun i => (s i).part (x i)
  total := univ.ten fun i => (s i).total
  inc x := univ.ten fun i => (s i).inc (x i)
  pr x := univ.ten fun i => (s i).pr (x i)
  inc_on := (build_spec (build γ s)).1
  pr_on := (build_spec (build γ s)).2.1
  pr_inc := (build_spec (build γ s)).2.2.1
  pr_inc_ne h := (build_spec (build γ s)).2.2.2.1 h
  sum_inc_pr := (build_spec (build γ s)).2.2.2.2

variable (s : ∀ i, C.Stack (γ i))

@[simp] theorem tensors_part (x : ∀ i, γ i) :
    (tensors s).part x = univ.ten fun i => (s i).part (x i) := rfl

@[simp] theorem tensors_total :
    (tensors s).total = univ.ten fun i => (s i).total := rfl

@[simp] theorem tensors_inc (x : ∀ i, γ i) :
    (tensors s).inc x = univ.ten fun i => (s i).inc (x i) := rfl

@[simp] theorem tensors_pr (x : ∀ i, γ i) :
    (tensors s).pr x = univ.ten fun i => (s i).pr (x i) := rfl

/-- Decomposition for tensor word. -/
@[reducible, simp] def word {α : Type u} [Finite α] (t : C.Stack α)
    (I : Type) [Fintype I] : C.Stack (I → α) :=
  tensors fun _ => t

end
end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
