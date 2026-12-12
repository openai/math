module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Question
public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Terms

/-!
# Coding raw clauses in the coherent logic of OAI.NumberTheory.Transcendence.PeriodRelations.Henkin
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Raw.InLogic

open OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic

def L : Sig where
  I := Unit
  Op _ _ := ℕ

def i : L.I := ()

def z : L.Op [] i := (0 : ℕ)
def p : L.Op [i,i] i := (0 : ℕ)
def f : L.Op [i] i := (0 : ℕ)
def g : L.Op [i] i := (1 : ℕ)
def a (n : ℕ) : L.Op [i] i := n+2

def model (M : Str L) : Model ℕ where
  R := M.X i
  unit := M.op z .nil
  pair x y := M.op p (.cons x (.cons y .nil))
  fst x := M.op f (.cons x .nil)
  snd x := M.op g (.cons x .nil)
  act n x := M.op (a n) (.cons x .nil)

def str (m : Model.{0} ℕ) : Str L where
  X _ := m.R
  op := by
    intro Γ _
    change ℕ → Tup _ Γ → _
    exact match Γ with
    | [] => fun _ _ => m.unit
    | [_] => fun
      | 0, xs => m.fst xs.head
      | 1, xs => m.snd xs.head
      | n+2, xs => m.act n xs.head
    | _ :: _ :: _ => fun _ xs => m.pair xs.head xs.tail.head

lemma model_str (m : Model.{0} ℕ) : model (str m) = m := rfl

abbrev Γ : L.Ctx := [i,i]

def term : Tm ℕ → Term L (Var Γ) i
  | .x => .var ⟨0,rfl⟩
  | .y => .var ⟨1,rfl⟩
  | .unit => .op z .nil
  | .pair s t => .op p (.cons (term s) (.cons (term t) .nil))
  | .fst t => .op f (.cons (term t) .nil)
  | .snd t => .op g (.cons (term t) .nil)
  | .act n t => .op (a n) (.cons (term t) .nil)

def atom (b : Tm ℕ × Tm ℕ) : Atom L (Var Γ) :=
  .eq (term b.1) (term b.2)

def alt (b : Tm ℕ × Tm ℕ) : Alt L Γ :=
  ⟨[],[atom b]⟩

def law (c : Clause ℕ) : Law L :=
  ⟨Γ,c.1.map atom,c.2.map alt⟩

lemma term_eval (M : Str L) (xs : Tup M.X Γ) (t : Tm ℕ) :
    (term t).eval M xs.atVar = (model M).eval xs.head xs.tail.head t := by
  induction t <;>
    simp only [term, Term.eval_op, Tup.map_cons, Tup.map_nil, *] <;>
    rfl

lemma atom_holds (M : Str L) (xs : Tup M.X Γ) (b) :
    (atom b).Holds M xs.atVar ↔
      (model M).eval xs.head xs.tail.head b.1 = (model M).eval xs.head xs.tail.head b.2 := by
  erw [atom, Atom.holds_eq, term_eval, term_eval]
  exact Iff.rfl

lemma alt_sat (M : Str L) (xs : Tup M.X Γ) (b) :
    (∃ y, M.sat (alt b).post (Tup.append y xs)) ↔
      (model M).eval xs.head xs.tail.head b.1 = (model M).eval xs.head xs.tail.head b.2 := by
  change (∃ _ : Tup M.X [], M.sat [atom b] xs) ↔ _
  have : Nonempty (Tup M.X []) := ⟨.nil⟩
  simp [atom_holds]

lemma law_obeys (M : Str L) (c) :
    M.Obeys (law c).rule ↔ (model M).Has c := by
  change (∀ xs : Tup M.X Γ,
    (∀ a ∈ c.1.map atom, a.Holds M xs.atVar) →
    ∃ b ∈ c.2.map alt, ∃ y, M.sat b.post (Tup.append y xs)) ↔ _
  simp only [List.forall_mem_map, exists_mem_map, alt_sat, atom_holds]
  exact ⟨fun h x y => h (.cons x (.cons y .nil)), fun h xs => h _ _⟩

def mem (ls : List (Law L)) : Thy L := fun l => l ∈ ls

lemma inconsistent (cs : List (Clause ℕ)) :
    ¬ Consistent.{0} cs ↔ ∀ M : Str L, ¬ M.Models (mem (cs.map law)) := by
  simp only [Str.Models, mem, List.forall_mem_map, law_obeys]
  exact ⟨fun h M hM => h ⟨model M,hM⟩, fun h ⟨m,hm⟩ => h (str m) hm⟩

end Raw.InLogic
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
