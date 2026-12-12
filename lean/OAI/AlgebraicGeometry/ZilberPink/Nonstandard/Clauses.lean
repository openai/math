module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Binary-clause semantics for nonstandard proof search

To minimize logical infrastructure, our typed language will compile down
to one big sort of raw values with pairing, many unary function symbols,
and axioms which are just universally quantified clauses over two variables.
Think "Skolemization/definitional extension" plus coding of finite tuples.
This file sets up the raw substrate.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Raw

universe u v

/-- Raw universe for the standard model. -/
inductive Tree where
 | nil
 | pair (a b : Tree)
 | box (α : Type 8) (a : α)

namespace Tree

def left : Tree → Tree
  | pair a _ => a
  | _ => nil

def right : Tree → Tree
  | pair _ b => b
  | _ => nil

end Tree

/-- Raw signature: unit, pairing, pair projections, unary operations indexed by S. -/
structure Model (S : Type v) where
  R : Type u
  unit : R
  pair : R → R → R
  fst : R → R
  snd : R → R
  act : S → R → R

variable {S : Type v}

instance (m : Model S) : Inhabited m.R := ⟨m.unit⟩

def Model.Solid (m : Model S) : Prop :=
  ∀ x y, m.fst (m.pair x y) = x ∧ m.snd (m.pair x y) = y

inductive Tm (S : Type v)
 | x | y | unit
 | pair (a b : Tm S)
 | fst (a : Tm S)
 | snd (a : Tm S)
 | act (s : S) (a : Tm S)

def Model.eval (m : Model S) (x y : m.R) : Tm S → m.R
 | .x => x
 | .y => y
 | .unit => m.unit
 | .pair a b => m.pair (m.eval x y a) (m.eval x y b)
 | .fst a => m.fst (m.eval x y a)
 | .snd a => m.snd (m.eval x y a)
 | .act s a => m.act s (m.eval x y a)

/-- Clause (negatives as premises, positives as disjunction). -/
abbrev Clause (S : Type v) :=
  List (Tm S × Tm S) × List (Tm S × Tm S)

def Model.ClauseAt (m : Model S) (c : Clause S) (x y : m.R) : Prop :=
  (∀ ab ∈ c.1, m.eval x y ab.1 = m.eval x y ab.2) →
  ∃ ab ∈ c.2, m.eval x y ab.1 = m.eval x y ab.2

def Model.Has (m : Model S) (c : Clause S) : Prop :=
  ∀ x y, m.ClauseAt c x y

/-- Countable saturation for instances of atomic formulas.
Think of a family of definable subsets of the universe. -/
def Model.Saturated (m : Model S) : Prop :=
  ∀ (a b : ℕ → Tm S) (p : ℕ → m.R),
    (∀ k : ℕ, ∃ x, ∀ i < k, m.eval x (p i) (a i) = m.eval x (p i) (b i)) →
    ∃ x, ∀ i, m.eval x (p i) (a i) = m.eval x (p i) (b i)

abbrev Sym := Tree → Tree

def standard : Model Sym where
  R := Tree
  unit := .nil
  pair := .pair
  fst := .left
  snd := .right
  act s := s

def Model.big (m : Model.{0} S) : Model.{9} S where
  R := ULift m.R
  unit := .up m.unit
  pair x y := .up (m.pair x.down y.down)
  fst x := .up (m.fst x.down)
  snd x := .up (m.snd x.down)
  act s x := .up (m.act s x.down)

end Raw

open Raw Filter

/-- Our models indexed also by the standard one. -/
class inductive World where
 | std
 | small (m : Model.{0} Sym) (solid : m.Solid)

namespace World

def raw : World → Model.{9} Sym
  | .std => standard
  | .small m _ => m.big

theorem solid (w : World) : w.raw.Solid := by
  cases w with
  | std => exact fun _ _ => ⟨rfl,rfl⟩
  | small m hm =>
    exact fun x y => ⟨congrArg ULift.up (hm x.down y.down).1,
      congrArg ULift.up (hm x.down y.down).2⟩

/-- Agreement condition: enforced by finitely many true clauses. -/
def sound : Filter World where
  sets := { p | ∃ cs : List (Clause Sym), (∀ c ∈ cs, standard.Has c) ∧
                                   ∀ w : World, (∀ c ∈ cs, w.raw.Has c) → w ∈ p }
  univ_sets := ⟨[], by simp, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨cs,h,h'⟩ k => ⟨cs,h,fun _ hw => k (h' _ hw)⟩

  inter_sets := by
    rintro _ _ ⟨cs,h,h'⟩ ⟨ds,k,k'⟩
    exact ⟨cs ++ ds, fun c hc => (List.mem_append.mp hc).elim (h c) (k c),
      fun w hw => ⟨h' w fun c hc => hw c (List.mem_append.mpr (.inl hc)),
                   k' w fun c hc => hw c (List.mem_append.mpr (.inr hc))⟩⟩

theorem std_of {P : World → Prop} (h : ∀ᶠ w in sound, P w) : P .std :=
  let ⟨_,hcs,h'⟩ := h
  h' _ hcs

theorem clause (c : Clause Sym) (h : standard.Has c) :
    ∀ᶠ w in sound, w.raw.Has c :=
  ⟨[c], by simpa using h, fun _ hw => hw c (by simp)⟩

/-- Enlargeable condition: enforced by finitely many true clauses plus saturation. -/
def good : Filter World :=
  sound ⊓ principal {w | w.raw.Saturated}

theorem good_le : good ≤ sound := inf_le_left

theorem saturated : ∀ᶠ w in good, w.raw.Saturated :=
  mem_of_superset (mem_inf_of_right (mem_principal_self _)) (fun _ h => h)

end World
