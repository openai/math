module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Symbols
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Order.Extension.Well

/-!
# A schedule of optimizer requests

For elimination we give priority, one at a time, to optimizing scores.
Here is the syntax and ordering of the requests. This is an internal
component of the proof (not needed to state the elimination principle).
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac NNReal

variable {C : Ac} [Tensor C] (S : Symbols C) (I : C → Type)

/-- Request parameters other than the intersection bonus list. -/
structure Bid (A : C) where
  /-- Which degree. -/
  label : S.sym A
  /-- Coefficient for −rank. -/
  rate : ℝ
  /-- Coefficient for rank². -/
  bonus : ℝ
  positive : 0 < bonus

mutual
  /-- Syntax of a request on a wire. -/
  inductive Ask : C → Type
    | node {A} (bid : Bid S A) (n : ℕ)
      (wt : Fin n → ℝ≥0) (ref : Fin n → Ref A) : Ask A

  /-- A reference cut is a seed, a previous requested cut,
  or the result of one simple operation on a previous requested cut. -/
  inductive Ref : C → Type
    | seed {A} : I A → Ref A
    | direct {A} : Ask A → Ref A
    | pre {A B} : Mor A B → Ask B → Ref A
    | cyl {A} : Ask A → (B : C) → Ref (A ⊗ₒ B)
end

/-- All requests over all wires; coordinates for lexicographic optimization. -/
structure Query where
  wire : C
  ask : Ask S I wire

variable {S I} {A : C}

def Ask.bid (q : Ask S I A) : Bid S A :=
  match q with
  | .node b .. => b

def Ask.refs (q : Ask S I A) : List (ℝ≥0 × Ref S I A) :=
  match q with
  | .node _ _ w r => List.ofFn fun i => (w i, r i)

/-- Exhaustiveness of the schedule. -/
theorem Ask.exists_request (b : Bid S A) (l : List (ℝ≥0 × Ref S I A)) :
    ∃ q : Ask S I A, q.bid = b ∧ q.refs = l := by
  refine ⟨.node b l.length (fun i => l[i].1) (fun i => l[i].2), rfl, ?_⟩
  exact List.ofFn_get _

mutual
  private def Ask.height : {A : C} → Ask S I A → ℕ
    | _, .node _ _ _ r => Finset.univ.sup fun i => (r i).height

  private def Ref.height : {A : C} → Ref S I A → ℕ
    | _, .seed _ => 0
    | _, .direct q => q.height + 1
    | _, .pre _ q => q.height + 1
    | _, .cyl q _ => q.height + 1
end

private def shorter (q q' : Query S I) : Prop := q.ask.height < q'.ask.height

private instance : WellFounded (shorter (S := S) (I := I)) :=
  (measure fun q : Query S I => q.ask.height).wf

@[instance_reducible] def Query.order : LinearOrder (Query S I) :=
  WellFounded.wellOrderExtension shorter

attribute [instance] Query.order

instance : WellFoundedLT (Query S I) :=
  WellFounded.wellOrderExtension.wellFounded_lt shorter

private theorem lt_shorter {q q' : Query S I} (h : shorter q q') : q < q' :=
  Prod.Lex.left _ _ (WellFounded.rank_lt_of_rel h)

@[expose] def Ask.query (q : Ask S I A) : Query S I := ⟨_, q⟩

@[expose] def Ref.Before (r : Ref S I A) (q : Query S I) : Prop :=
  match r with
  | .seed _ => True
  | .direct p => p.query < q
  | .pre _ p => p.query < q
  | .cyl p _ => p.query < q

theorem Ask.refs_before (q : Ask S I A) (r : ℝ≥0 × Ref S I A) (hr : r ∈ q.refs) :
    r.2.Before q.query := by
  have h : r.2.height ≤ q.height := by
    cases q with
    | node _ _ _ f =>
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      rw [Ask.height]
      exact Finset.le_sup (f := fun i => (f i).height) (Finset.mem_univ i)
  obtain ⟨_, r⟩ := r
  change r.height ≤ _ at h
  change r.Before _
  cases r with
  | seed => trivial
  | direct | pre | cyl =>
    rw [Ref.height] at h
    exact lt_shorter h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
