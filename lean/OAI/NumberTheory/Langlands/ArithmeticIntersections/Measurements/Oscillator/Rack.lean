module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Run

/-!
# Racks of surrounding polynomial gates

A stamp may carry extra Gate-like factors with their own literal ports.
This is to include arbitrary surrounding polynomial matrix gates of the
local theory in our notion of robustness. They need not be controlled
by a held symbol; like other stamp entries they can be open-label.

A rack is just a finite family; we organize reindexing so that empty
rack on the left (as in prepending offers) preserves the rack
definitionally. No external tag here: the rack is independent of the
small-leg choices in the rest of the stamp. The manuscript gate data are
literal ports at that gate's site.

A `Panel` differs from the extra `Gate` used in pricing estimates:
no external tag, Here condition at all scales. One can enforce it
everywhere (zero out exceptional scales).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {L L' : Type}

structure Panel (s : Scale) (p : ℕ) [Fact p.Prime] (L : Type) where
  time : ℝ
  src : Bundle s
  dst : Bundle s
  val : L → Block (Poly p Var) src dst

namespace Panel
variable (G : Panel s p L)

def range (i : s.ι) : Set (Poly p Var) := {P | ∃ l y x, P = G.val l i y x}

structure Legal (M : Osc p L) : Prop where
  src : G.src.At G.time
  dst : G.dst.At G.time
  grade : G.src.grade = G.dst.grade
  here : ∀ l i y x, M.Here G.time l (G.val l i y x)
  tame : Tame s G.range

abbrev pull (g : L' → L) : Panel s p L' :=
  { G with val := G.val ∘ g }

abbrev rename (e : Equiv.Perm Var) : Panel s p L :=
  { G with val := fun l i y x => MvPolynomial.rename e (G.val l i y x) }

end Panel

/-- Rack shape. -/
inductive Board where
  | nil
  | pack (I : Type) [Finite I]

namespace Board

def I : Board → Type
  | nil => Empty
  | pack I => I

instance finite (b : Board) : Finite b.I := by
  cases b <;> unfold I <;> infer_instance

def join (a b : Board) : Board :=
  match a with
  | nil => b
  | pack i => pack (i ⊕ b.I)

instance : IsEmpty nil.I := inferInstanceAs (IsEmpty Empty)

def span (a b : Board) : a.I ⊕ b.I ≃ (a.join b).I :=
  match a with
  | nil => Equiv.emptySum _ _
  | pack _ => Equiv.refl _

end Board

structure Rack (s : Scale) (p : ℕ) [Fact p.Prime] (L : Type) where
  board : Board
  cell : board.I → Panel s p L

namespace Rack
variable (R S : Rack s p L)

abbrev I := R.board.I

abbrev src : Bundle s := .pi (fun j : R.I => (R.cell j).src)
abbrev dst : Bundle s := .pi (fun j : R.I => (R.cell j).dst)

def val : L → Block (Poly p Var) R.src R.dst :=
  fun l i y x => ∏ᶠ j : R.I, (R.cell j).val l i (y j) (x j)

def Legal (M : Osc p L) : Prop := ∀ j, (R.cell j).Legal M

def Same : Prop := ∃ e : R.I ≃ S.I, ∀ j, R.cell j = S.cell (e j)

abbrev nil : Rack s p L := ⟨.nil, fun j => Empty.elim j⟩

def join : Rack s p L :=
  ⟨R.board.join S.board, Sum.elim R.cell S.cell ∘ (R.board.span S.board).symm⟩

def span : R.I ⊕ S.I ≃ (R.join S).I := R.board.span S.board

theorem cell_join (j) :
    (R.join S).cell (R.span S j) = Sum.elim R.cell S.cell j :=
  congrArg _ ((R.span S).symm_apply_apply j)

@[simp] theorem nil_join : nil.join S = S := rfl

abbrev map (f : Panel s p L → Panel s p L') : Rack s p L' :=
  ⟨R.board, fun j => f (R.cell j)⟩

abbrev pull (g : L' → L) := R.map (·.pull g)
abbrev rename (e : Equiv.Perm Var) := R.map (·.rename e)

end Rack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
