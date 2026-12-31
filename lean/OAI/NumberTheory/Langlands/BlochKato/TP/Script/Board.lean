module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Rect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridScalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Lens
public import OAI.NumberTheory.Langlands.CopyArrays
public import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Boards

Script positive-primitive data on a rectangle grid, with elliptic-column
predicates. `Witness` is an actor realization property. `Environment`
(next file) packages pairs used for length comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

section
variable {α P : Type} [AddCommGroup P]

/-- Insert a budget on a single axis. -/
def axial (i : α) : P →+ (α → P) := by classical exact AddMonoidHom.single (fun _ => P) i

theorem axial_eq [DecidableEq α] (i : α) (p : P) : axial i p = Pi.single i p := by
  simp only [axial, AddMonoidHom.single_apply]
  congr!

@[simp] theorem axial_self (i : α) (p : P) : axial i p i = p := by
  classical
  simp [axial_eq]

@[simp] theorem axial_of_ne {i j : α} (h : j ≠ i) (p : P) : axial i p j = 0 := by
  classical
  simp [axial_eq, h]

theorem axial_mono [PartialOrder P] (i : α) : Monotone (axial (P := P) i) := by
  intro p q hpq j
  rcases eq_or_ne j i with rfl | h
  · simpa using hpq
  · simp [h]
end

/-- Grid with lanes designating tuples on an elliptic column. -/
structure Board (C : Ac.{0}) [Abel C] (α P V : Type)
    [AddCommGroup P] [Lattice P] where
  grid : Grid C (α → P)
  lane : α → (l : Lens V) → (p : α → P) → Sb (copies l.Index (grid.obj p))

namespace Board

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  (b : Board C α P V)

def col (i : α) (l : Lens V) (p : α → P) (x : l.Index → El (b.grid.obj p)) : Prop :=
  bipro.tuple x ∈ b.lane i l p

/-- Same tuple set seen in ambient space. -/
def lineAt (i : α) (l : Lens V) (p : α → P) : Set (l.Index → b.grid.Space) :=
  {z | ∃ x, b.col i l p x ∧ ∀ j, b.grid.incl p (x j) = z j}

/-- The global column predicate. -/
def line (i : α) (l : Lens V) (x : l.Index → b.grid.Space) : Prop :=
  ∃ p, x ∈ b.lineAt i l p

variable [Scalar C] [Measured C] [Division] [TorsionData]
  [Module ℝ P] [Poles P] [AddCommGroup V] [Module Torsion.P V]

/-- Rectangle, length, and column axioms. In the last two clauses `ls` may be empty. -/
structure Valid (h : V → ℝ) : Prop where
  rect : b.grid.Rect
  col_inc (i) (l : Lens V) (hl : l.Valid) {p q} (hpq : p ≤ q) (x) :
    b.col i l q (fun j => b.grid.inc hpq (x j)) ↔ b.col i l p x
  rank (i) (l : Lens V) (hl : l.Valid) (p) :
    (len C).sb (b.lane i l p) = vol (p - axial i (strip (l.cost h)))
  detect (i) (l : Lens V) (hl : l.Valid) (p x) :
    b.col i l p x → (∀ j, x (.inl j) = 0) → x = 0
  trace (i) (l : Lens V) (hl : l.Valid) (p) (hp : 2 * l.cost h < width (p i)) (x) :
    ∃ y : Bool → l.Index → El (b.grid.obj p), (∀ j, b.col i l p (y j)) ∧
      (∑ j, y j (.inl j)) = x
  vanish (i p) {ι : Type} [Fintype ι] [DecidableEq ι]
      (ls : ι → Lens V) (hs : ∀ j, (ls j).Valid) :
    VanishLaw (fun l => b.col i l p) ls
  hit (i p) {ι : Type} [Fintype ι] [DecidableEq ι]
      (ls : ι → Lens V) (hs : ∀ j, (ls j).Valid) (l : Lens V) (hl : l.Valid) :
    HitLaw (fun l => b.col i l p) ls l

/-- Actor witness property with solutions in `S`.

A finite request has variables `J`, homogeneous equation rows `K`, tuple
tests `L`, and a designated variable. Each variable has its own budget `p`.
If the designated projection of the solution set is nonzero after arbitrarily
small simultaneous increases of the budgets, get commuting actors obeying the
equations and tuple tests, shifting by the original sharper budgets, with the
designated actor injective. Actor choices **across requests** must commute.
-/
structure Witness (S : Set b.grid.Actor) : Prop where
  comm : ∀ a ∈ S, ∀ a' ∈ S, Commute a a'
  solve {J K L : Type} [Fintype J] [Finite K] [Finite L]
      (p : J → α → P) (a : K → J → K0)
      (i : L → α) (l : L → Lens V) (s : (u : L) → (l u).Index → J)
      (j₀ : J) (hl : ∀ u, (l u).Valid) :
    (∀ ε : ℝ, 0 < ε → ∃ x : J → b.grid.Space,
      (∀ j, x j ∈ b.grid.wire (p j + fun _ => strip ε)) ∧
      (∀ k, ∑ j, a k j • x j = 0) ∧
      (∀ u, b.line (i u) (l u) (fun t => x (s u t))) ∧
      x j₀ ≠ 0) →
    ∃ f : J → b.grid.Actor, (∀ j, f j ∈ S) ∧
      (∀ j, (f j).Shifts (p j)) ∧
      (∀ k, ∑ j, a k j • f j = 0) ∧
      (∀ u x, b.line (i u) (l u) (fun t => f (s u t) x)) ∧
      Function.Injective (f j₀)

def Witnessed : Prop := ∃ S, b.Witness S

end Board
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
