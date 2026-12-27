module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StableRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Verdict

/-!
# What bringing into focus should give
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat
open scoped Classical

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {G : Grid (End X)}
variable {D : Type*} [Category* D] [Abelian D] [Length D] {Y : D}

/-- Two options on the weft: tuning (rescaling and calibration),
or given a phase and transitivity there. -/
def Weft.Seek (W : Weft G) (p : Nat.Primes) : Option (Phase p) → Prop
  | none => Nonempty (Tuning p W)
  | some q => W.TransitiveAt p q

variable {I : Type} [Fintype I]

/-- New system at a single configuration, graded, preserving
unit tests, offering a phase: all its representative widths
have translations with the monomial vanishing law. -/
structure Focus (p : Nat.Primes) (N₀ : Net I X) (N : Net I Y) (q : Phase p) : Prop where
  c_eq : N.c = N₀.c
  units (t : Term I) (m : Cell I) :
    IsUnit ((N₀.eval t).entry m m) → IsUnit ((N.eval t).entry m m)
  pos : 0 < len Y
  killed : ((p : ℕ) : End Y) = 0
  graded : N.Graded
  translation (h : ℝ) :
    0 < h → phase p h = q → ∃ tr : Translation N h h, ∀ e, tr.Thin e

/-- A test to carry along. -/
inductive Aim (I : Type) [Fintype I] where
  | low (t : Term I) (s : Finset (Cell I))
  | high (t : Term I) (m : Cell I)

/-- Higher is better. -/
def Aim.score (a : Aim I) (N : Net I X) : ℝ :=
  match a with
  | .low t s => -((N.eval t).boxRank s s / len X)
  | .high t m => stableRank ((N.eval t).entry m m) / len X

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
