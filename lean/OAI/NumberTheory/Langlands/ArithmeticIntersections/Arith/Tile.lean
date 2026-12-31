module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Radix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Operators with shift towers; tiled torsion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Tiling

variable {A : Ac.{0}} {V W : A}

/-- W-columns shifting forward on V, wrapping via R. -/
structure Rack (n : ℕ) (S : Mor V V) (R : Mor W W) where
  col : Fin (n+1) → Mor W V
  row : Fin (n+1) → Mor V W
  orth (i j) : col i ≫ₐ row j = if i = j then aid _ else 0
  total : ∑ i, row i ≫ₐ col i = aid _
  advance (i : Fin n) : col i.castSucc ≫ₐ S = col i.succ
  wrap : col (Fin.last n) ≫ₐ S = R ≫ₐ col 0

/-- Towers of all heights. -/
def Tiles (S : Mor V V) : Prop :=
  ∀ n : ℕ, ∃ W : A, ∃ R : Mor W W, Nonempty (Rack n S R)

/-- Towers of all heights with wrapping operator itself tiled. -/
def Tiles₂ (S : Mor V V) : Prop :=
  ∀ n : ℕ, ∃ W : A, ∃ R : Mor W W, Nonempty (Rack n S R) ∧ Tiles R

theorem Tiles₂.tiles {S : Mor V V} (h : Tiles₂ S) : Tiles S := by
  intro n
  obtain ⟨W,r,e,-⟩ := h n
  exact ⟨W,r,e⟩

end Tiling

namespace Radix
open Tiling

variable (r : R.Radix)

def bin (t : ℝ) {V : R.C} (S : Mor V V) : Mor V (r.l t ⊗ₒ V) :=
  r.turn t V - S ≫ₐ r.rise t V

/-- Tiled torsion: binomial presentation of width one with a tower operator.
For applications of lifted letters in despecialization. -/
def Tiled (T : R.C) : Prop :=
  ∃ V : R.N, ∃ S : Mor V V, Tiles₂ S ∧
    ∃ q : Mor (r.l 1 ⊗ₒ R.nObj V) T,
      ShortExactA (r.bin 1 (R.nObj.map S)) q

/-- Binomial presentation, with invertibility and diffuseness. -/
structure Sheet (t : ℝ) (T : R.C) where
  V : R.N
  S : Mor (R.nObj V) (R.nObj V)
  iso : S.IsIso
  diffuse : (S ▷ₐ R.nObj V - R.nObj V ◁ₐ S).IsIso
  q : Mor (r.l t ⊗ₒ R.nObj V) T
  seq : ShortExactA (r.bin t S) q

variable {r} {T : R.C} {k : ℕ}

abbrev Sheet.obj {t : ℝ} (L : Sheet r t T) : R.C := R.nObj L.V

/-- Lifted column for an endomorphism, tested after the reference transition. -/
structure Letter (L : Sheet r (k : ℝ) T) (x : Mor T T) where
  part : Fin k → Mor L.obj (r.l 1 ⊗ₒ L.obj)
  comm (j) : L.S ≫ₐ part j = part j ≫ₐ r.l 1 ◁ₐ L.S
  recovers : r.rise k L.obj ≫ₐ L.q ≫ₐ x =
    (∑ j : Fin k, part j ≫ₐ r.digit 1 k j.val ▷ₐ L.obj) ≫ₐ L.q

end Radix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
