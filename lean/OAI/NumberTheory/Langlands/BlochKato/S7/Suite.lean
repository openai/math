module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Desk.Optimizer
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Regular

/-!
# Proximal optimizer, grid regularity, recovery

Specifications for Paper 9, end S6 and S7.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set Filter Topology Section
open scoped ENNReal NNReal

variable {D : DivSys} {F : Fam D}

def whole (M : F.Model) (a b : ℝ≥0) : Desk F.Generic where
  ok := F.Good
  neat := F.Regular
  fee i x := (M.charge i x).toReal
  ax := M.axis
  a := a
  b := b

def window (M : F.Model) (a b : ℝ≥0) {x y : F.Generic} (h : x ≤ y) :
    Desk (RankIcc h) where
  ok z := F.Good z.val
  neat z := F.Regular z.val
  fee i z := M.chargesOn x z.val i
  ax i := (M.axis i).slice' h
  a := a
  b := b

/-- Raw suffix energy; argument a good cut. -/
def suffixEnergy (M : F.Model) (a b : ℝ≥0) (x : F.Generic) : ℝ≥0∞ :=
  cellFuel F.Good ((whole M a b).d none) (le_top (a := x))

/-- Upper recovery at a cut from bounded *one-sided* energy. -/
def Recovery (M : F.Model) (a b : ℝ≥0) : Prop :=
  ∀ ⦃u : ℕ → F.Generic⦄ ⦃x⦄, Tendsto u atTop (𝓝 x) →
    (∀ n, F.Good (u n)) →
    (∃ C : ℝ, ∀ i n, |(M.charge i (u n)).toReal| ≤ C) →
    (∃ K : ℝ≥0, ∀ n, suffixEnergy M a b (u n) ≤ K) →
    F.Good x ∧ ∀ i, limsup (fun n => M.charge i (u n)) atTop ≤ M.charge i x

structure Package (M : F.Model) (a b : ℝ≥0) : Prop where
  good_iff (x) : F.Good x ↔ F.Actual x ∧ ∀ i, M.charge i x ≠ ⊥
  charge_ne_top (i x) : M.charge i x ≠ ⊤
  raw (i) : Calculus F.Good ((whole M a b).d i)
  interval {x y} (h : x ≤ y) (hx : F.Good x) (hy : F.Good y) (i) :
    Calculus (window M a b h).ok ((window M a b h).d i)
  prox (hm : M.FiniteChi) : (whole M a b).Notice
  prox_cell (hm : M.FiniteChi) {x y} (c : F.Cell x y) : (window M a b c.le).Notice
  recover (hm : M.FiniteChi) : Recovery M a b

def Suite (F : Fam D) : Prop :=
  ∀ (M : F.Model) {a b : ℝ≥0}, 0 < a → 0 < b → Package M a b

end OAI.NumberTheory.Langlands.BlochKato.S7
