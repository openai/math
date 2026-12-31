module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Canopy
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Reader and generation interface

The reader promotes a width-`w` piece to width `w+e`. It is a join-preserving
homogeneous operator, commuting with shifts, available even for increments on a
single axis and dominating shifts. `Rich` expresses availability of splittings
among a palette of shifts (visible effective-principal divisors).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

structure Reader (C : Canopy) where
  read : Width → sSupHom C.Crown C.Crown
  homogeneous (e) : Homogeneous (read e) e
  comm (e p x) : read e (C.shift p x) = C.shift p (read e x)
  dominates (p) : C.shift p ≤ (read (C.wt p) : C.Crown → C.Crown)

variable {C : Canopy}

namespace Reader

variable (R : Reader C)

/-- Natural families: promotion of any nonnegative increment stays inside the family. -/
def Natural (x : C.Crown) : Prop := ∀ ⦃e⦄, 0 ≤ e → R.read e x ≤ x

/-- Two shifts of same weight split a larger promotion at `e`. -/
def Splits (p q : C.P) (w e : Width) : Prop :=
  ∀ x, R.read e x ≤
    C.shift p (R.read (e-w) x) ⊔ C.shift q (R.read (e-w) x)

variable {R} {x : C.Crown}

theorem Natural.shift_le (h : R.Natural x) (p) : C.shift p x ≤ x :=
  (R.dominates p x).trans (h (C.nonneg p))

@[simp] theorem natural_shift (p) : R.Natural (C.shift p x) ↔ R.Natural x := by
  simp only [Natural, Reader.comm, C.shift_le_shift]

theorem natural_iSup {ι : Sort*} {y : ι → C.Crown} (h : ∀ i, R.Natural (y i)) :
    R.Natural (⨆ i, y i) := by
  intro e he; rw [map_iSup]
  exact iSup_mono fun i => h i he

theorem natural_iInf {ι : Sort*} {y : ι → C.Crown} (h : ∀ i, R.Natural (y i)) :
    R.Natural (⨅ i, y i) := by
  intro e he
  exact le_iInf fun i => ((OrderHomClass.mono (R.read e)) (iInf_le y i)).trans (h i he)

end Reader

/-- Effective-principal divisors visible as canopy shifts. Not required to
exhaust shifts; allows transferring generation expressions to a corner. -/
structure Palette (C : Canopy) (D : DivSys) where
  ink : D.pr → C.P
  zero : ink 0 = 0
  add {p q} (hp : 0 ≤ p) (hq : 0 ≤ q) : ink (p+q) = ink p + ink q
  wt {p} (hp : 0 ≤ p) : C.wt (ink p) = D.deg p

attribute [simp] Palette.zero

namespace Palette

variable {D : DivSys} (A : Palette C D)

/-- Visible splitting pair for each axis and each positive step, working simultaneously
at all admissible increments. -/
def Rich (R : Reader C) : Prop :=
  ∀ (i : Bool) {a : ℝ}, 0 < a →
  ∃ p q : D.pr, 0 ≤ p ∧ 0 ≤ q ∧ D.deg p = wp i a 0 ∧ D.deg q = wp i a 0 ∧
  ∀ {e}, 0 ≤ e → 2*a < e i → R.Splits (A.ink p) (A.ink q) (wp i a 0) e

/-- Generation in widths `u` by visible shifts. -/
def gen (u : Set Width) (x : C.Crown) : C.Crown :=
  ⨆ p, ⨆ (_ : 0 ≤ p), C.shift (A.ink p) (mask u x)

end Palette

/-- The seed region allows small nonnegative increments. -/
def Room (u : Set Width) : Prop :=
  ∀ w ∈ u, ∃ a : ℝ, 0 < a ∧ ∀ {e : Width}, 0 ≤ e → (∀ i, e i ≤ 2*a) → w + e ∈ u

end OAI.NumberTheory.Langlands.BlochKato.Square
