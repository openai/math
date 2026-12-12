module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.System
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.EdgeCost

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open Tuning

def rate := Tuning.orbit.choose + 1
omit [Nonempty Arena] in
theorem rate_pos : 1 ≤ rate := Nat.succ_pos _

variable [M : World]

@[implicit_reducible] def Cert (e : ★ Engine) (n : ★ ℕ) (W : Sheet (engineArena e)) : Prop :=
  ☆(∃ x, Ellipse e n x ∧ wave x = W)

variable [Arith M]
abbrev r (e : ★ Engine) := sLog (engineK e)
@[implicit_reducible] def unit (e : ★ Engine) := rig.unit (r e)
abbrev ShortPad (e : ★ Engine) := Roll (engineArena e) rig .unit

variable [BandRules M]
structure Base (e : ★ Engine) extends GridFrame (engineK e) (engineArena e) rate where
  n : ★ ℕ
  large : Huge n
  cert : Cert e n W

abbrev Full (e : ★ Engine) := GridSystem (engineK e) (engineArena e) rate
abbrev Whole (e : ★ Engine) := PadCalculus (engineK e) (engineArena e) rig

variable {e : ★ Engine}

def Base.N (b : Base e) (p q : ℤ) := b.node (p,q)
@[implicit_reducible] def Base.S (b : Base e) (p q : ℤ) := cell b.W p q

theorem Base.rep (b : Base e) (p q : ℤ) : b.Sound (b.S p q) (b.N p q) := b.sound (p,q)

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
