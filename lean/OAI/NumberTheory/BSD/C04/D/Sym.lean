module

public import OAI.NumberTheory.BSD.C04.Assembly.Index
public import OAI.NumberTheory.BSD.C04.Column
public import OAI.NumberTheory.BSD.C04.D.Atom
public import OAI.NumberTheory.BSD.C04.AgeBound

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

open RankCircuits RankCircuits.EC

variable {ι : Type} {pr : Set Nat.Primes}

/-- Span in cost and volume formulas. -/
def State.span [Finite ι] (X : State ι) (v : Col ι) : ℝ :=
  X.1.span (v.vec ℚ)

/-- Rank of a box cut when usable. -/
def State.boxRank [Finite ι] (X : State ι) (B : Box) : ℝ :=
  X.1.delta * B.m

/-- Basic symbols (invalid ones will count as bottom).
In addition to increments of the index, there are the supports of profiles
on no columns or one column. The thickness of the box isn't part of the
symbol: profiles with the same threshold and weights are intended to be
compatible across thicknesses (where usable). -/
inductive TapeSym (ι : Type) (pr : Set Nat.Primes)
| inc (e : TIndex ι pr)
| age (I : Band) (t : ℝ)
| pt (I : Band) (v : Col ι) (P : Pt) (β t : ℝ)

namespace TapeSym

/-- A wall cut of the indicated **additional** thickness. -/
abbrev wall (w : Wall ι) (d : ℚ) : TapeSym ι pr := .inc (TIndex.wall w d)

/-- A prime cut of the indicated additional thickness. -/
abbrev prime (p : pr) (d : ℝ) : TapeSym ι pr := .inc (TIndex.prime p d)

/-- A box cut. -/
abbrev box (B : Box) : TapeSym ι pr := .age B.band B.h

/-- At widths `X` (taken positive), is this symbol valid? -/
def Valid (E : Geo) (X : State ι) : TapeSym ι pr → Prop
| .inc e => 0 ≤ e
| .age I t => 0 < t ∧ t * I.ell ≤ X.2
| .pt I v P β t => v.Allowed ∧ P ∈ ShaFiniteness.Algebraic E ∧ 0 < β ∧ 0 < t ∧ t * I.ell ≤ X.2

/-- Age or point-profile symbol. -/
def IsProfile : TapeSym ι pr → Prop
| .inc .. => False
| .age .. => True
| .pt .. => True

end TapeSym

/-- Label age events by the corresponding symbols. -/
@[simp] def TapeAtom.sym {α : Type} (I : Band) (v : α → Col ι) (P : α → Pt) :
    TapeAtom α → TapeSym ι pr
| .age t => .age I t
| .pt i β t => .pt I (v i) (P i) β t

end OAI.NumberTheory.BSD.C04
