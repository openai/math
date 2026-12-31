module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Treaty
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Load
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Closes

/-!
# Primal manifest

Paper 1 simultaneous conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed Reel
set_option autoImplicit false

open Boarding

variable [HaveSun] {E P : Base} [Full E.R] {T : PlaceTower} {r : Reversal E.R P.R} {x : Raw E T}

/-- Dual reading: both tape orientations. -/
abbrev Raw.pair (x : Raw E T) (r : Reversal E.R P.R) : DualSpindle P :=
  ⟨E,r,x.spindle⟩

theorem Coupled.good [E.Valid] [P.Valid] (hx : Coupled r x) :
    (x.pair r).Good :=
  ⟨inferInstance,inferInstance,hx.dual,hx.raw.spindle⟩

/-- The tapes from offset completion on the given spindle (and its
reversal). -/
structure Manifest (r : Reversal E.R P.R) (x : Raw E T) : Prop where
  emitter : Palettes.Good E.pal Set.univ
  primal : Palettes.Good P.pal Set.univ
  closes : x.spindle.Closes E.pal Set.univ 1
  pair : (x.pair r).Laws
  cargo (F) :
    let c := load (pair.color F) r P.P
    let l := (x.pair r).label F
    c.Good l ∧ ∀ v, c.Clustered l (P.pal F) v

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
