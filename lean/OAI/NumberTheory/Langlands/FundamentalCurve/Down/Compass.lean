module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Needle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Yaw

/-! Beacon amplitude assignments for whole words. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Torsion

open Spindle
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X : C}

/-- Beacon amplitude assignments in the tensor carrier. -/
structure Compass (X : C) where
  amp (w : Tree) (i : w.channel) : P → Mor (w.eval X) (w.eval X)

structure Compass.Steady (c : Compass X) : Prop where
  left (w v : Tree) (i : w.channel) (t : P) :
    c.amp (w.pair v) (Tree.fst i) t = c.amp w i t ▷ₐ v.eval X
  right (w v : Tree) (i : v.channel) (t : P) :
    c.amp (w.pair v) (Tree.snd i) t = w.eval X ◁ₐ c.amp v i t

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
