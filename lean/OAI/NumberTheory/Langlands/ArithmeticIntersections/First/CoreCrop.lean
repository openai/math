module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Recovery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators.GenState

/-!
# Gaussian restriction and its specification

Fix a field (in a tower), a positive width, positive multiplicity,
and a returning limit arrow (or the limit followed by any strong
extension) preserving designations of places. A crop in each register,
the same for all scores; fixed time in each register. Neutral bundle
with the specified bridge. A paired relation with all return properties,
including ramps. The comparison of the
two systems is by the same fixed positive factor. The crop recovers the
target scores and specializations from Gaussian lifts.

Here Gaussian register, flags and states are written in wire coordinates
(integral relabeling by the wire gate).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Geometry.Langlands
open Arith

variable [HaveSun] [Fire] [RecognitionAPI.{0}]
  {o : OrdFrame} {T : PlaceTower} {B : Base} [B.Valid]
  {C : GField → ℝ} {N : Sky o.kit B.R} [N.Good]
  (P : Plate N T C) (G : GLift N)
  {D : Base} [Full D.R]
  (r : Base.Relay dockU (fun _ => B) D)
  (k : ℕ) (m : o.Axes) (W : o.Width)

local notation "L" => ALab.lab (o.plan.label (tape (T.K k) m W))
local notation "S" => P.machine.Slab (T.K k) m W

abbrev face {k m W} (f : Score2 (P.machine.Slab (T.K k) m W)) :=
  P.console.rated.indicators.genState f

/-- One common cut across the lifted register. -/
structure Register where
  t : DockIndex → PosReal
  c (i) : Crop (G.row (t i) L)
  Y : D.R.Bundle
  q : Bridge r.p (fun i => (c i).out.bdl) Y
  pair : ScorePair S Y.Cut

variable {P G r k m W}

structure Register.Valid (A : Register P G r k m W) (ratio : ℝ) : Prop where
  returns : P.machine.Return D k m W ratio A.Y A.pair
  twist (i) : (A.c i).tensor.bdl.Neutral
  score {f : Score2 S} {g} (h : A.pair.rel f.toScore g) :
    Recovered A.c A.q (fun i => (G.flag (A.t i) (face P f)).toScore) g
  spec (j) (v : FinPlace (T.K j)) {f : Score2 S} {g} (h : A.pair.rel f.toScore g) :
    Seen A.c A.q (r.place _ (.finite v))
      (fun i => G.loc (A.t i) _ (N.sun _ (face P f))) g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
