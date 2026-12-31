module

public import OAI.NumberTheory.Langlands.ArrowSys.Grading
public import OAI.Geometry.Langlands.BTCone.ConeDefs
public import OAI.NumberTheory.Langlands.BTDefs

/-!
# BT arrow systems

A common language for such examples as cloud lattices and emitters.
The spaces and their rank valuations are in total units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows

/-- BT lattices on rows, supporting arrow operations. -/
structure Scene (C : Ac.{0}) where
  P : C → Type
  [lattice {X} : Lattice (P X)]
  [ranked {X} : Ranked (P X)]
  [rankCC {X} : RankCC (P X)]
  [zero {X} : Zero (P X)]
  [bt {X} : BT (P X)]
  [metric {X} : MetricSpace (P X)]
  [cat {X} : CAT0 (P X)]
  [btMetric {X} : BTMetric (P X)]
  rk_zero (X) : rk (0 : P X) = 0
  arrow : ArrowSys P
  grading : arrow.Grading (fun _ => rk)
  origin {X Y} (f : Mor X Y) : arrow.arr 0 f 0
  arr_shift {X Y} {x : P X} {y : P Y} {f} (s : ℝ) :
    arrow.arr x f y → arrow.arr (shift x s) f (shift y s)

namespace Scene

open Geometry.Langlands

attribute [instance] lattice ranked rankCC zero bt metric cat btMetric

variable {C : Ac.{0}} (S : Scene C)

/-- Anchor (translate of origin). -/
def anchor (X) (a : ℝ) : S.P X := shift 0 a

/-- Additional structure in the generic case. -/
class IsCone : Prop where
  cone (X) : BTCone (S.P X)
  arr_dilate {X Y} {x : S.P X} {y : S.P Y} {f} {s : ℝ} (hs : 0 < s) :
    S.arrow.arr x f y → S.arrow.arr (dilate s x) f (dilate s y)

attribute [instance] IsCone.cone

theorem anchor_mono (X) : Monotone (S.anchor X) :=
  fun _ _ h => shift_mono le_rfl h

@[simp] theorem anchor_zero (X) : S.anchor X 0 = 0 :=
  shift_zero _

theorem arr_anchor {X Y} (f : Mor X Y) (a : ℝ) :
    S.arrow.arr (S.anchor X a) f (S.anchor Y a) :=
  S.arr_shift a (S.origin f)

end Scene
end OAI.NumberTheory.Langlands.Arrows
