module

public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Cloud lamp

Measure depth `d` through an aperture of width `e`, for `d ≤ e`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open LatticeModifications PIT
open scoped Ac

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}] [A.Central]
variable (d e : {x : ℝ // 0 < x})

@[instance_reducible]
def lamp : Lamp A.armor.B where
  H := (A.armor.socket e).H
  eye := A.armor.eye e
  τ := A.scalar e d
  factor := e.val / d.val
  pos := div_pos e.property d.property

theorem lamp_self : A.lamp d d = A.armor.lamp d := by
  have h : A.scalar d d = 0 := AT.ext (A.scalar_kill d)
  simp only [lamp, Armor.lamp, h, div_self d.property.ne']

theorem lamp_compat (t : ℝ) : (A.lamp d e).Compatible (A.scalar e t) :=
  fun X Y => (A.scalar_wr_eval e t X Y).symm

variable {d e} (h : d ≤ e)

theorem ker_reduce_lamp (X) :
    (A.reduce h X).ker = (A.lamp d e).deep ((A.lamp d e).eval X) :=
  A.ker_reduce h X

include h

theorem lamp_ν_eval (X) :
    (A.lamp d e).ν ((A.lamp d e).eval X) = A.armor.B.rank X := by
  rw [Lamp.ν, ← A.ker_reduce_lamp h, ← Length.rk_eq_quot_ker,
    Length.rk_epic _ (A.reduce_epic h X)]
  exact (A.broaden_len h _).trans (((A.armor.eye d).len_eval _).trans
    (by rw [Armor.scale, one_mul]))


theorem lamp_unit : (A.lamp d e).unit = 1 :=
  (A.lamp_ν_eval h _).trans A.armor.B.rank_unit

theorem lamp_good : (A.lamp d e).Good where
  rich := A.armor.rich e
  unit_pos := by rw [A.lamp_unit h]; exact zero_lt_one
  wr := A.lamp_compat d e d
  flat := ⟨_, fun X => A.ker_scalar h X⟩

end OAI.NumberTheory.Langlands.Cloud
