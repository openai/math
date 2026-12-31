module

import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.EN.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.RegsNeutral
public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.ThermometerLift

/-!
# The thermometer lifted to the neutral category

A print on registers at the generic point has a unique family of meters
marking its temperature lines. That family lifts to the neutral category if
the cuts of the anchors are clear.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands
namespace EN.Print

open ArithmeticIntersections Lab
open scoped Ac

variable {K : LabelKit} {R : Arith} [LengthComplete R.G] {G : Geo K} {t : PosReal}

section
variable {F : SGFun K.groupoid (Row.core R.B)}
  (P : Print G R.generic F t)

private theorem anchor_opp (A : Lab K) :
    ((F.row A).toScore (P.line A 1)).toScore +
      ((F.row A).toScore (P.line A (-1))).toScore = 0 := by
  have h : interp (P.line A 1) (P.line A (-1)) (1/2) = 0 := by
    rw [line, line, ← P.map_interp, interp_anchor _ _ _ _ (by norm_num) (by norm_num),
      show (1 - 1/2)*1 + 1/2*(-1:ℝ) = 0 by norm_num, anchor_zero, P.map_zero]
  change (((F.row A).toScore (P.line A 1)) + _).toScore = 0
  rw [← Score2.coneAdd_eq, coneAdd, ← Row.toScore_interp, h, Row.toScore_zero, dilate_zero]
  rfl

/-- Meter marking the temperature anchors. -/
def anchorMeter (A : Lab K) : Meter (F.row A).bdl.Cut ℝ :=
  (Meter.exists_score (P.anchor_opp A)).choose

theorem anchorMeter_pos (A : Lab K) :
    (P.anchorMeter A).score = ((F.row A).toScore (P.line A 1)).toScore :=
  (Meter.exists_score (P.anchor_opp A)).choose_spec.1

theorem anchorMeter_neg (A : Lab K) :
    (P.anchorMeter A).negScore = ((F.row A).toScore (P.line A (-1))).toScore :=
  (Meter.exists_score (P.anchor_opp A)).choose_spec.2

theorem anchorMeter_integrable (A : Lab K) :
    MeasureTheory.Integrable (fun x => x ^ 2) (P.anchorMeter A).measure := by
  rw [← Meter.score_l2_iff, anchorMeter_pos]
  exact Score2.l2 _

theorem anchorMeter_natural {A B : Lab K} (e : Gate A B) :
    (P.anchorMeter A).via (F.iso e).bdlGen = P.anchorMeter B := by
  have k (u : ℝ) :
      ((F.row B).toScore (P.line B u)).toScore =
        (F.iso e).bdlGen.score ((F.row A).toScore (P.line A u)).toScore := by
    rw [line, ← push_anchor G e, P.map_push, Row.toScore_act]
    rfl
  apply Meter.ext_score
  · rw [Meter.via, Meter.score_push, anchorMeter_pos, anchorMeter_pos, k]
    rfl
  · rw [Meter.via, Meter.negScore_push, anchorMeter_neg, anchorMeter_neg, k]
    rfl

theorem anchorMeter_one :
    P.anchorMeter K.unit = Meter.const _ 0 := by
  have k (u : ℝ) : P.line K.unit u = 0 := by
    rw [line, Subsingleton.elim (anchor ..) 0, P.map_zero]
  apply Meter.ext_score
  · rw [anchorMeter_pos, k, Row.toScore_zero, Meter.score_const]; rfl
  · rw [anchorMeter_neg, k, Row.toScore_zero, Meter.negScore_const, neg_zero]; rfl

theorem anchorMeter_mul (A B : Lab K) :
    P.anchorMeter (A.prod B) =
      ((P.anchorMeter A).tensorAdd (P.anchorMeter B)).via (F.mulIso A B).bdlGen := by
  have k (u : ℝ) :
      ((F.row (A.prod B)).toScore (P.line (A.prod B) u)).toScore =
        (F.mulIso A B).bdlGen.score
          (((F.row A).toScore (P.line A u)).tensor ((F.row B).toScore (P.line B u))).toScore := by
    rw [line, anchor_prod, P.map_tens, Row.toScore_act, Row.toScore_mul]
    rfl
  apply Meter.ext_score
  · rw [anchorMeter_pos, k, Meter.via, Meter.score_push, Meter.score_tensorAdd,
      anchorMeter_pos, anchorMeter_pos]
    rfl
  · rw [anchorMeter_neg, k, Meter.via, Meter.negScore_push, Meter.negScore_tensorAdd,
      anchorMeter_neg, anchorMeter_neg]
    rfl

end

variable [R.NeutralTensor] (r : Regs K.groupoid R)
  (P : Print G R.generic r.toSGFun t)

private def genTherm : Thermometer (r.onNeutral.seq R.nGenT.core) where
  m := P.anchorMeter
  integrable := P.anchorMeter_integrable
  natural e := P.anchorMeter_natural e
  one := P.anchorMeter_one
  joint A B := Meter.boxJoint _ _
  mul A B := by
    change _ =
      Meter.via _ ((IsoA.refl _).trans (r.mulIso A B).bdlGen)
    rw [IsoA.refl_trans]
    exact P.anchorMeter_mul A B

/-- The lift criterion. -/
@[expose] def Thermal : Prop :=
  ∀ (A : Lab K) (e : ℝ), e = 1 ∨ e = -1 → ∀ s,
    (r.row A).bdl.Clear (((r.row A).toScore (P.line A e)).ge s)

/-- The thermometer reads off this print at the generic point. -/
@[expose] def Matches (T : Thermometer r.onNeutral) : Prop :=
  ∀ A : Lab K,
    (T.m A).push (R.scales_nGen.rankHom (r.onNeutral A)) = P.anchorMeter A

variable {r} {P}

theorem Matches.unique {T U : Thermometer r.onNeutral}
    (h : P.Matches r T) (k : P.Matches r U) : T = U := by
  apply Thermometer.push_injective R.nGenT R.scales_nGen
  exact Thermometer.ext (funext fun A => (h A).trans (k A).symm)

variable [LengthComplete R.N]

theorem Thermal.exists_matches (h : P.Thermal r) : ∃ T, P.Matches r T := by
  obtain ⟨T, hT⟩ := Thermometer.lift_of_ge R.nGenT R.scales_nGen (P.genTherm r)
    (fun A s => (R.exists_sub_nGen_iff (r.onNeutral A) _).mpr (by
      change (r.row A).bdl.Clear ((P.anchorMeter A).score.ge s)
      rw [anchorMeter_pos]
      exact h A _ (.inl rfl) s))
    (fun A s => (R.exists_sub_nGen_iff (r.onNeutral A) _).mpr (by
      change (r.row A).bdl.Clear ((P.anchorMeter A).negScore.ge s)
      rw [anchorMeter_neg]
      exact h A _ (.inr rfl) s))
  exact ⟨T, fun A => congrArg (Thermometer.m · A) hT⟩

def Thermal.thermometer (h : P.Thermal r) : Thermometer r.onNeutral :=
  h.exists_matches.choose

theorem Thermal.matches_thermometer (h : P.Thermal r) : P.Matches r h.thermometer :=
  h.exists_matches.choose_spec

end EN.Print
end OAI.NumberTheory.Langlands
