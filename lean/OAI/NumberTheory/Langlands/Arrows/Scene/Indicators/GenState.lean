module

public import OAI.NumberTheory.Langlands.LocalState
public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators.WirePack
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Generic coordinates for completed emitters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Arrows.Scene.Indicators

open Geometry.Langlands Langlands

variable [RecognitionAPI.{0}]

theorem denseRange_pack {C : Ac.{0}} {S : Scene C} [S.IsCone]
    (i : S.Indicators) {X : C} : DenseRange (i.pack (X := X)) := by
  refine (dense_isScalarBound 0).mono ?_
  rintro F ⟨t, h, k⟩
  have e (s : ℝ) :
      shift (0 : Score2 (Sb (i.gen X))) s = .constant s := by
    rw [Score2.shift_eq, ← i.pack_zero, ← i.pack_shift]
    exact i.pack_anchor s
  rw [e] at h k
  exact i.exists_pack ⟨_, _, h, k⟩

open Langlands.EN

variable {K : LabelKit} {G : Geo K} [EmSceneTheorem] [Control G] [Split G] [EN.IsCone G]
variable {P : ALab.Plan K} {hr : RatesOK G P.N} (I : (emScene G P hr).Indicators)
variable {X : P.rows.Obj}

/-- Generic coordinate decoded as a state. -/
def genState : Score2 (Sb (I.gen X)) → State G (P.label X).lab := Em.decode I.pack

theorem chart : Em.Chart (I.pack (X := X)) I.genState :=
  .of_isometry I.isometry_pack I.denseRange_pack I.pack_zero I.pack_sup I.pack_inf

theorem genState_pack (x : Em G (P.label X)) :
    I.genState (I.pack x) = x.state :=
  I.chart.decode_apply _

theorem genState_addConst (F : Score2 (Sb (I.gen X))) (t : ℝ) :
    I.genState (F.addConst t) = warm (I.genState F) t := by
  rw [← Score2.shift_eq]
  apply I.chart.warm _ (BTMetric.isometry_shift t).continuous
  intro x
  rw [I.pack_shift, Score2.shift_eq]

theorem genState_scale (F : Score2 (Sb (I.gen X))) (t : ℝ) :
    I.genState (F.scale t) = dilate t (I.genState F) := by
  rw [← Score2.dilate_eq, I.chart.dilate]

theorem genState_add (F F' : Score2 (Sb (I.gen X))) :
    I.genState (F + F') = coneAdd (I.genState F) (I.genState F') := by
  rw [← Score2.coneAdd_eq, I.chart.coneAdd]

theorem genState_ind (u : Sb (I.gen X)) :
    I.genState (.ind u) = Em.state (I.lens.read u) := by
  rw [← I.pack_read, I.genState_pack]

theorem lon_genState (F : Score2 (Sb (I.gen X))) : lon (I.genState F) = F.mean := by
  rw [← Score2.rk_eq]
  refine I.chart.dense.induction_on F
    (isClosed_eq I.chart.continuous.lon BTMetric.continuous_rk) ?_
  intro x
  rw [genState_pack, Score2.rk_eq, mean_pack]
  rfl

theorem pairing_genState (F F' : Score2 (Sb (I.gen X))) :
    pairing (I.genState F) (I.genState F') = F.pair F' := by
  rw [I.chart.pairing, Score2.pairing_eq]

variable {A : ALab K} (w : P.Wire A)

/-- Generic coordinate decoded as a wire state. -/
def genStateWire (F : Score2 (Sb (I.gen w.row))) : State G A.lab :=
  push w.gate (I.genState F)

theorem chartWire : Em.Chart (I.packWire w) (I.genStateWire w) :=
  I.chart.gate hr w.approxGate

theorem genStateWire_ind (u : Sb (I.gen w.row)) :
    I.genStateWire w (.ind u) = (I.lens.readWire w u).state := by
  rw [← I.packWire_readWire w, (I.chartWire w).decode_apply]

end OAI.NumberTheory.Langlands.Arrows.Scene.Indicators
