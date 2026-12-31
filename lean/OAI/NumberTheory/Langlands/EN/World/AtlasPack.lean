module

public import OAI.NumberTheory.Langlands.EN.Atlas
public import OAI.NumberTheory.Langlands.EN.World.FlagDegree
public import OAI.NumberTheory.Langlands.Arrows.AtlasPrism
public import OAI.NumberTheory.Langlands.Arrows.Atlas.FlagDegree
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ

/-!
# Emitter to arithmetic coordinates

Compare negative-height valuation, specialization and loss.
-/

public section
namespace OAI.NumberTheory.Langlands.EN.World

open Geometry.Langlands

open Arrows

variable {K : LabelKit} {V : Type}
variable [EmAtlasTheorem] [RecognitionAPI.{0}] [AtlasTheorem]
variable (W : World K V) [GoodWorld W]
  {P : ALab.Plan K} {hr : RatesOK W.gen P.N} {hp : ∀ v, 0 < W.wt v}
variable {g : (emScene W.gen P hr).Indicators}
variable {w : ∀ v, (emScene (W.loc v) P (hr.solar (W.sun v))).Windows}
variable {X : P.rows.Obj}

theorem degree_eq [EmJointTheorem] :
    ((W.atlas P hr hp).present g w).degree X = (W.flagDegree g X).degree := by
  refine (W.atlas P hr hp).degree_eq g w _ fun x => ?_
  rw [flagDegree_apply, W.atlas_d, g.genState_pack]

variable [AtlasPrismTheorem] {v : V}
variable (Q : ((W.atlas P hr hp).present g w).Room ((W.atlas P hr hp).station g w) v X)

theorem decode_send (x : Score2 (Sb (g.gen X))) :
    (w v).localState Q (Q.prism.send x) = W.sun v (g.genState x) := by
  refine g.chart.dense.induction_on x (isClosed_eq (((w v).chart Q).continuous.comp
    (AtlasPrismTheorem.continuous _ _ _ Q).1) (((W.sun v).continuous _).comp g.chart.continuous)) ?_
  intro y
  rw [Atlas.send_pack, Scene.Windows.localState_readLocal, g.genState_pack]
  rfl

theorem decode_j (x : Score2 (Sb (g.gen X))) (y : Q) :
    Q.prism.J x y = (W.sun v).J (g.genState x) ((w v).localState Q y) := by
  suffices ∀ p : Score2 (Sb (g.gen X)) × Q,
      Q.prism.J p.1 p.2 = (W.sun v).J (g.genState p.1) ((w v).localState Q p.2) from this (x, y)
  intro p
  refine (g.chart.dense.prodMap ((w v).chart Q).dense).induction_on p
    (isClosed_eq (AtlasPrismTheorem.continuous _ _ _ Q).2
      ((W.sun v).continuous_J (g.chart.continuous.comp continuous_fst)
        (((w v).chart Q).continuous.comp continuous_snd))) ?_
  rintro ⟨a, b⟩
  simp only [Prod.map_fst, Prod.map_snd]
  rw [Atlas.j_pack, g.genState_pack, Scene.Windows.localState_readLocal]
  exact W.atlas_j ..

variable {A : ALab K} (f : P.Wire A)
variable (Q : ((W.atlas P hr hp).present g w).Room ((W.atlas P hr hp).station g w) v f.row)

theorem decode_wire_send (x : Score2 (Sb (g.gen f.row))) :
    (w v).localStateWire f Q (Q.prism.send x) = W.sun v (g.genStateWire f x) := by
  rw [Scene.Windows.localStateWire, decode_send, Scene.Indicators.genStateWire,
    Solar.map_push]

theorem decode_wire_j (x : Score2 (Sb (g.gen f.row))) (y : Q) :
    Q.prism.J x y = (W.sun v).J (g.genStateWire f x) ((w v).localStateWire f Q y) := by
  rw [Scene.Windows.localStateWire, Scene.Indicators.genStateWire, Solar.J_push, decode_j]

end OAI.NumberTheory.Langlands.EN.World
