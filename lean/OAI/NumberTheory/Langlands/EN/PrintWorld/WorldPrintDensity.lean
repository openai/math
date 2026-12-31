module

public import OAI.NumberTheory.Langlands.EN.PrintWorld.WorldPrint
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.EN.GoodCost.CostHN
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.CAT0Projection
public import OAI.NumberTheory.Langlands.CenterDefs

/-! # Projection to a minimizing print; density -/

public section

namespace OAI.NumberTheory.Langlands.EN.PrintWorld

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
    {W : World K Empty} {D : LMS.ArithSetup C Empty}
    {F : SGFun K.groupoid (Row.core C)}
    [IsCone W.gen] {A : Lab K}

theorem height_le_proj {t} {P : PrintWorld W D F t} (h : P.OK) (hd : D.Good)
    (hm : P.MapsMin) {x p : D.G (F.row A)}
    (hp : IsGeoProj (Set.range P.gen.app) x p) :
    D.height p ≤ D.height x := by
  have := hd.cone
  refine (hd.goodHeight (h.neutral _)).goodCost.le_proj_of_hn hp ?_ ?_
  · rintro _ ⟨y,rfl⟩ t _
    exact ⟨_, P.gen.map_dilate t y⟩
  rintro _ ⟨y,rfl⟩
  let s : RefSpec Empty := { ι := Unit, site := fun _ => .gen, w := fun _ => 1 }
  let z : W.Refs s A := fun _ => y
  have he : D.cost s (P.refs z) = fun x => D.height x - ↑(pairing x (P.gen y)) := by
    funext x
    unfold LMS.ArithSetup.cost augCost lossSum
    rw [Fintype.sum_unique]
    change D.height x - ↑(1 * (SunMap.id _).J x (P.gen y)) = _
    rw [one_mul,SunMap.J_id]
  rw [← he]
  exact ⟨_, hm (S := s) ⟨fun _ => zero_le_one,fun i => i.elim⟩ z⟩

theorem density {P : PrintWorld W D F 1} (h : P.OK) (hd : D.Good)
    (hm : P.MapsMin) (hx : Dense {x : D.G (F.row A) | D.height x < ⊤}) :
    Dense {y : State W.gen A | W.height y < ⊤} := by
  rw [Metric.dense_iff] at hx ⊢
  intro y ε hε
  obtain ⟨x,he,hx⟩ := hx (P.gen y) ε hε
  have hy : P.gen y ∈ Set.range P.gen.app := ⟨_,rfl⟩
  have hp := (P.gen.convex A).isGeoProj (P.gen.closed A).isComplete ⟨_,hy⟩ x
  obtain ⟨z,hz⟩ := hp.1
  rw [← hz] at hp
  refine ⟨z, ?_, ?_⟩
  · have := (hp.dist_le (isGeoProj_self hy)).trans_lt he
    show dist z y < ε
    simpa [P.gen.dist_eq] using this
  · have := (height_le_proj h hd hm hp).trans_lt hx
    show W.height z < ⊤
    simpa [h.height] using this

end OAI.NumberTheory.Langlands.EN.PrintWorld
