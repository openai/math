module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Clay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Circle

/-! # The stage kiln -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)

abbrev kiln : Kiln o.proto.kit B.R where
  gen := h.rail.geo
  height x := B.R.rowCost (h.rail.stamp x)
  loc v := (h.loc v).geo
  fiber e := (h.fiber e).geo
  dye := h.dye
  tile := h.tile
  lamp := h.lamp
  res {u} v _ x := (h.loc v).extract (u.res v ((h.loc u).stamp x))

variable {ι : Type} {u v : B.R.Place} {f : ι → B.R.Place} {A : Lab o.proto.kit}

theorem stamp_res (a : v.SectorOf u) (x : State (h.loc u).geo A) :
    (h.loc v).stamp (h.kiln.res v x) = u.res v ((h.loc u).stamp x) := by
  obtain ⟨_,_,g,i,rfl⟩ := a
  apply LMS.Rail.stamp_extract
  · exact (groups_centered g _).mp ((h.loc u).stamp.centered _) i
  · exact (h.groups_parallel g _).mp ((h.loc u).parallel_stamp _) i

theorem res_onto (a : u.Groups f) (x : ∀ i, State (h.loc (f i)).geo A) :
    ∃ z : State (h.loc u).geo A, ∀ i, h.kiln.res (f i) z = x i := by
  obtain ⟨y,hy⟩ := a.system.onto _ (fun i => (h.loc (f i)).stamp (x i))
  have e := (h.loc u).stamp_extract y
    ((groups_centered a y).mpr (fun i => by rw [hy]; exact Print.centered ..))
    ((h.groups_parallel a y).mpr (fun i => by rw [hy]; exact LMS.Rail.parallel_stamp ..))
  refine ⟨(h.loc u).extract y, fun i => ?_⟩
  rw [← (h.loc (f i)).stamp.inj, h.stamp_res (a.sector i), e,hy]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
