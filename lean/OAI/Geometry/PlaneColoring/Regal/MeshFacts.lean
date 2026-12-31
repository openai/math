module
import OAI.Geometry.PlaneColoring.Fan.Position
import OAI.Geometry.PlaneColoring.Fan.RawAngle
public import OAI.Geometry.PlaneColoring.Regal.Plan
public import OAI.Geometry.PlaneColoring.Fan.Schema.Neighbor

/-! Convenience lemmas for Regal plans. -/

public section
namespace OAI.Geometry.PlaneColoring.Regal.MeshFacts
open Pipes Fan Fan.Schema

variable {p : Plan} (i j : p.Slot) {v : V} {d : D}

lemma point_eq (hv : v.fixed p.lot) :
    p.point i v = p.point j v := by
  unfold Plan.point
  rw [displacement_fixed _ j.α p.valid.upper hv]
  exact fun k _ h => (i.fix k h).trans (j.fix k h).symm

lemma angle_eq (hd : d.fixed p.lot) :
    p.angle i d = p.angle j d :=
  (p.angle_fix hd.2 i).trans (p.angle_fix hd.2 j).symm

lemma point_root : p.point i rootV = p.base := by
  rw [Plan.point, displacement_root _ p.valid.upper, add_zero]

lemma point_step (h : Step p.lot v d) :
    p.point i (v.step d) = p.point i v + Pipes.dir (p.angle i d) := by
  unfold Plan.point
  rw [displacement_step _ p.valid.upper h.1 h.2, ← add_assoc]
  rfl

lemma angle_opp (hd : d.ok p.lot) :
    (p.angle i d.opp : Ang) = (p.angle i d : Ang) + 3 := by
  exact RawAngle.opp i.α hd.1

lemma angle_rot (hd : d.ok p.lot) :
    (p.angle i d.rot : Ang) = (p.angle i d : Ang) + 1 := by
  exact RawAngle.rot i.α hd.1

lemma angle_rotBack (hd : d.ok p.lot) :
    (p.angle i d.rotBack : Ang) = (p.angle i d : Ang) - 1 := by
  exact RawAngle.rotBack i.α hd.1

end OAI.Geometry.PlaneColoring.Regal.MeshFacts
