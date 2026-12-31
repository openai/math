module

public import OAI.Geometry.PlaneColoring.Regal.Plan
public import OAI.Geometry.PlaneColoring.Regal.Observations
public import OAI.Geometry.PlaneColoring.Fan.Model.Guarantee

/-!
# Public Regal observation semantics
-/

open OAI.Tactic

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Regal.Plan

open Fan FiniteModel

variable {H : Cover} [H.Good] [H.HasParity] (p : Plan) (s : Pipes.Score H)

def obs : Obs p.stage where
  toSig := (p.fan s).sig
  crown i v := H.Crown (p.point i v)
  next i v a b := s.next (p.point i v) (color a) (color b)
  near i v d a := H.Crown (p.point i v) ∧
    H.Near (p.point i v) (p.point i v + ray (p.angle i d)) (color a)
  far i v d a := H.Crown (p.point i v) ∧
    H.Far (p.point i v) (p.point i v + ray (p.angle i d)) (color a)
  pay i v d q := H.Pay (p.point i v) (p.angle i d) (palette q)

lemma obs_A (i : Slot p) (v : V) (d : D) (t : Bool) (a : C) :
    (p.obs s).A i v d t a ↔ color a ∈ s.letter (p.point i v) (p.angle i d) t := by
  rw [← frame_sample]
  rfl

end OAI.Geometry.PlaneColoring.Regal.Plan
