module

public import OAI.Geometry.PlaneColoring.Fan.Schema

/-!
# Public Regal observation symbols

This is the first layer of a FiniteModel schema extending Fan.
-/

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Regal

open Fan FiniteModel

structure Obs (s : Stage) extends Fan.Sig s where
  crown : s.Slot → V → Prop
  next : s.Slot → V → C → C → Prop
  near : s.Slot → V → D → C → Prop
  far : s.Slot → V → D → C → Prop
  pay : s.Slot → V → D → Mask → Prop

structure ObsRules {s : Stage} (x : Obs s) : Prop where
  fan : Fan.Rules x.toSig
  rigid_crown (v : V) :
    v.fixed s.lot → s.Rigid fun i => x.crown i v
  rigid_next (v : V) (a b : C) :
    v.fixed s.lot → s.Rigid fun i => x.next i v a b
  rigid_near (v : V) (d : D) (a : C) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.near i v d a
  rigid_far (v : V) (d : D) (a : C) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.far i v d a
  rigid_pay (v : V) (d : D) (p : Mask) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.pay i v d p

end OAI.Geometry.PlaneColoring.Regal
