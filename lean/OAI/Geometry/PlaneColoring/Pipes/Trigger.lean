module

public import OAI.Geometry.PlaneColoring.Regal.Schema

/-!
FiniteModel rules to detect activity of a pipe.

Both orientations witness a change of letter. See `Pipes.Trigger.Rules` for the semantics.
-/

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Pipes.Trigger
open Fan Fan.Schema FiniteModel

structure TriggerSig (s : Stage) extends Regal.Symbols s where
  blocked : s.Slot → V → D → Bool → Prop
  diff : s.Slot → V → D → Prop
  fires : s.Slot → V → D → Prop
  active : s.Slot → V → D → Prop

def Frozen (l : Lot) (v : V) (d : D) : Prop := v.fixed l ∧ d.fixed l

structure Rules {s : Stage} (x : TriggerSig s) : Prop where
  regal : Regal.Rules x.toSymbols
  rigid_blocked (v : V) (d : D) (t : Bool) :
    Frozen s.lot v d → s.Rigid fun i => x.blocked i v d t
  rigid_diff (v : V) (d : D) :
    Frozen s.lot v d → s.Rigid fun i => x.diff i v d
  rigid_fires (v : V) (d : D) :
    Frozen s.lot v d → s.Rigid fun i => x.fires i v d
  rigid_active (v : V) (d : D) :
    Frozen s.lot v d → s.Rigid fun i => x.active i v d

  blocked (v : V) (d : D) (t : Bool) :
    s.All fun i => x.blocked i v d t ↔
      ∃ c, c < 6 ∧ x.M i v c ∧ x.A i v d t c

  diff (v : V) (d : D) (t : Bool) :
    s.All fun i => x.diff i v d ↔
      ∃ c, c < 6 ∧ x.A i v d t c ∧ ¬ x.A i v d (!t) c

  fires (v : V) (d : D) : Step s.lot v d →
    s.All fun i => x.fires i v d ↔
      x.crown i v ∧ x.diff i v d ∧
      (x.blocked i v d false ∨ x.blocked i v d true ∨
        ∃ z : C × C, (z.1 < 6 ∧ z.2 < 6 ∧ z.1 ≠ z.2) ∧
          x.G i (v.step d) (pair z.1 z.2) ∧
          x.A i v d false z.1 ∧ x.A i v d true z.2)

  active (v : V) (d : D) : Step s.lot v d →
    s.All fun i => x.active i v d ↔ x.fires i v d ∨ x.fires i (v.step d) d.opp
  opposite (v : V) (d : D) : Step s.lot v d →
    s.All fun i => x.active i v d → x.active i (v.step d) d.opp
  node (v : V) (d : D) :
    s.All fun i => x.active i v d → x.m i v 3

end OAI.Geometry.PlaneColoring.Pipes.Trigger
