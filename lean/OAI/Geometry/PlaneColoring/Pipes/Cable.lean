module

public import OAI.Geometry.PlaneColoring.Pipes.Trigger

/-!
FiniteModel rules for pipe observations.

A pipe records the colorwise combination of near bits at its two ends. Heat triggers either
ice with a flank or a gift. Receipts are pay observations restricted to active and crown.
-/

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Pipes.Cable
open Fan Fan.Schema FiniteModel Trigger

structure CableSig (s : Stage) extends TriggerSig s where
  mark : s.Slot → V → C → Prop
  pale : s.Slot → V → D → C → Prop             -- pipe near
  recv : s.Slot → V → D → Mask → Prop
  ice : s.Slot → V → D → Prop
  tooth : s.Slot → V → D → Bool → Prop
  swap : s.Slot → V → D → Bool → Prop
  gift : s.Slot → V → D → Prop
  hot : s.Slot → V → D → Bool → Prop

def flank (d : D) (t : Bool) := if t then d.rot else d.rotBack

/-- An AND-gate definition is written `¬ lhs ↔ ¬ (...)` for polarity
in FiniteModel. -/
structure Rules {s : Stage} (x : CableSig s) : Prop where
  trigger : Trigger.Rules x.toTriggerSig
  rigid_mark (v : V) (c : C) : v.fixed s.lot → s.Rigid fun i => x.mark i v c
  rigid_pale (v : V) (d : D) (c : C) :
    Frozen s.lot v d → s.Rigid fun i => x.pale i v d c
  rigid_recv (v : V) (d : D) (p : Mask) :
    Frozen s.lot v d → s.Rigid fun i => x.recv i v d p
  rigid_ice (v : V) (d : D) :
    Frozen s.lot v d → s.Rigid fun i => x.ice i v d
  rigid_tooth (v : V) (d : D) (t : Bool) :
    Frozen s.lot v d → s.Rigid fun i => x.tooth i v d t
  rigid_swap (v : V) (d : D) (t : Bool) :
    Frozen s.lot v d → s.Rigid fun i => x.swap i v d t
  rigid_gift (v : V) (d : D) :
    Frozen s.lot v d → s.Rigid fun i => x.gift i v d
  rigid_hot (v : V) (d : D) (t : Bool) :
    Frozen s.lot v d → s.Rigid fun i => x.hot i v d t

  mark (v : V) (c : C) : c < 6 →
    s.All fun i => ¬ x.mark i v c ↔ ¬
      (¬ x.crown i v ∧
        ∃ e, (e < 6 ∧ e ≠ c) ∧ x.G i v (pair c e))

  pale (v : V) (d : D) (c : C) : Step s.lot v d →
    s.All fun i => x.pale i v d c ↔
      (x.active i v d ∧
        (x.near i v d c ∨ x.near i (v.step d) d.opp c)) ∨
      (¬ x.active i v d ∧ x.near i v d c ∧
        (x.A i v d false c ∨ x.A i v d true c))

  recv (v : V) (d : D) (p : Mask) :
    s.All fun i => ¬ x.recv i v d p ↔ ¬
      (x.active i v d ∧ x.crown i v ∧ x.pay i v d p)
  recv_pair (v : V) (d : D) (p : Mask) : p.card ≠ 2 →
    s.All fun i => ¬ x.recv i v d p

  ice (v : V) (d : D) : Step s.lot v d →
    s.All fun i => ¬ x.ice i v d ↔ ¬
      ((x.m i v 4 ∧ ¬ x.m i v 5) ∧
       (x.m i (v.step d) 4 ∧ ¬ x.m i (v.step d) 5) ∧
        ∃ z : C × C, (z.1 < z.2 ∧ z.2 < 6) ∧
          (x.M i v z.1 ∧ x.M i (v.step d) z.1) ∧
          (x.M i v z.2 ∧ x.M i (v.step d) z.2) ∧
          ¬ x.E i v (pair z.1 z.2) ∧
          ¬ x.E i (v.step d) (pair z.1 z.2))

  tooth (v : V) (d : D) (t : Bool) : Step s.lot v d →
    s.All fun i => x.tooth i v d t ↔
      ∃ z : C × C, (z.1 < z.2 ∧ z.2 < 6) ∧
        x.pay i v (flank d t) (pair z.1 z.2) ∧
        ¬ x.M i (v.step d) z.1 ∧ ¬ x.M i (v.step d) z.2

  swap (v : V) (d : D) (t : Bool) : d.ok s.lot →
    s.All fun i => ¬ x.swap i v d t ↔ ¬
      ((∃ c, c < 6 ∧ x.A i v d false c ∧ x.A i v (flank d t) true c) ∧
       (∃ c, c < 6 ∧ x.A i v (flank d t) false c ∧ x.A i v d true c))

  gift (v : V) (d : D) : Step s.lot v d →
    s.All fun i => ¬ x.gift i v d ↔ ¬
      (x.m i v 5 ∧
       (x.crown i (v.step d) ∧ ¬ x.m i (v.step d) 5) ∧
       (¬ x.blocked i (v.step d) d.opp false ∧
        ¬ x.blocked i (v.step d) d.opp true) ∧
       (x.swap i v d true ∨ x.swap i v d false))

  hot (v : V) (d : D) (t : Bool) :
    s.All fun i => ¬ x.hot i v d t ↔ ¬
      (x.active i v d ∧ ((x.ice i v d ∧ x.tooth i v d t) ∨ x.gift i v d))

end OAI.Geometry.PlaneColoring.Pipes.Cable
