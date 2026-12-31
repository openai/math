module

public import OAI.Geometry.PlaneColoring.Pipes.Cable
public import OAI.Geometry.PlaneColoring.Pipes.Layer.Bits

/-! Reading layers in the SAT model. -/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Pipes.Wire
open Fan FiniteModel

structure WireSig (s : Stage) extends Cable.CableSig s where
  bit : s.Slot → V → D → Peg → Prop

structure Rules {s : Stage} (x : WireSig s) : Prop where
  cable : Cable.Rules x.toCableSig
  rigid_bit (v : V) (d : D) (p : Peg) :
    Trigger.Frozen s.lot v d → s.Rigid fun i => x.bit i v d p

  next_def (v : V) (d : D) (a b : C) :
    s.All fun i => x.bit i v d (Layer.next a b) ↔ ((a < 6 ∧ b < 6) ∧ x.next i v a b)
  recv_def (v : V) (d : D) (p : Mask) :
    s.All fun i => x.bit i v d (Layer.recv p) ↔ x.recv i v d p
  mono_def (v : V) (d : D) (k a : C) : k < 5 →
    s.All fun i => x.bit i v d (Layer.mono k a) ↔ (a < 6 ∧
      Layer.monoVal (x.M i v a) (x.mark i v a)
        (x.A i v d false a) (x.A i v d true a) (x.pale i v d a) k)
  hot_def (v : V) (d : D) (t : Bool) :
    s.All fun i => x.bit i v d (Layer.hot t) ↔ x.hot i v d t
  on_def (v : V) (d : D) :
    s.All fun i => x.bit i v d Layer.on ↔ x.active i v d

end OAI.Geometry.PlaneColoring.Pipes.Wire
