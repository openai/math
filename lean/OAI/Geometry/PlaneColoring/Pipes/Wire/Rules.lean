module
import OAI.Geometry.PlaneColoring.Regal.MeshFacts
public import OAI.Geometry.PlaneColoring.Pipes.Wire
public import OAI.Geometry.PlaneColoring.Pipes.Cable.Rules
public import OAI.Geometry.PlaneColoring.Pipes.Layer.Semantics

/-! Wire semantics in terms of layers. Also geometry of the two end
readings on a grid edge. -/

noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.Wire
open Regal Fan

variable {H : Cover} (p : Plan) (s : Score H)

@[expose] public def read (i : p.Slot) (v : V) (d : D) : Pipe :=
  s.pipe (p.point i v) (p.angle i d)

section
variable [H.Good] [H.HasParity]

@[expose] public def sig : WireSig p.stage where
  toCableSig := Cable.sig p s
  bit i v d peg := (Layer.see (read p s i v d)).bit peg

public theorem rules : Rules (sig p s) where
  cable := Cable.rules p s
  rigid_bit _ _ peg h :=
    Trigger.frozen h (fun x a => (Layer.see (s.pipe x a)).bit peg)
  next_def v d a b := fun i => Layer.see_next (read p s i v d) a b
  recv_def v d q := fun i => Layer.see_recv (read p s i v d) q
  hot_def v d t := fun i => Layer.see_hot (read p s i v d) t
  on_def v d := fun i =>
    (Layer.see_on (read p s i v d)).trans (s.pipe_on ..)
  mono_def v d k a hk := by
    intro i
    simp only [sig, Cable.sig, Trigger.A]
    rw [Layer.see_mono _ k hk]
    unfold Layer.monoPal Layer.monoVal
    split_ifs <;> rfl

end

@[expose] public def Twins (u : Bool → Pipe) : Prop :=
  (u false).On → (u false).spin = u true

public theorem Twins.turn {u : Bool → Pipe} (h : Twins u) (g : Pipes.Frame) :
    Twins fun f => (u f).turn g := by
  intro ha
  dsimp only
  rw [← Pipe.turn_spin, h ((Pipe.turn_on ..).mp ha)]

@[expose] public def pair (i : p.Slot) (v : V) (d : D) (f : Bool) : Pipe :=
  if f then read p s i (v.step d) d.opp else read p s i v d

public theorem pair_twins (i : p.Slot) {v : V} {d : D} (h : Schema.Step p.lot v d) :
    Twins (pair p s i v d) := by
  simp only [Twins, pair, read, Bool.false_eq_true, ↓reduceIte,
    MeshFacts.point_step i h, MeshFacts.angle_opp i h.2, Score.pipe_on]
  exact s.spin_pipe

end OAI.Geometry.PlaneColoring.Pipes.Wire
