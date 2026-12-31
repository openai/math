module

public import OAI.Geometry.PlaneColoring.Pipes.Wire

/-!
Four two-ended probes, indexed by `r` for left/right and `t` for
leg/top in a ticket. On each probe we read layer bits (at both ends),
both raw (common square frame) and local (based at the probe origin).
Here we set up the multiplexing between these two readings.
-/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Pipes.Mux
open Fan FiniteModel

structure MuxSig (s : Stage) extends Wire.WireSig s where
  /-- Probe frame action, local → raw. -/
  color : s.Slot → Bool → Bool → C → C → Prop
  raw : s.Slot → Bool → Bool → Bool → Peg → Prop
  loc : s.Slot → Bool → Bool → Bool → Peg → Prop

/-- Signed reading; allows an equivalence under a guard to be written
as two simple clauses. -/
def sign (u : Bool) (p : Prop) : Prop := if u then p else ¬p

def binary (w : Bool) (a b : C) : Peg :=
  if w then Layer.recv (pair a b) else Layer.next a b

structure Rules {s : Stage} (x : MuxSig s) : Prop where
  wire : Wire.Rules x.toWireSig
  unique (r t : Bool) (a b b' : C) : b ≠ b' →
    s.All fun i => x.color i r t a b → ¬ x.color i r t a b'
  injective (r t : Bool) (a a' b : C) : a ≠ a' →
    s.All fun i => x.color i r t a b → ¬ x.color i r t a' b
  total (r t : Bool) (a : C) : a < 6 →
    s.All fun i => ∃ b, b < 6 ∧ x.color i r t a b

  on_mux (r t f : Bool) :
    s.All fun i => x.loc i r t f Layer.on ↔ x.raw i r t f Layer.on
  hot_mux (r t f b : Bool) :
    s.All fun i => x.loc i r t f (Layer.hot b) ↔ x.raw i r t f (Layer.hot b)

  mono_mux (r t f : Bool) (k a a' : C) (u : Bool) : k < 5 →
    s.All fun i => x.color i r t a a' →
      sign u (x.loc i r t f (Layer.mono k a)) →
      sign u (x.raw i r t f (Layer.mono k a'))

  binary_mux (r t f w : Bool) (a b a' b' : C) (u : Bool) :
    s.All fun i => x.color i r t a a' → x.color i r t b b' →
      sign u (x.loc i r t f (binary w a b)) →
      sign u (x.raw i r t f (binary w a' b'))

end OAI.Geometry.PlaneColoring.Pipes.Mux
