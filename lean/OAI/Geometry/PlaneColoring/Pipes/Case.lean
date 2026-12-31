module

public import OAI.Geometry.PlaneColoring.Pipes.Mux
public import OAI.Geometry.PlaneColoring.Pipes.Tree

/-!
Specifying four probes by Book pipe cases.

We are in the setting of a matching quiet/active ticket. In logical
terms, we can guess the four indices, and each one fixes probe readings.
We express this as a SAT encoding with the help of the case tree, which
also lets us propagate partial information during the search.
-/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.Case
open Fan FiniteModel Book Tree
open Mux (sign)

structure CaseSig (s : Stage) extends Mux.MuxSig s where
  anchor : s.Slot → Spine → Prop
  earlier : s.Slot → Spine → Prop
  low : s.Slot → Bool → Prop
  pick : s.Slot → Bool → Bool → Node → Prop
  hop : s.Slot → Bool → C → C → Prop

def CaseSig.litOn {s : Stage} (x : CaseSig s) (i : s.Slot) (r t : Bool) : Prop :=
  x.loc i r t false Layer.on

/-- Type of a leg. -/
def legTy (sp : Spine) (r : Bool) : Ty :=
  if sp.valid then
    let p := sp.pivot false
    if r then p.back.ty else p.ty
  else (sp - 90).setWidth 2

/-- Map from leg frame to square. -/
def base (sp : Spine) (r : Bool) : GI :=
  if sp.valid && r then (sp.pivot false).g else 0

structure Rules {s : Stage} (x : CaseSig s) : Prop where
  mux : Mux.Rules x.toMuxSig

  leg_root (sp : Spine) (r : Bool) :
    s.All fun i => x.anchor i sp →
      x.pick i r false (root (legTy sp r))

  top_root (q : Q) (r : Bool) : q.on →
    s.All fun i => x.pick i r false (leaf q) →
      x.pick i r true (root q.back.ty)

  root_unique (r t : Bool) (a b : Ty) : a ≠ b →
    s.All fun i => x.pick i r t (root a) → ¬ x.pick i r t (root b)

  top_enable (r : Bool) :
    s.All fun i => x.litOn i r false ↔ ∃ a, x.pick i r true (root a)

  fork (n : Node) (r t : Bool) : (links n).ok → splits n →
    s.All fun i => x.pick i r t n ↔
      (x.pick i r t (links n).lo ∨ x.pick i r t (links n).hi)

  fix (n : Node) (f : Bool) (p : Peg) (u r t : Bool) : pin n f p u →
    s.All fun i => x.pick i r t n → sign u (x.loc i r t f p)

  leg_color (sp : Spine) (r : Bool) (a : C) : a < 6 →
    s.All fun i => x.anchor i sp → x.color i r false a (Layer.pc (base sp r) a)

  top_hop (q : Q) (a : C) (r : Bool) : a < 6 →
    s.All fun i => x.pick i r false (leaf q) → x.hop i r a (Layer.pc q.g a)

  top_color (r : Bool) (a b c : C) :
    s.All fun i => x.hop i r a b → x.color i r false b c → x.color i r true a c

  reach (r : Bool) :
    s.All fun i => x.litOn i r false → x.litOn i r true → x.litOn i (!r) false

  quiet (sp : Spine) (r : Bool) : ¬ sp.valid →
    s.All fun i => x.anchor i sp → ¬ x.litOn i r false

  earlier_def (sp e : Spine) : e < sp →
    s.All fun i => x.anchor i sp → x.earlier i e

  lower (q : Q) (r : Bool) : q.on →
    s.All fun i => x.pick i r false (leaf q) → x.earlier i q.sp → x.low i r

  other_leg (r : Bool) :
    s.All fun i => x.low i r → x.litOn i (!r) false

  top_off (r : Bool) :
    s.All fun i => x.low i r → ¬ x.litOn i r true

end OAI.Geometry.PlaneColoring.Pipes.Case
