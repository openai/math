module

public import OAI.Geometry.PlaneColoring.Pipes.Case
public import OAI.Geometry.PlaneColoring.Pipes.Ticket.Data

/-!
SAT problem for coverage by the raw ticket table.

Forbid every listed raw ticket. Unsatisfiability of the resulting instance proves the list
exhaustive.
-/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.Raw
open Fan FiniteModel Book Tree

def lot (d : GapI) : Lot :=
  if d.getLsbD 0 then 106 else 105

def ix (d : GapI) (sp : Spine) : FiniteModel.Ix :=
  (d ++ sp).setWidth 24

def axis (d : GapI) : D :=
  d.extractLsb' 1 3 ++ (d.extractLsb' 0 1).setWidth 3

abbrev End := V × D

def edge (d : GapI) (active r t : Bool) : End :=
  let v := if active && r then rootV.step 0 else rootV
  if t then
    (v.step (axis d), if r then 24 else 0)
  else
    (v, if active || r then axis d else 0)

def step (e : End) (f : Bool) : End :=
  if f then (e.1.step e.2, e.2.opp) else e

structure RawSig (s : Stage) extends Case.CaseSig s where
  hub : s.Slot → Bool → Peg → Prop

def wire {s : Stage} (x : RawSig s) (i : s.Slot) (e : End) (f : Bool) (p : Peg) : Prop :=
  x.bit i (step e f).1 (step e f).2 p

def reset (t : Ticket) : Prop :=
  (t.a.on ∨ t.c = 0) ∧ (t.b.on ∨ t.e = 0)

def rowIx (k : Ticket.Row) : FiniteModel.Ix :=
  ix (Ticket.read k).d (Ticket.read k).sp

def ban {s : Stage} (x : RawSig s) (i : s.Slot) (t : Ticket) : Prop :=
  ¬ x.pick i false false (leaf t.a) ∨
  ¬ x.pick i true false (leaf t.b) ∨
  (t.a.on ∧ ¬ x.pick i false true (leaf t.c)) ∨
  (t.b.on ∧ ¬ x.pick i true true (leaf t.e))

structure Rules {s : Stage} (x : RawSig s) : Prop where
  cases_ok : Case.Rules x.toCaseSig
  anchor_unit (d : GapI) (sp : Spine) : s.In (ix d sp) (ix d sp) →
    s.All fun i => x.anchor i sp

  hub_wire (f : Bool) (p : Peg) :
    s.All fun i => x.hub i f p ↔ wire x i (rootV, 0) f p

  pivot_pin (sp : Spine) (f : Bool) (p : Peg) (u : Bool) : sp.valid →
    pin (leaf (sp.pivot false)) f p u →
    s.All fun i => x.anchor i sp → Mux.sign u (x.hub i f p)

  probe_wire (d : GapI) (a r t f : Bool) (p : Peg) :
    s.In (ix d (if a then 0 else 90)) (ix d (if a then 89 else 127)) →
    s.All fun i => x.raw i r t f p ↔ wire x i (edge d a r t) f p

  excluded (k : Ticket.Row) : k < Ticket.rawN → reset (Ticket.read k) →
    s.In (rowIx k) (rowIx k) →
    s.All fun i => ban x i (Ticket.read k)

def queryD (r : Row) : GapI := r.extractLsb' 7 4
def querySp (r : Row) : Spine := r.extractLsb' 0 7

def keep (d : GapI) (sp : Spine) : Prop :=
  d.valid ∧ sp < 94 ∧ (sp.valid ∨ d ≤ 6)

def Query {s : Stage} (_x : RawSig s) : Prop :=
  s.Check 1536
    (fun r => lot (queryD r))
    (fun r => r.setWidth 24)
    (fun r => keep (queryD r) (querySp r))
    (fun _ _ => False)

end OAI.Geometry.PlaneColoring.Pipes.Raw
