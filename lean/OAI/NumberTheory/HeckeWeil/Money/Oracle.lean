module
public import OAI.NumberTheory.HeckeWeil.Money.Bags

/-!
# Theory oracle

Find one violated splitter at an LP model. First try the static theory.
If satisfied and logs enabled: try bridge violations in order of relevance,
starting with tropical bag violations. We can charge some rough search work
for more expensive scans.
-/

public meta section
namespace OAI.NumberTheory.HeckeWeil.Money
open Bridge Search

/-- Cross points, through which the additive and logarithmic layers directly
interact. Particularly important for growth bounds. -/
def World.cross (w : World) : Array Nat := Id.run do
  let mut xs := #[]
  for i in w.live do
    let x : Nat := match w.arena.op i with
      | .log _ => i
      | .exp x => x
      | .rpow _ _ => (w.powers[i]?.map (·.id)).getD 0
      | _ => 0
    if x <= 1 then continue
    let x := if let .neg j := w.arena.op x then j else x
    if w.links.contains x && !xs.contains x then xs := xs.push x
  return xs

structure Oracle where
  w : World
  db : DB
  cross : Array Nat
  bank : Thunk (Array Bags.Bag)
  more : Thunk (Array Bags.Bag)

def Oracle.mkFor (w : World) (db : DB) : Oracle :=
  let fm := Thunk.mk fun _ => Bags.project w db.rows
  ⟨w, db, w.cross, Thunk.mk (fun _ => Bags.bank fm.get.out),
    Thunk.mk (fun _ => Bags.bank (Bags.extra w fm.get))⟩

namespace Oracle

def bridge (o : Oracle) (v : Violation) : Splitter :=
  let (r, p) := v.rules o.w
  -- Add also a contrapositive, deriving value comparison from log.
  { rule := r, dynamic := some [p, r.contra o.w.arena.v 1] }

def slopes (o : Oracle) (s : Sample) (xs : Array Nat) (cap := 128) : Option Splitter :=
  xs.findSome? fun x =>
    let p := s.pts[x]!
    (tangent? s p cap).map fun k => { rule := slope o.w p k, dynamic := some [] }

/-- Compare without scaling. -/
def raw (s : Sample) (xs : Array Nat) : Option Violation := do
  for x in xs do
    let p := s.pts[x]!
    if p.a == 0 then continue
    for y in xs do
      let q := s.pts[y]!
      if p.a ≤ q.a && q.b ≤ p.b && (q.b < p.b || p.a < q.a) then
        return ⟨p, q, 0, p.b == q.b⟩
  none

/-- Small dyadic shifts. -/
def pairs (s : Sample) (xs : Array Nat) : Option Violation := do
  for x in xs do
    let p := s.pts[x]!
    if p.a == 0 then continue
    for y in xs do
      if x == y then continue
      let q := s.pts[y]!
      if q.a == 0 then continue
      if let some v := around p q 1 (-4) 4 then return v
  none

/-- Try a few more shifts (called if `pairs` didn't find anything). -/
def wide (s : Sample) (xs : Array Nat) : Option Violation := do
  for x in xs do
    let p := s.pts[x]!
    if p.a == 0 then continue
    for y in xs do
      if x == y then continue
      let q := s.pts[y]!
      if q.a == 0 then continue
      let stop := (p.b - q.b).floor
      if stop < -128 then continue
      let shift :=
        if stop ≥ 128 then 128 else if stop ≥ 32 then 32
        else if stop ≥ 8 then 8 else if stop ≥ -4 then 0
        else if stop ≥ -8 then -8 else if stop ≥ -32 then -32 else -128
      if let some v := check p q shift then return v
  none

/-- Strength 0 = static, 1 = targeted, 2 = more cross, 3 = all heuristics. -/
def pickM (o : Oracle) (strength : Nat) (sess : Session) : StateM Nat (Option Splitter) := do
  modify (· + (o.db.urgent.size + o.db.picker.size) / 4)
  let val := sess.m.lp.val
  if let some r := o.db.urgent.find? (Rule.violated val) then return some { rule := r }
  if let some r := o.db.picker.find? (Rule.violated val) then return some { rule := r }
  unless o.w.logs && strength > 0 do return none
  modify (· + 2 * o.w.ports.size + o.bank.get.size)
  let s := sample o.w val
  if let some v := o.bank.get.findSome? (Bags.tropical s) then return some (o.bridge v)
  if let some sp := o.slopes s o.cross then return some sp
  modify (· + o.more.get.size)
  if let some v := o.more.get.findSome? (Bags.tropical s) then return some (o.bridge v)
  if strength < 2 then return none
  modify (· + o.cross.size * o.cross.size)
  if let some v := raw s o.cross then return some (o.bridge v)
  if let some v := o.bank.get.findSome? (Bags.nearby s) then return some (o.bridge v)
  if let some v := pairs s o.cross then return some (o.bridge v)
  if let some v := wide s o.cross then return some (o.bridge v)
  if let some sp := o.slopes s o.cross 1024 then return some sp
  if strength < 3 then return none
  let xs := o.w.ports.map (·.x)
  modify (· + xs.size * xs.size)
  if let some v := raw s xs then return some (o.bridge v)
  if let some sp := o.slopes s xs then return some sp
  modify (· + xs.size * xs.size)
  if let some v := pairs s xs then return some (o.bridge v)
  return o.slopes s xs 4096

def pick (o : Oracle) (strength : Nat) (sess : Session) : Option Splitter × Nat :=
  o.pickM strength sess 0

end Oracle
end OAI.NumberTheory.HeckeWeil.Money
