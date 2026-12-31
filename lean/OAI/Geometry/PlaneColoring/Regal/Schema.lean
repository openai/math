module

public import OAI.Geometry.PlaneColoring.Regal.Observations

/-!
Rules for observations at crowns. Each layer extends the preceding one, from membership of a
sector to jumps of signed letters during a sweep.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Regal

open OAI.Tactic
open Fan Fan.Schema FiniteModel

/-!
## Regal schema: signatures

First layer above `Obs`: what is true at a crown (or non-crown), including
conditions on the cyclic order of its colors. This and the other schema files
are inputs to FiniteModel; `s.All` means ∀ slot `i`, `s.Rigid` means constant across
slots.
-/

structure Nodes (s : Stage) extends Obs s where
  /-- At a crown, color present. -/
  seat : s.Slot → V → C → Prop
  /-- At a crown, pair present that is neither interface nor blocker. -/
  missing : s.Slot → V → Mask → Prop

structure NodesRules {s : Stage} (x : Nodes s) : Prop where
  prev : ObsRules x.toObs
  rigid_seat (v : V) (a : C) :
    v.fixed s.lot → s.Rigid fun i => x.seat i v a
  rigid_missing (v : V) (p : Mask) :
    v.fixed s.lot → s.Rigid fun i => x.missing i v p

  /- Which points are crowns. -/

  four_blocker (v : V) :
    s.All fun i => x.m i v 4 → ∃ p : Mask, p.card = 2 ∧ x.G i v p
  five_crown (v : V) :
    s.All fun i => x.m i v 5 → x.crown i v
  crown_four (v : V) :
    s.All fun i => x.crown i v → x.m i v 4
  two_blockers (v : V) (p q : Mask) : p.card = 2 ∧ q.card = 2 ∧ p ≠ q →
    s.All fun i => x.G i v p → x.G i v q → x.crown i v
  -- Fourfold shortcut: any blocker-cross pair is an interface
  -- (both blocker colors have degree at least two).
  four_cross (v : V) (p : Mask) (a b : C) : p.card = 2 ∧ p.has a ∧ b < 6 ∧ ¬ p.has b →
    s.All fun i => x.G i v p → x.M i v b → ¬ x.m i v 5 → x.E i v (pair a b)

  /- Colors of a crown. -/

  seat_def (v : V) (a : C) :
    s.All fun i => ¬ x.seat i v a ↔ ¬ x.crown i v ∨ ¬ x.M i v a
  seat_solid (v : V) (a : C) :
    s.All fun i => x.seat i v a → x.solid i v a
  seat_tame (v : V) (a : C) :
    s.All fun i => x.seat i v a → x.tame i v a
  seat_blocker (v : V) (a : C) : a < 6 →
    s.All fun i => x.seat i v a → AnyOther a (fun b => x.G i v (pair a b))

  /- Cyclic order is an orientation of E. -/

  next_crown (v : V) (a b : C) :
    s.All fun i => x.next i v a b → x.crown i v
  next_edge (v : V) (a b : C) : VPair a b →
    s.All fun i => x.next i v a b → x.E i v (pair a b)
  next_self (v : V) (a : C) :
    s.All fun i => ¬ x.next i v a a
  next_anti (v : V) (a b : C) :
    s.All fun i => x.next i v a b → ¬ x.next i v b a
  next_orient (v : V) (a b : C) : VPair a b →
    s.All fun i => x.crown i v → x.E i v (pair a b) → x.next i v a b ∨ x.next i v b a
  next_succ (v : V) (a : C) : a < 6 →
    s.All fun i => x.seat i v a → AnyOther a (fun b => x.next i v a b)
  next_pred (v : V) (a : C) : a < 6 →
    s.All fun i => x.seat i v a → AnyOther a (fun b => x.next i v b a)
  next_unique_succ (v : V) (a b c : C) : VPair b c →
    s.All fun i => x.next i v a b → ¬ x.next i v a c
  next_unique_pred (v : V) (a b c : C) : VPair b c →
    s.All fun i => x.next i v b a → ¬ x.next i v c a

  /- Missing at most one diagonal. -/

  missing_def (v : V) (p : Mask) : p.card = 2 →
    s.All fun i => ¬ x.missing i v p ↔
      ¬ x.crown i v ∨ ¬ Contains p (x.M i v) ∨ x.E i v p ∨ x.G i v p
  missing_five (v : V) (p : Mask) :
    s.All fun i => x.missing i v p → x.m i v 5
  missing_unique (v : V) (p q : Mask) : p ≠ q →
    s.All fun i => x.missing i v p → ¬ x.missing i v q

/-!
## Projections of sector boundaries

Track the sign of each projection on an infinitesimally shifted direction.
Circular convexity clauses
guarded by a semicircle test can be grounded at arbitrary triples.
-/

/-- Borrow the bin format for ordering the shifted directions. -/
def stripe (d : D) (t : Bool) : Bin := if t then d.gap else d.even

/-- The second shifted direction is strictly in the semicircle after the first. -/
def ahead (d : D) (t : Bool) (e : D) (u : Bool) : Prop :=
  (stripe d t).inner (stripe e u)

structure Shade (s : Stage) extends Nodes s where
  /-- Projection positive. Arguments after position:
    direction, shift sign, sector endpoint (true for end vs start), color. -/
  shine : s.Slot → V → D → Bool → Bool → C → Prop
  /-- The shifted positive-perpendicular direction belongs to the sector. -/
  tan : s.Slot → V → D → Bool → C → Prop

structure ShadeRules {s : Stage} (x : Shade s) : Prop where
  prev : NodesRules x.toNodes
  rigid_shine (v : V) (d : D) (t k : Bool) (a : C) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.shine i v d t k a
  rigid_tan (v : V) (d : D) (t : Bool) (a : C) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.tan i v d t a

  /- Positive projections at shifted directions. -/

  shine_seat (v : V) (d : D) (t k : Bool) (a : C) :
    s.All fun i => x.shine i v d t k a → x.seat i v a
  shine_some (v : V) (d : D) (t k : Bool) :
    s.All fun i => x.crown i v → AnyColor (x.shine i v d t k)
  shine_opp (v : V) (d : D) (t k : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.shine i v d t k a → ¬ x.shine i v d.opp t k a
  shine_either (v : V) (d : D) (t k : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.seat i v a → x.shine i v d t k a ∨ x.shine i v d.opp t k a
  shine_next (v : V) (d : D) (t : Bool) (a b : C) :
    s.All fun i => x.next i v a b → x.shine i v d t true a → x.shine i v d t false b
  shine_prev (v : V) (d : D) (t : Bool) (a b : C) :
    s.All fun i => x.next i v a b → x.shine i v d t false b → x.shine i v d t true a

  shine_convex (v : V) (d : D) (t : Bool) (e : D) (u : Bool) (f : D) (w k : Bool) (a : C) :
    d.ok s.lot → e.ok s.lot → f.ok s.lot →
    ahead d t e u → ahead e u f w → ahead d t f w →
    s.All fun i => x.shine i v d t k a → x.shine i v f w k a → x.shine i v e u k a

  /- Shifted tangent. -/

  tan_shine (v : V) (d : D) (t : Bool) (a : C) :
    s.All fun i => ¬ x.tan i v d t a ↔ ¬ x.shine i v d t false a ∨ x.shine i v d t true a
  tan_some (v : V) (d : D) (t : Bool) :
    s.All fun i => x.crown i v → AnyColor (x.tan i v d t)
  tan_unique (v : V) (d : D) (t : Bool) (a b : C) : VPair a b →
    s.All fun i => x.tan i v d t a → ¬ x.tan i v d t b
  tan_change (v : V) (d : D) (a b : C) : VPair a b →
    s.All fun i => x.tan i v d false a → x.tan i v d true b → x.next i v a b
  tan_then (v : V) (d : D) (t : Bool) (e : D) (u : Bool) (a : C) :
    d.ok s.lot → e.ok s.lot → ahead d t e u →
    s.All fun i => x.tan i v d t a → x.shine i v e u false a ∨ x.shine i v e u true a

/-!
## Regal schema: sector incidence with rails and tangent sets

`rim` is a strengthening of the union of the axial tangents and the two
shifted tangent sector colors, using entire tangent hull membership.
-/

structure Light (s : Stage) extends Shade s where
  rim : s.Slot → V → D → C → Prop

structure LightRules {s : Stage} (x : Light s) : Prop where
  prev : ShadeRules x.toShade
  rigid_rim (v : V) (d : D) (a : C) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.rim i v d a

  /- Shifted projection positivity implies fuzzy through support. -/

  shine_fuzzy (v : V) (d : D) (t k : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.shine i v d t k a → x.fuzzyH i v d.opp t a

  /- Tangent sector excludes contact at either rail in this sense. -/

  tan_not_rail (v : V) (d : D) (t : Bool) (a : C) :
    s.All fun i => x.tan i v d t a → ¬ x.railY i v d t a
  tan_not_opp_rail (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.tan i v d t a → ¬ x.railY i v d.opp t a

  /- Tangent hulls hitting a bin boundary, at a crown. -/

  rim_seat (v : V) (d : D) (a : C) :
    s.All fun i => x.rim i v d a → x.seat i v a
  rim_y (v : V) (d : D) (a : C) :
    s.All fun i => x.crown i v → x.Y i v d.even a → x.rim i v d a
  rim_tan (v : V) (d : D) (t : Bool) (a : C) :
    s.All fun i => x.tan i v d t a → x.rim i v d a
  rim_opp (v : V) (d : D) (a : C) : d.ok s.lot →
    s.All fun i => x.rim i v d a → ¬ x.rim i v d.opp a
  rim_apart (v : V) (d : D) (a b : C) : VPair a b →
    s.All fun i => x.G i v (pair a b) → x.rim i v d a → ¬ x.rim i v d b

  /- If no tangent there, a hit needs tangents strictly on both sides.
     Conversely with such a straddle, the hull hits one of the opposite boundaries. -/

  rim_inner (v : V) (d : D) (a : C) : d.ok s.lot →
    s.All fun i => x.rim i v d a → ¬ x.Y i v d.even a → x.innerY i v d.even a
  rim_inner_opp (v : V) (d : D) (a : C) : d.ok s.lot →
    s.All fun i => x.rim i v d a → ¬ x.Y i v d.even a → x.innerY i v d.opp.even a
  rim_straddle (v : V) (d : D) (a : C) : d.ok s.lot →
    s.All fun i => x.seat i v a → x.innerY i v d.even a → x.innerY i v d.opp.even a →
      x.rim i v d a ∨ x.rim i v d.opp a

/-!
## Regal schema: links

Near/far signed contacts from crowns, and pair tokens.
-/

structure Links (s : Stage) extends Light s where
  /-- Here receiving a token: we are a crown, and get a payment. -/
  coin : s.Slot → V → D → Mask → Prop

/-- Signed contact, negative (near, u = false) or positive (far, u = true). -/
def Links.signed {s : Stage} (x : Links s) (i : s.Slot) (v : V) (d : D) (u : Bool) (a : C) :
    Prop :=
  if u then x.far i v d a else x.near i v d a

structure LinksRules {s : Stage} (x : Links s) : Prop where
  prev : LightRules x.toLight
  rigid_coin (v : V) (d : D) (p : Mask) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.coin i v d p

  /- Partition of the crown colors shared with the neighbor. -/

  sign_seat (v : V) (d : D) (u : Bool) (a : C) :
    s.All fun i => x.signed i v d u a → x.seat i v a
  sign_unique (v : V) (d : D) (a : C) :
    s.All fun i => x.near i v d a → ¬ x.far i v d a
  sign_shared (v : V) (d : D) (u : Bool) (a : C) : Step s.lot v d →
    s.All fun i => x.signed i v d u a → x.M i (v.step d) a
  sign_some (v : V) (d : D) (a : C) : Step s.lot v d →
    s.All fun i => x.seat i v a → x.M i (v.step d) a → x.near i v d a ∨ x.far i v d a
  sign_agree (v : V) (d : D) (a : C) : Step s.lot v d →
    s.All fun i => x.near i v d a → ¬ x.far i (v.step d) d.opp a

  /- Sector and through tangent implications. -/

  sign_shine (v : V) (d : D) (u k : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.signed i v d u a → x.shine i v (d.flip u) k k a
  sign_outer (v : V) (d : D) (u : Bool) (a : C) : d.ok s.lot →
    s.All fun i =>
      x.signed i v d u a → ¬ x.innerH i v (d.flip u).even a
  sign_inner (v : V) (d : D) (u : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.signed i v d u a → x.innerH i v (back d u).even a

  /- Consecutive crown colors. -/

  near_opp (v : V) (d : D) (a b : C) : d.ok s.lot →
    s.All fun i => x.next i v a b → x.near i v d a → ¬ x.near i v d.opp b
  pin_left (v : V) (d : D) (u : Bool) (a b : C) : Step s.lot v d →
    s.All fun i =>
      x.next i v a b → x.signed i v d u a → x.signed i v d (!u) b →
        x.railH i (v.step d) d.opp u a
  pin_right (v : V) (d : D) (u : Bool) (a b : C) : Step s.lot v d →
    s.All fun i =>
      x.next i v a b → x.signed i v d u a → x.signed i v d (!u) b →
        x.railH i (v.step d) d.opp u b
  pin_pay (v : V) (d : D) (a b : C) : Step s.lot v d ∧ VPair a b →
    s.All fun i =>
      x.E i v (pair a b) → x.near i v d a → x.far i v d b →
        x.pay i (v.step d) d.opp (pair a b)

  /- Tokens and pay. -/

  pay_read (v : V) (d : D) (p : Mask) : p.card = 2 →
    s.All fun i => x.pay i v d p ↔ x.B i v d false p ∨ x.B i v d true p
  pay_g (v : V) (d : D) (p : Mask) :
    s.All fun i => x.pay i v d p → x.G i v p
  pay_e (v : V) (d : D) (p : Mask) : Step s.lot v d →
    s.All fun i => x.pay i v d p → x.E i (v.step d) p
  coin_def (v : V) (d : D) (p : Mask) :
    s.All fun i => ¬ x.coin i v d p ↔ ¬ x.crown i v ∨ ¬ x.pay i v d p
  coin_signs (v : V) (d : D) (u : Bool) (a b : C) : VPair a b →
    s.All fun i => x.coin i v d (pair a b) → x.signed i v d u a ∨ x.signed i v d u b
  coin_iff_back (v : V) (d : D) (a b : C) : Step s.lot v d ∧ VPair a b →
    s.All fun i =>
      x.E i (v.step d) (pair a b) → x.near i v d a → x.far i v d b →
        x.coin i v d (pair a b)

  /- A payment to a crown excludes payment of that pair to anyone else:
     opposite signs confine the common locus to one circle. -/

  coin_unique (v : V) (d e : D) (p : Mask) :
    Step s.lot v d ∧ e.ok s.lot ∧ d ≠ e →
    s.All fun i => x.coin i (v.step d) d.opp p → ¬ x.pay i (v.step e) e.opp p

/-!
## Regal schema: transverse force rule
-/

structure Force (s : Stage) extends Links s where
  /-- There is a cluster letter disjoint from the given pair mask, either side. -/
  dodge : s.Slot → V → D → Mask → Prop

structure ForceRules {s : Stage} (x : Force s) : Prop where
  prev : LinksRules x.toLinks
  rigid_dodge (v : V) (d : D) (p : Mask) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.dodge i v d p

  /- Transverse incoming rails force a blocker. -/

  dodge_def (v : V) (d : D) (p : Mask) :
    s.All fun i => x.dodge i v d p ↔ x.miss i v d false p ∨ x.miss i v d true p
  transverse (v : V) (d e : D) (p : Mask) :
    Step s.lot v d ∧ e.ok s.lot ∧ e ≠ d ∧ e ≠ d.opp ∧ p.card = 2 →
    s.All fun i =>
      x.E i (v.step d) p → ¬ x.dodge i (v.step e) e.opp p → x.G i v p
  transverse_coin (v : V) (d e : D) (p : Mask) :
    Step s.lot v d ∧ e.ok s.lot ∧ e ≠ d ∧ e ≠ d.opp ∧ p.card = 2 →
    s.All fun i =>
      x.E i (v.step d) p → ¬ x.dodge i (v.step e) e.opp p →
        x.crown i v → x.coin i v d p
  transverse_color (v : V) (d e : D) (a : C) :
    Step s.lot v d ∧ e.ok s.lot ∧ e ≠ d ∧ e ≠ d.opp →
    s.All fun i =>
      x.M i (v.step d) a →
        ¬ x.railH i (v.step e) e.opp false a ∨ ¬ x.railH i (v.step e) e.opp true a

  /- At low multiplicity, missing interface at present pair sharing
     one endpoint color with a neighbor implies sharing the third color. -/

  no_interface (v : V) (d : D) (a b c : C) :
    Step s.lot v d ∧ VPair a b ∧ c < 6 ∧ c ≠ a ∧ c ≠ b →
    s.All fun i =>
      ¬ x.m i v 4 → x.M i v a → x.M i v b → ¬ x.E i v (pair a b) →
        x.M i (v.step d) a → x.M i v c → x.M i (v.step d) c

/-!
## Complete Regal schema

The final layer expresses monadic rules about jumps/rails as phases sweep
freely. It slightly strengthens the Wave exclusions:

* If (on two rails in order, possibly the same rail) letters accumulate on
  which a color indicator takes respectively value `u` and value `!u`, set
  a global flag requiring a jump with this change of value.
* Each occurring letter is required to appear in some open sweep interval,
  specifically as the right sample at a jump in the interval; and we may
  stipulate an *entrance*, i.e., that the left sample differs, unless the
  interval's first letter (right sample at the starting endpoint) is already
  this letter.
-/

section

/-- At fixed position and moving direction. -/
def sweep (l : Lot) (v : V) (d : D) : Prop :=
  v.fixed l ∧ d.ok l ∧ ¬ fixedPhase l d.j

/-- Four rails, in angular order, in the sweep interval with moving
direction d: start-right, d-left, d-right, end-left. -/
abbrev Spot := BitVec 2

def atDir (l : Lot) (d : D) (k : Spot) : D :=
  if k = 0 then d.prev l else if k = 3 then d.next l else d

def atSide (k : Spot) : Bool := k == 0 || k == 2

structure Symbols (s : Stage) extends Force s where
  /-- Flag for a jump at d with left value u and opposite right value. -/
  wave : s.Slot → V → D → C → Bool → Prop
  /-- The sample equals the given mask. -/
  exactA : s.Slot → V → D → Bool → Mask → Prop

namespace Symbols

variable {s : Stage} (x : Symbols s) (i : s.Slot)

def colorVal (v : V) (d : D) (t : Bool) (a : C) (u : Bool) : Prop :=
  if u then x.A i v d t a else ¬ x.A i v d t a

/-- Some cluster letter on rail k with color value u. -/
def railVal (v : V) (d : D) (k : Spot) (a : C) (u : Bool) : Prop :=
  if u then x.railY i v (atDir s.lot d k) (atSide k) a
  else ¬ x.railH i v (atDir s.lot d k) (atSide k) a

def entrance (v : V) (d : D) (p : Mask) : Prop :=
  x.exactA i v d true p ∧
    (x.exactA i v (d.prev s.lot) true p ∨ ¬ x.exactA i v d false p)

end Symbols

structure Rules {s : Stage} (x : Symbols s) : Prop where
  prev : ForceRules x.toForce
  rigid_wave (v : V) (d : D) (a : C) (u : Bool) :
    s.Rigid fun i => x.wave i v d a u
  rigid_exactA (v : V) (d : D) (t : Bool) (p : Mask) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.exactA i v d t p

  exactA_def (v : V) (d : D) (t : Bool) (p : Mask) :
    s.All fun i => ¬ x.exactA i v d t p ↔ ¬ Exactly p (x.A i v d t)

  rail_change (v : V) (d : D) (k j : Spot) (a : C) (u : Bool) :
    sweep s.lot v d → k ≤ j →
    s.All fun i => x.railVal i v d k a u → x.railVal i v d j a (!u) → x.wave i v d a u

  want_change (v : V) (d : D) (a : C) (u : Bool) :
    sweep s.lot v d →
    s.Want
      (fun i => x.wave i v d a u)
      (fun i => x.colorVal i v d false a u ∧ x.colorVal i v d true a (!u))

  want_letter (v : V) (p : Mask) : moving s.lot ≠ 0 → v.fixed s.lot →
    s.Want
      (fun i => x.G i v p)
      (fun i => ∃ d, sweep s.lot v d ∧ x.entrance i v d p)

end

end OAI.Geometry.PlaneColoring.Regal
