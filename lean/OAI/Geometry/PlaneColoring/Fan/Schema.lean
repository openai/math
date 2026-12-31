module

public import OAI.Geometry.PlaneColoring.Fan.Schema.Test

/-!
# Complete Fan schema

`Sig` and `Rules` collect all the observation symbols and rule families.
The final layer compares approaches at neighbors. Side observations
are grouped by the strict sign of distance to the neighbor minus one.
They participate in twist exclusions for opposite signs. The bond rule
states an analogous constraint for pairs of arriving rails.

See `Fan.Model.Guarantee` for how these rules are used.
-/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Fan.Schema

open FiniteModel

/-- Positive sign of an arrival with center in direction e, relative
to the neighbor in direction d. For e ≠ d; the other sign is negative. -/
def outer (d e : D) (t : Bool) : Bool :=
  let b := (e.flip t).even
  e == d.opp ||
    (if d.even < 48 then decide (d.even < b ∧ b < d.even + 48)
     else decide (d.even < b ∨ b < d.even - 48))

/-- Twist either from opposite strict signs, or a unit translation. -/
def twisting (d e : D) (t : Bool) (f : D) (u : Bool) : Prop :=
  (e ≠ d ∧ f ≠ d.opp ∧ outer d e t ≠ outer d.opp f u) ∨
  (e = f ∧ t = u ∧ (e = d ∨ e = d.opp))

/-- Validity and twist guard for bond rule. Two receivers,
centers addressed by directions e, f from them. -/
def bondGuard (l : Lot) (v : V) (d e : D) (t : Bool) (f : D) (u : Bool) : Prop :=
  Step l v d ∧ e.ok l ∧ Step l (v.step d) f ∧ twisting d e t f u

end OAI.Geometry.PlaneColoring.Fan.Schema

namespace OAI.Geometry.PlaneColoring.Fan
open FiniteModel Schema

structure Sig (s : Stage) extends Test s where
  sideY : s.Slot → V → D → Bool → C → Prop
  sideH : s.Slot → V → D → Bool → C → Prop
  sideE : s.Slot → V → D → Bool → Mask → Prop

structure Rules {s : Stage} (x : Sig s) : Prop where
  prev : TestRules x.toTest
  rigid_sideY (v : V) (d : D) (u : Bool) (a : C) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.sideY i v d u a
  rigid_sideH (v : V) (d : D) (u : Bool) (a : C) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.sideH i v d u a
  rigid_sideE (v : V) (d : D) (u : Bool) (p : Mask) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.sideE i v d u p

  /- Y and H side data, and strict twist rule. -/

  sideY_def (v : V) (d : D) (u : Bool) (a : C) : d.ok s.lot →
    s.All fun i =>
      x.sideY i v d u a ↔ x.innerY i v (back d u).even a ∨ x.partY i v d (half false u) a ∨
      x.partY i v d.opp (half true u) a
  sideH_def (v : V) (d : D) (u : Bool) (a : C) : d.ok s.lot →
    s.All fun i =>
      x.sideH i v d u a ↔ x.innerH i v (back d u).even a ∨ x.partH i v d (half false u) a ∨
      x.partH i v d.opp (half true u) a
  sideY_rail (v : V) (d e : D) (t : Bool) (a : C) : Step s.lot v e ∧ d.ok s.lot ∧ e ≠ d →
    s.All fun i => x.railY i (v.step e) e.opp t a → x.sideY i v d (outer d e t) a
  sideH_rail (v : V) (d e : D) (t : Bool) (a : C) : Step s.lot v e ∧ d.ok s.lot ∧ e ≠ d →
    s.All fun i => x.railH i (v.step e) e.opp t a → x.sideH i v d (outer d e t) a
  sideY_cover (v : V) (d : D) (a : C) : d.ok s.lot →
    s.All fun i => x.M i v a ↔ x.sideY i v d false a ∨ x.sideY i v d true a
  sideH_cover (v : V) (d : D) (a : C) : d.ok s.lot →
    s.All fun i => x.solid i v a → x.sideH i v d false a ∨ x.sideH i v d true a
  side_sub (v : V) (d : D) (u : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.sideH i v d u a → x.sideY i v d u a
  side_thru (v : V) (d : D) (u : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.sideH i v d u a → x.thru i v a
  side_twist (v : V) (d : D) (u : Bool) (a : C) : Step s.lot v d →
    s.All fun i => x.sideH i v d u a → ¬ x.sideY i (v.step d) d.opp (!u) a

  /- Twist involving both a rail and its center. -/

  axial_Y (v : V) (d : D) (t u : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.partY i v (d.flip u) (half u (t ^^ u)) a → ¬ x.railH i v d t a
  axial_H (v : V) (d : D) (t u : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.partH i v (d.flip u) (half u (t ^^ u)) a → ¬ x.railY i v d t a

  /- Side E inclusion, probe and side hints. -/

  sideE_inner (v : V) (d : D) (u : Bool) (k : Bin) (p : Mask) :
    d.ok s.lot ∧ k.ok s.lot ∧ (back d u).even.inner k →
    s.All fun i => x.patchE i v k whole p → x.sideE i v d u p
  sideE_half (v : V) (d : D) (u t : Bool) (p : Mask) : d.ok s.lot →
    s.All fun i => x.patchE i v (d.flip t).even (half t u) p → x.sideE i v d u p
  side_probe (v : V) (d : D) (u : Bool) (p : Mask) : Step s.lot v d →
    s.All fun i => x.sideE i v d u p → ¬ x.R i (v.step d) p
  side_thin (v : V) (d : D) (u : Bool) (e : D) (p : Mask) :
    Step s.lot v d ∧ e.ok s.lot → (back d u).even.inner e.even ∨ (u = true ∧ (e = d ∨ e = d.opp)) →
    s.All fun i => x.sideE i (v.step d) d.opp (!u) p → ¬ Within p (x.partY i v e thin)
  side_test (v : V) (d : D) (u : Bool) (e : D) (t : Bool) (p : Mask) :
    Step s.lot v d ∧ e.ok s.lot → (back d u).even.inner (shiftedGap s.lot e t) →
    s.All fun i => x.sideE i (v.step d) d.opp (!u) p → ¬ Within p (x.partY i v e (test t))

  /- Rail bond. -/

  bond_multi (v : V) (d e : D) (t : Bool) (f : D) (u : Bool) (p : Mask) :
    bondGuard s.lot v d e t f u →
    s.All fun i =>
      (if p.card = 2 then x.railE i (v.step e) e.opp t p else x.B i (v.step e) e.opp t p) →
      x.miss i ((v.step d).step f) f.opp u p
  bond_color (v : V) (d e : D) (t : Bool) (f : D) (u : Bool) (a : C) :
    bondGuard s.lot v d e t f u →
    s.All fun i => x.railY i (v.step e) e.opp t a → ¬ x.railH i ((v.step d).step f) f.opp u a

end OAI.Geometry.PlaneColoring.Fan
