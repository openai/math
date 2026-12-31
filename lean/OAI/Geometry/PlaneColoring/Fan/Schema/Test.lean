module

public import OAI.Geometry.PlaneColoring.Fan.Schema.Cell

/-!
# Fan schema IV — tests and arc law

At a direction d and small shift with sense t, the two opposite
perpendicular directions test patches indexed at d and its opposite
(tags `test t`). In addition to their patch axioms, they transfer data
to the shifted gap and extreme cell, and give a pair test (`U`).

At a rail, we mark *free* colors for each of the two sides, constrained
by fuzzy halves here and by bank patches at the arrival point.
-/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Fan.Schema

open FiniteModel

def shiftedGap (l : Lot) (d : D) (t : Bool) : Bin :=
  (if t then d else d.prev l).gap

/-- Patches receiving test data. -/
def receives (l : Lot) (d : D) (t : Bool) (k : Bin) (h : Tag) : Prop :=
  (k = shiftedGap l d t ∧ h = whole) ∨
  (k = d.even ∧ (h = whole ∨ h = half false t ∨ h = half true (!t)))

structure Test (s : Stage) extends Cell s where
  /-- Union of colors on opposite tests. -/
  U : s.Slot → V → D → Bool → C → Prop
  /-- Residual after removing two sampled readings. -/
  residual : s.Slot → V → D → Bool → C → Prop
  /-- Free on a side of the rail. -/
  free : s.Slot → V → D → Bool → Bool → C → Prop
  /-- At least four colors in the bank union. -/
  four : s.Slot → V → D → Bool → Prop

structure TestRules {s : Stage} (x : Test s) : Prop where
  prev : CellRules x.toCell
  rigid_residual (v : V) (d : D) (t : Bool) (a : C) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.residual i v d t a
  rigid_free (v : V) (d : D) (t u : Bool) (a : C) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.free i v d t u a
  rigid_four (v : V) (d : D) (t : Bool) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.four i v d t

  /- The opposite tests and their constraints. -/

  test_transferY (v : V) (d : D) (t : Bool) (k : Bin) (h : Tag) (a : C) :
    d.ok s.lot ∧ receives s.lot d t k h →
    s.All fun i => x.partY i v d (test t) a → x.patchY i v k h a
  test_transferH (v : V) (d : D) (t : Bool) (k : Bin) (h : Tag) (a : C) :
    d.ok s.lot ∧ receives s.lot d t k h →
    s.All fun i => x.partH i v d (test t) a → x.patchH i v k h a
  test_transferE (v : V) (d : D) (t : Bool) (k : Bin) (h : Tag) (p : Mask) :
    d.ok s.lot ∧ receives s.lot d t k h →
    s.All fun i => x.patchE i v d.even (test t) p → x.patchE i v k h p
  test_no_O (v : V) (d : D) (t : Bool) (p : Mask) : d.ok s.lot →
    s.All fun i => x.patchE i v d.even (test t) p → ¬ x.O i v p
  test_tame (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.partY i v d (test t) a → x.partY i v d.opp (test t) a → ¬ x.tame i v a

  U_def (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.U i v d t a ↔ x.partY i v d (test t) a ∨ x.partY i v d.opp (test t) a
  residual_def (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i => ¬ x.residual i v d t a ↔ ¬ x.M i v a ∨ x.A i v d t a ∨ x.A i v d.opp t a
  U_residual (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.U i v d t a → x.residual i v d t a
  U_multi (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot ∧ a < 6 →
    s.All fun i => x.hard i v → AnyOther a (x.U i v d t)
  U_exact (v : V) (d : D) (t : Bool) (p : Mask) : d.ok s.lot ∧ p.card = 2 →
    s.All fun i => Exactly p (x.U i v d t) → x.R i v p
  residual_multi (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot ∧ a < 6 →
    s.All fun i => x.hard i v → AnyOther a (x.residual i v d t)
  residual_pair (v : V) (d : D) (t : Bool) (p : Mask) : d.ok s.lot ∧ p.card = 2 →
    s.All fun i => x.hard i v → Within p (x.residual i v d t) → x.R i v p

  /- For a rail addressed at center `v` in direction `d` with sense `t`, the arrival
     bin has index `back d t`. This is `d` for positive sense and `d.opp` otherwise. -/

  free_obstruction (v : V) (d : D) (t u : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.free i v d t u a → ¬ x.fuzzyH i v (d.flip u) t a
  free_bank (v : V) (d : D) (t u : Bool) (h : Tag) (a : C) :
    Step s.lot v d ∧ (h = half t u ∨ (u = true ∧ h = thin)) →
    s.All fun i => x.free i v d t u a → x.partY i (v.step d) (back d t) h a
  free_coverage (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.railY i v d t a → x.free i v d t false a ∨ x.free i v d t true a
  free_hits (v : V) (d : D) (t u : Bool) (p : Mask) : d.ok s.lot →
    s.All fun i => x.B i v d t p → Hits p (x.free i v d t u)
  free_again (v : V) (d : D) (t u : Bool) (p : Mask) (a : C) : d.ok s.lot ∧ a < 6 →
    s.All fun i =>
      x.B i v d t p → x.fuzzyY i v (d.flip u) t a →
      Hits (p &&& (~~~(single a))) (x.free i v d t u)

  /- Two banks jointly require four colors in a blocking configuration. -/

  four_of (v : V) (d : D) (t : Bool) (p : Mask) : Step s.lot v d ∧ p.card = 2 →
    s.All fun i =>
      x.G i (v.step d) p → Contains p (x.railY i v d t) → x.miss i v d t p ∨ x.four i v d t
  bank_union (v : V) (d : D) (t : Bool) (h : Tag) (p : Mask) :
    Step s.lot v d ∧ (h = whole ∨ h = half (!t) true) ∧ p.card = 3 →
    s.All fun i => x.four i v d t → ¬ Within p (x.patchY i (v.step d) (back d t).even h)
  rail_at_end (v : V) (d : D) (t : Bool) (a : C) : Step s.lot v d →
    s.All fun i => x.railY i v d t a → x.M i (v.step d) a
  rail_thru (v : V) (d : D) (t : Bool) (a : C) : Step s.lot v d →
    s.All fun i => x.railH i v d t a → x.thru i (v.step d) a
  rail_edge (v : V) (d : D) (t : Bool) (p : Mask) : Step s.lot v d →
    s.All fun i => x.railE i v d t p → x.E i (v.step d) p

end OAI.Geometry.PlaneColoring.Fan.Schema
