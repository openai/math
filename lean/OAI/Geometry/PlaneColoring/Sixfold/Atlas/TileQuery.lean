module

public import OAI.Geometry.PlaneColoring.Sixfold.TileAtlas
public import OAI.Geometry.PlaneColoring.Sixfold.Wheel.Schema

/-!
# Query family on a tile atlas

Loops enumerate the assumption literals available for each tile. All that
matters for soundness is that an actual observation matching a tile justifies
the literals the loops use (Bridge).
-/

open OAI.Tactic

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Atlas
open FiniteModel Fan Wheel

def test (T : Atlas) (r : Row) (m : Mask) (p : Prop) : Prop :=
  ((T.pos r).getLsbD m.toNat → p) ∧ ((T.neg r).getLsbD m.toNat → ¬ p)

/-- Loop over rails (j,t,k) with payload index of width w. -/
def rails (T : Atlas) (r : Row) (w : Nat) (p : J → Bool → J → BitVec w → Prop) : Prop :=
  AllRange 0 ((T.count r) ++ 0#(4+w)) fun a =>
    let j := a.extractLsb' (4+w) 3
    let t := a.getLsbD (3+w)
    let k := a.extractLsb' w 3
    -- Explicit guards let us justify the literals without reasoning
    -- about packing. The high endpoint just speeds up the untrusted grounder.
    (j < T.count r ∧ k < 6) → p j t k (a.setWidth w)

def tests (T : Atlas) (r : Row) {s : Stage} (x : Atoms s) (i : s.Slot) : Prop :=
  (AllRange 0 (T.count r) fun j =>
    ((T.ord r).getLsbD j.toNat → x.ord i j) ∧
    ((T.reg r).getLsbD j.toNat → x.reg i j)) ∧
  (∀ p, letter p → T.test r p (x.eligible i p)) ∧
  (∀ p : Mask, p.card = 2 → T.test r (~~~p) (x.res i p)) ∧
  (T.rails r 0 fun j t k _ =>
    let m := field (T.pick r j t) k
    m ≠ 0 → x.pick i (dir k j) t m) ∧
  (T.rails r 3 fun j t k c =>
    (c < 6 ∧ (T.ban r j t k).getLsbD (single c).toNat) →
    x.unanimous i (dir k j) t c) ∧
  (T.rails r 6 fun j t k a =>
    letter a → (T.ban r j t k).getLsbD a.toNat →
    ¬ x.may i (dir k j) t a)

def lot (T : Atlas) (r : Row) : Lot := 0#26 ++ 6#3 ++ T.count r

def Goal (T : Atlas) {s : Stage} (x : Atoms s) : Prop :=
  s.Check T.n T.lot (fun _ => 0) (fun _ => True) fun r i => ¬ T.tests r x i

def Certificate (T : Atlas) : Prop :=
  ∀ {s : Stage} (x : Atoms s), Rules x → T.Goal x

end Atlas
