module

public import OAI.Geometry.PlaneColoring.Fan.Schema.Neighbor

/-!
# Fan schema III — bins, cells and cuts

In addition to whole bins, we have cut cells at even bins. There are
two arriving rails in such a bin conceptually, with senses negative
then positive in CCW order. Cutting at a rail means restricting to
one of the two strict sides of its circle: this gives the two half cells.
One may cut again, yielding in particular the thin cell between the
rails (positive wrt both). Our rules split observations successively
at such cuts. This also accommodates the choice not to instantiate
a cut if some neighboring vertex is not observed in a finite check,
while all cells are still available in the signature.

Cells, bins and the two beam tests per direction (viewed as neighborhoods
of shifted perpendicular rays) are all *patches* and carry Y/H/E
(tangent, through tangent, interface) observations. We index patches by
bin and tag; tests are indexed at the even bin they approximate for
small offset, although their actual directions lie in a gap bin.
-/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Fan.Schema

open FiniteModel

/-- Patch tag in a bin. -/
abbrev Tag := BitVec 3

def half (cut side : Bool) : Tag := (0#1 ++ BitVec.ofBool cut) ++ BitVec.ofBool side
def test (t : Bool) : Tag := 2#2 ++ BitVec.ofBool t
def thin : Tag := 6
def whole : Tag := 7

def validPatch (l : Lot) (k : Bin) (h : Tag) : Prop :=
  k.ok l ∧ (k.gap = false ∨ h = whole)

def back (d : D) (t : Bool) : D := d.flip (!t)

structure Cell (s : Stage) extends Neighbor s where
  /-- Y observations for cut cells and tests. -/
  partY : s.Slot → V → D → Tag → C → Prop
  /-- Through version of partY. -/
  partH : s.Slot → V → D → Tag → C → Prop
  /-- Interface observations for all patches. -/
  patchE : s.Slot → V → Bin → Tag → Mask → Prop
  /-- More than one color observed on the patch. -/
  mixed : s.Slot → V → Bin → Tag → Prop

namespace Cell

variable {s : Stage} (x : Cell s) (i : s.Slot) (v : V)

def patchY (k : Bin) (h : Tag) (a : C) : Prop :=
  if h = whole then x.Y i v k a else x.partY i v k.dir h a

def patchH (k : Bin) (h : Tag) (a : C) : Prop :=
  if h = whole then x.H i v k a else x.partH i v k.dir h a

/-- Core of the arriving rail addressed by even bin direction and sense. -/
def core (d : D) (t : Bool) (a : C) : Prop :=
  x.railH i (v.step (d.flip t)) (back d t) t a

def arrivingE (d : D) (t : Bool) (p : Mask) : Prop :=
  x.railE i (v.step (d.flip t)) (back d t) t p

end Cell

def fixedPart (l : Lot) (d : D) (h : Tag) : Prop :=
  d.fixed l ∧ h ≠ test false ∧ h ≠ test true

structure CellRules {s : Stage} (x : Cell s) : Prop where
  prev : NeighborRules x.toNeighbor
  rigid_partY (v : V) (d : D) (h : Tag) (a : C) : v.fixed s.lot ∧ fixedPart s.lot d h →
    s.Rigid fun i => x.partY i v d h a
  rigid_partH (v : V) (d : D) (h : Tag) (a : C) : v.fixed s.lot ∧ fixedPart s.lot d h →
    s.Rigid fun i => x.partH i v d h a
  rigid_patchE (v : V) (k : Bin) (h : Tag) (p : Mask) :
    v.fixed s.lot ∧ k.gap = false ∧ fixedPart s.lot k.dir h →
    s.Rigid fun i => x.patchE i v k h p
  rigid_mixed (v : V) (k : Bin) (h : Tag) :
    v.fixed s.lot ∧ k.gap = false ∧ fixedPart s.lot k.dir h →
    s.Rigid fun i => x.mixed i v k h

  /- Patch rules. -/

  patch_nonempty (v : V) (k : Bin) (h : Tag) : validPatch s.lot k h →
    s.All fun i => AnyColor (x.patchY i v k h)
  patch_through_color (v : V) (k : Bin) (h : Tag) (a : C) : validPatch s.lot k h →
    s.All fun i => x.patchH i v k h a → x.patchY i v k h a
  patch_color_mem (v : V) (k : Bin) (h : Tag) (a : C) : validPatch s.lot k h →
    s.All fun i => x.patchY i v k h a → x.M i v a
  patch_thru (v : V) (k : Bin) (h : Tag) (a : C) : validPatch s.lot k h →
    s.All fun i => x.patchH i v k h a → x.thru i v a
  patch_incident (v : V) (k : Bin) (h : Tag) (a b : C) : validPatch s.lot k h ∧ VPair a b →
    s.All fun i => x.patchE i v k h (pair a b) → x.patchY i v k h a
  patch_subedge (v : V) (k : Bin) (h : Tag) (p : Mask) : validPatch s.lot k h →
    s.All fun i => x.patchE i v k h p → x.E i v p

  patch_multi (v : V) (k : Bin) (h : Tag) (a b : C) : validPatch s.lot k h ∧ VPair a b →
    s.All fun i => x.patchY i v k h a → x.patchY i v k h b → x.mixed i v k h
  patch_partner (v : V) (k : Bin) (h : Tag) (a : C) : validPatch s.lot k h ∧ a < 6 →
    s.All fun i =>
      x.mixed i v k h → x.patchY i v k h a → AnyOther a fun b => x.patchE i v k h (pair a b)
  patch_single (v : V) (k : Bin) (h : Tag) (a : C) : validPatch s.lot k h ∧ a < 6 →
    s.All fun i => x.patchH i v k h a ∨ AnyOther a (x.patchY i v k h)
  patch_solid (v : V) (k : Bin) (h : Tag) (a : C) : validPatch s.lot k h ∧ h ≠ thin ∧ a < 6 →
    s.All fun i => x.solid i v a ∨ AnyOther a (x.patchY i v k h)

  /- Partition rules for the two cuts. -/

  split_Y (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i =>
      x.Y i v d.even a ↔ x.partY i v d (half t false) a ∨ x.partY i v d (half t true) a
  split_H (v : V) (d : D) (t : Bool) (a : C) : Step s.lot v d →
    s.All fun i =>
      x.H i v d.even a ↔ x.partH i v d (half t false) a ∨ x.partH i v d (half t true) a ∨
      x.core i v d t a
  split_E (v : V) (d : D) (t : Bool) (p : Mask) : Step s.lot v d →
    s.All fun i =>
      x.patchE i v d.even whole p ↔ x.patchE i v d.even (half t false) p ∨
      x.patchE i v d.even (half t true) p ∨ x.arrivingE i v d t p

  resplit_Y (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i =>
      x.partY i v d (half (!t) true) a ↔ x.partY i v d (half t false) a ∨ x.partY i v d thin a
  resplit_H (v : V) (d : D) (t : Bool) (a : C) : Step s.lot v d →
    s.All fun i =>
      x.partH i v d (half (!t) true) a ↔ x.partH i v d (half t false) a ∨ x.partH i v d thin a ∨
      x.core i v d t a
  resplit_E (v : V) (d : D) (t : Bool) (p : Mask) : Step s.lot v d →
    s.All fun i =>
      x.patchE i v d.even (half (!t) true) p ↔ x.patchE i v d.even (half t false) p ∨
      x.patchE i v d.even thin p ∨ x.arrivingE i v d t p

  edge_recovered (v : V) (p : Mask) :
    s.All fun i => x.E i v p → ∃ k : Bin, k.ok s.lot ∧ x.patchE i v k whole p
  /- Semicircles. -/

  innerY_def (v : V) (k : Bin) (a : C) :
    s.All fun i => x.innerY i v k a ↔ ∃ b : Bin, (b.ok s.lot ∧ k.inner b) ∧ x.Y i v b a
  innerH_def (v : V) (k : Bin) (a : C) :
    s.All fun i => x.innerH i v k a ↔ ∃ b : Bin, (b.ok s.lot ∧ k.inner b) ∧ x.H i v b a

  fuzzyY_def (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.fuzzyY i v d t a ↔ x.innerY i v d.even a ∨ x.Y i v (d.flip t).even a
  fuzzyH_def (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.fuzzyH i v d t a ↔ x.innerH i v d.even a ∨ x.H i v (d.flip t).even a
  fuzzyY_cover (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.M i v a ↔ x.fuzzyY i v d t a ∨ x.fuzzyY i v d.opp t a
  fuzzyH_cover (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.thru i v a ↔ x.fuzzyH i v d t a ∨ x.fuzzyH i v d.opp t a

  tame_missing (v : V) (a : C) :
    s.All fun i => x.tame i v a → ∃ k : Bin, k.ok s.lot ∧ ¬ x.innerY i v k a
  contact_missing (v : V) (a : C) :
    s.All fun i => x.contact i v a → ∃ k : Bin, k.ok s.lot ∧ ¬ x.innerH i v k a
  tame_of_missing (v : V) (d : D) (a : C) : d.ok s.lot →
    s.All fun i => x.M i v a → x.innerY i v d.even a ∨ x.tame i v a
  solid_inner (v : V) (k : Bin) (a : C) : k.ok s.lot →
    s.All fun i => x.H i v k a → x.innerH i v k a → x.solid i v a
  solid_cover (v : V) (d : D) (a : C) : d.ok s.lot →
    s.All fun i => x.solid i v a → x.innerH i v d.even a ∨ x.innerH i v d.opp.even a

end OAI.Geometry.PlaneColoring.Fan.Schema
