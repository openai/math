module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.VenueLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Awning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StaticExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mast

/-!
# Stability tests on panes

For a given finite set of axes, choose pools to furnish augmentation
and removals (`Awning`). For long slabs on a subset of these axes, take
the augmented plate cube (with these slabs),
in our target category via the tags; all axes have removals, so
this cube is exact below top. Thus the pane, which is its nonempty
face part, is exact below top except in degree 1 where we see
the augmentation term. The same identification works on narrowing
slabs and/or restricting to fewer axes.

Positive widths strictly shorter than the long slabs comes from
`Standard`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Rect

/-- Longer than reference width; enough for split activation
(so we needn't always assume `Cfg.Long`). -/
def Slab.Ample (I : Slab) := b₀ < Real.exp I.hi - Real.exp I.lo

lemma ample_of_long (p : Site) {I : Slab} (h : p.cfg.Long I) : I.Ample :=
  lt_of_le_of_lt (show b₀ ≤ T₀ from by unfold b₀; linarith [T₀_large]) h

end BSD.P4.Rect

namespace BSD.P4.Rect.Venue
open SharedCat Seat

attribute [local instance] Abelian.hasFiniteBiproducts

variable {cat : Type*} [Category* cat] [Abelian cat]
variable {C : Context} {p : Site} {Y : Primary}
variable {D E : Backdrop C} {A : Set ℝ}
variable {X : Raw p.cfg cat} {y : p.Admits Y} (g : Venue D E A y X)

structure Canopy (J : Finset ℝ) where
  within : ↑J ⊆ A
  P : Pool C
  Q : Pool C
  inclP : P.active ⊆ g.S
  inclQ : Q.active ⊆ g.S
  room : Disjoint P.active (D.foot J)
  spare : Disjoint Q.active (D.foot J)
  apart : Disjoint Q.active P.active
  H : Log.Raw C.R.A
  awn : D.Awning Y P H

variable {J K : Finset ℝ}

lemma canopy (hw : ↑J ⊆ A) : Nonempty (Canopy g J) := by
  obtain ⟨P,h⟩ := Pool.exists_within C (Set.sdiff_subset.trans g.incl)
    (g.inf.sdiff (D.foot_finite J))
  have k : Disjoint P.active (D.foot J) :=
    Set.disjoint_left.mpr (fun _ m => (h m).2)
  have i : P.active ⊆ g.S := fun _ m => (h m).1
  obtain ⟨H,⟨b⟩⟩ := D.awning_exists Y (P.sub 0)
  exact ⟨⟨hw,P.sub 0,P.sub 1,(P.sub_active 0).trans i,(P.sub_active 1).trans i,
    k.mono_left (P.sub_active 0), k.mono_left (P.sub_active 1),
    (P.sub_disjoint (by decide)).mono (P.sub 1).active_subset_supp
      (P.sub 0).active_subset_supp,H,b⟩⟩

namespace Canopy

variable {g} (c : Canopy g J) {u v : Seat}

include c in
lemma there (hu : u.face ⊆ J) : ↑u.face ⊆ A :=
  (Finset.coe_subset.mpr hu).trans c.within

lemma aloft (hu : u.face ⊆ J) : D.Aloft c.P u :=
  ⟨g.here (c.there hu), c.room.mono_right (D.foot_mono hu)⟩

lemma podium (hu : u.face ⊆ J) : D.podium c.P u ⊆ g.S :=
  Set.union_subset (g.halo (c.there hu)) c.inclP


/-- Give different axes their own subpools for undoing.
No need to exploit the additional disjointness for the homotopy. -/
def reserve (i : ℝ) : Pool C :=
  c.Q.sub (J.toList.idxOf i)

lemma reserve_sub (i : ℝ) : (c.reserve i).active ⊆ c.Q.active :=
  c.Q.sub_active _

lemma span (hu : u.face ⊆ J) {I : Slab} (hI : I.Ample) (i) :
    D.Span c.P (c.reserve i) i (D.slab i I) u := by
  refine ⟨c.aloft hu, c.apart.mono_left (c.reserve_sub i),
    c.spare.mono (c.reserve_sub i) (D.foot_mono hu), g.std.width_pos i, ?_⟩
  rw [g.std i,Lens.hi_slab,Lens.lo_slab,Lens.exp_cut,Lens.exp_cut,← mul_sub]
  exact mul_lt_mul_of_pos_left hI (D.pos i)

structure Chair where
  pos : Seat
  ok : pos.face ⊆ J
  obj : cat
  tag : Tag g.F obj (D.seat Y c.H pos)

@[instance_reducible]
def place (u : Seat) (hu : u.face ⊆ J) : c.Chair where
  pos := u
  ok := hu
  obj := _
  tag := Tag.taut g.F (Backdrop.larger_obj (C.inBlockQ_mono (c.podium hu))
    (c.awn.seat_over (c.aloft hu)))


namespace Chair
variable {c} (L M N : c.Chair)

lemma over (e : L.pos ≤ M.pos) :
    (c.awn.up e).over (C.inBlockQ g.S) :=
  Backdrop.larger_hom (C.inBlockQ_mono (c.podium M.ok)) (c.awn.up_over e (c.aloft M.ok))

def up (e : L.pos ≤ M.pos) : L.obj ⟶ M.obj :=
  L.tag.run M.tag (over L M e)

lemma up_tr (e : L.pos ≤ M.pos) :
    L.tag.Travels M.tag (up L M e) (c.awn.up e) :=
  L.tag.runs M.tag (over L M e)

lemma id : up L L le_rfl = 𝟙 _ :=
  (up_tr L L le_rfl).eq_id (c.awn.up_id _)

lemma comp (e : L.pos ≤ M.pos) (f : M.pos ≤ N.pos) :
    up L M e ≫ up M N f = up L N (e.trans f) :=
  ((up_tr L M e).comp (up_tr M N f)).eq (up_tr L N _) (c.awn.up_up e f (c.aloft N.ok))

def iso (eq : L.pos = M.pos) : L.obj ≅ M.obj :=
  ⟨up L M eq.le, up M L eq.ge, (comp ..).trans L.id, (comp ..).trans M.id⟩

variable {i : ℝ} {I : Slab} (h : I.Ample) (d : Drop i (D.slab i I) L.pos M.pos)
include h d

lemma undoOver :
    (c.awn.undo (c.reserve i) i (D.slab i I) L.pos M.pos).over (C.inBlockQ g.S) :=
  Backdrop.larger_hom (C.inBlockQ_mono (Set.union_subset (c.podium M.ok) ((c.reserve_sub i).trans c.inclQ)))
    (c.awn.undo_over d (c.span M.ok h i))

def undo : M.obj ⟶ L.obj := M.tag.run L.tag (undoOver L M h d)

lemma undo_tr : M.tag.Travels L.tag (undo L M h d)
    (c.awn.undo (c.reserve i) i (D.slab i I) L.pos M.pos) :=
  M.tag.runs L.tag (undoOver L M h d)

lemma retract : up L M d.le ≫ undo L M h d = 𝟙 _ :=
  ((up_tr L M _).comp (undo_tr L M h d)).eq_id (c.awn.up_undo d (c.span M.ok h i))

lemma natural (L' M' : c.Chair) (d' : Drop i (D.slab i I) L'.pos M'.pos)
    (a : L.pos ≤ L'.pos) (b : M.pos ≤ M'.pos) :
    undo L M h d ≫ up L L' a = up M M' b ≫ undo L' M' h d' :=
  ((undo_tr L M h d).comp (up_tr L L' a)).eq
    ((up_tr M M' b).comp (undo_tr L' M' h d'))
    (c.awn.undo_up d d' a b (c.span M'.ok h i))

end Chair

open Chair

@[instance_reducible]
def cell (B : Plate) (hb : B.face ⊆ J) : c.Chair where
  pos := .placed (D.plate B)
  ok := hb
  obj := X.sight.cell B
  tag := g.cell ((Finset.coe_subset.mpr hb).trans c.within)

lemma cell_le {B P : Plate} {hb hp} (h : B ≤ P) :
    (c.cell B hb).pos ≤ (c.cell P hp).pos :=
  placed_le.mpr (D.plate_le_plate.mpr h)

lemma act_up {B P : Plate} (hb hp) (h : B ≤ P) :
    X.sight.act h = up (c.cell B hb) (c.cell P hp) (c.cell_le h) :=
  (g.act h ((Finset.coe_subset.mpr hp).trans c.within)).eq
    (up_tr (c.cell B hb) (c.cell P hp) (c.cell_le h))
    (c.awn.placed_up (D.plate_le_plate.mpr h)).symm

abbrev front : c.Chair := c.place blank (Finset.empty_subset _)

variable (k : K ⊆ J) (I : Slabs)

abbrev row (s : Subsets K) : c.Chair :=
  c.place (lay s.val (fun i => D.slab i (I i))) (by rw [lay_face]; exact s.2.trans k)

lemma row_le {s t : Subsets K} (h : s ≤ t) :
    (c.row k I s).pos ≤ (c.row k I t).pos :=
  lay_le h (fun _ _ => le_rfl)

lemma drop {i} {s t : Subsets K} (h : AddsFr i s t) :
    Drop i (D.slab i (I i)) (c.row k I s).pos (c.row k I t).pos :=
  Drop.lay h.notMem h.insert_eq.symm le_rfl

@[instance_reducible]
def roomCube : Subsets K ⥤ cat where
  obj s := (c.row k I s).obj
  map e := up _ _ (c.row_le k I e.le)
  map_id _ := Chair.id _
  map_comp _ _ := (Chair.comp ..).symm

def rem (h : p.cfg.Broad I) : Removals (c.roomCube k I) where
  r e := undo _ _ (ample_of_long p (h _)) (c.drop k I e)
  retract _ := retract ..
  naturality e e' _ := (natural _ _ (ample_of_long p (h _)) (c.drop k I e) _ _ (c.drop k I e') _ _).symm

abbrev window (s : Faces K) : c.Chair :=
  c.cell (I.plate s.val s.2.2) (s.2.1.trans k)

lemma open_pos (s : Faces K) :
    (c.window k I s).pos = (c.row k I (rim K s)).pos :=
  (Seat.lay_pos s.2.2 _).symm

/-- The cube with its augmentation agrees with the pane away from the head. -/
def wall :
    g.sight.pane K I ≅ (rim K).pull (c.roomCube k I) :=
  NatIso.ofComponents (fun s => iso _ _ (c.open_pos k I s)) (by
    intro s t e
    have w : I.plate s.val s.2.2 ≤ I.plate t.val t.2.2 := ⟨e.le,fun _ _ => le_rfl⟩
    refine ((c.act_up (s.2.1.trans k) (t.2.1.trans k) w) =≫
      up (c.window k I t) _ (c.open_pos k I t).le).trans ?_
    exact (Chair.comp ..).trans (Chair.comp ..).symm)

def head :
    c.front.obj ≅ (c.roomCube k I).obj ⟨∅, Finset.empty_subset _⟩ :=
  iso c.front (c.row k I ⟨∅,Finset.empty_subset _⟩)
    (Seat.lay_empty (fun i => D.slab i (I i))).symm

def mast (h : p.cfg.Broad I) : Mast c.front.obj (g.sight.pane K I) where
  Y := c.roomCube k I
  head := c.head k I
  side := c.wall k I
  good := (c.rem k I h).exactAt

lemma ray (h : p.cfg.Broad I) (s : Faces K) :
    (c.mast k I h).ray s = up c.front (c.window k I s) (blank_le _) := by
  let L := c.row k I ⟨∅,Finset.empty_subset _⟩
  let M := c.row k I (rim K s)
  exact ((up c.front L (blank_le _)) ≫= Chair.comp L M (c.window k I s)
    (c.row_le k I (Finset.empty_subset _)) (c.open_pos k I s).ge).trans (Chair.comp ..)

lemma ray_nat {I Z : Slabs} (le : I ≤ Z) (hi : p.cfg.Broad I) (hz : p.cfg.Broad Z)
    (s : Faces K) :
    (c.mast le_rfl I hi).ray (simplexFaceMap k s) ≫ (g.sight.narrow K le).app s =
      (c.mast k Z hz).ray s := by
  rw [ray,ray]
  have h : I.plate s.val s.2.2 ≤ Z.plate s.val s.2.2 := ⟨le_rfl,fun i _ => le i⟩
  exact ((up c.front (c.window k I s) (blank_le _)) ≫=
    c.act_up (s.2.1.trans k) (s.2.1.trans k) h).trans (Chair.comp ..)

end Canopy

lemma pane_exact (h : ↑J ⊆ A) {I} (hi : p.cfg.Broad I) (n : ℤ)
    (hn : n ≠ 1) (lt : n < J.card) :
    ((simplex J).cochain (g.sight.pane J I)).ExactAt n := by
  obtain ⟨c⟩ := g.canopy h
  exact (c.mast le_rfl I hi).exactAt n hn lt

lemma pane_quasi (h : ↑J ⊆ A) (k : K ⊆ J) (many : 3 ≤ K.card)
    {I Z} (hi : p.cfg.Broad I) (hz : p.cfg.Broad Z) (le : I ≤ Z) :
    QuasiIsoAt (g.sight.paneRes k le) 1 := by
  obtain ⟨c⟩ := g.canopy h
  exact (c.mast le_rfl I hi).quasi (c.mast k Z hz) k (g.sight.narrow K le)
    (fun s _ => c.ray_nat k le hi hz s) (by omega)

end BSD.P4.Rect.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
