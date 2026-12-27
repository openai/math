module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Lyrics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Hall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Faces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleStep

/-!
# Orchestra pit

The coefficient rooms and pairings at a Theme. Each duet
determines a split via `crop` on its axes; the joint block has
coherence trail cropped to the three-way split. In particular the
trail pull is rigid simultaneously on each of the three lists.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section
namespace BSD.P4.Dawn

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake BSD.P4.Maneuver
open scoped Cut

universe u v k l r s

def Fork (T : Theme) (p : Duet) : Forker Form where
  a := crop (p.left.axes T)
  b := crop (p.right.axes T)
  c := crop (p.left.axes T) + crop (p.right.axes T)

/-- Twist supported on these axes. -/
def Here (s : Finset ℝ) (x : Form) : Prop := crop s x = x

namespace Here

variable {s t : Finset ℝ} {x y : Form}

lemma zero : Here s 0 := map_zero _

lemma add (hx : Here s x) (hy : Here s y) : Here s (x+y) :=
  (map_add ..).trans (congrArg₂ _ hx hy)

lemma crop' (s x) : Here s (crop s x) :=
  crop_sub _ (Finset.Subset.refl _)

lemma mono (hx : Here s x) (u : s ⊆ t) : Here t x :=
  hx ▸ crop_super x u

lemma other (hx : Here s x) (d : Disjoint s t) : crop t x = 0 :=
  hx ▸ crop_disjoint x d.symm

lemma cut (T : Theme) {a b} (ha : a ∈ s) (hb : b ∈ s) :
    Here s (T.scene.cut (a,b)) := crop_cut T ha hb

lemma sum_pin {α} {k : Finset α} {f : α → Cut Form}
    (h : ∀ i ∈ k, Here s (f i)) : Here s ((∑ i ∈ k, f i : Cut Form) : Form) :=
  Finset.sum_induction _ (fun x : Cut Form => Here s x)
    (fun _ _ => add) zero h

lemma div (T : Theme) (u : t ⊆ s) {a} (ha : a ∈ s) :
    Here s (T.scene.div t a) := by
  unfold Scene.div
  refine List.sum_induction (fun x : Cut Form => Here s x)
    (fun _ _ => add) zero ?_
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact cut T (u (mem_arms.mp he).1) (by rw [(mem_arms.mp he).2]; exact ha)

end Here

namespace Fork

variable (T : Theme) (p : Duet) {t u x y z : Form}

lemma spot (a : crop (p.left.axes T) t = x)
    (b : crop (p.right.axes T) t = y) (c : x+y=z) :
    (Fork T p).Spot t x y z :=
  ⟨a,b,(congrArg₂ _ a b).trans c⟩

lemma mix (hx : Here (p.left.axes T) x) (hy : Here (p.right.axes T) y) :
    (Fork T p).Spot (x+y) x y (x+y) :=
  spot _ _ (by rw [map_add, hy.other (p.disjoint T).symm, add_zero]; exact hx)
    (by rw [map_add, hx.other (p.disjoint T), zero_add]; exact hy) rfl

lemma left (hx : Here (p.left.axes T) x) : (Fork T p).Spot x x 0 x :=
  spot _ _ hx (hx.other (p.disjoint T)) (add_zero x)

lemma right (hy : Here (p.right.axes T) y) : (Fork T p).Spot y 0 y y :=
  spot _ _ (hy.other (p.disjoint T).symm) hy (zero_add y)

lemma active : (Fork T p).ActiveOn T.scene (p.left.axes T) :=
  fun _ _ ha hb _ => left T p (.cut T ha hb)

lemma active' : (Fork T p).flip.ActiveOn T.scene (p.right.axes T) :=
  fun _ _ ha hb _ => (right T p (.cut T ha hb)).flip

lemma slot {e} (h : Live (p.left.axes T) e) : (Fork T p).ActiveSlot T.scene [e] :=
  (active T p).slot h.tail h.head h.lt

lemma slot' {e} (h : Live (p.right.axes T) e) : (Fork T p).flip.ActiveSlot T.scene [e] :=
  (active' T p).slot h.tail h.head h.lt

end Fork

/-- Pairing part of a merge. -/
structure Chord (A B D : Room.{u,v,k,l,r,s}) where
  μ : BiAdd A.P B.P D.P
  F : BiAdd A.H B.H D.H
  exactLeft {x} : A.soft x → IsExactFunctor (F.left x)
  exactRight {y} : B.soft y → IsExactFunctor (F.right y)
  cmp : μ.Compare F A.rep B.rep D.rep

structure Pit where
  room : Voice → Room.{u,v,k,l,r,s}
  pair (p : Duet) : Chord (room p.left) (room p.right) (room p.out)
  σ : BiAdd.Assoc (pair .ba).μ (pair .al).μ (pair .bal).μ (pair .bal').μ
  rot : BiAdd.Assoc (pair .ba).F (pair .al).F (pair .bal).F (pair .bal').F
  coh : (pair .ba).cmp.Coherent (pair .al).cmp (pair .bal).cmp (pair .bal').cmp σ rot

namespace Pit
variable (o : Pit) (T : Theme)

abbrev key : Tonality where
  P v := (o.room v).P
  μ p := (o.pair p).μ
  σ := o.σ

abbrev merge (p : Duet) : Merge Form (o.room p.left) (o.room p.right) (o.room p.out) :=
  { o.pair p with toForker := Fork T p }

abbrev hall : Hall Form where
  B := o.room .b
  A := o.room .a
  C := o.room .l
  D := o.room .ba
  E := o.room .al
  J := o.room .joint
  ba := o.merge T .ba
  ac := o.merge T .al
  up := o.merge T .bal
  dn := o.merge T .bal'
  σ := o.σ
  rot := o.rot
  coh := o.coh

def cropAll := crop T.B + crop T.A + crop T.L

def trail : (o.hall T).Trail where
  j := cropAll T
  across _ := rfl
  up x := Fork.mix T .bal
    (Here.add ((Here.crop' T.B x).mono T.B_BA) ((Here.crop' T.A x).mono T.A_BA))
    (Here.crop' T.L x)
  dn x := by
    rw [cropAll, OrderAddMonoidHom.add_apply, OrderAddMonoidHom.add_apply, add_assoc]
    exact Fork.mix T .bal' (Here.crop' T.B x)
      (Here.add ((Here.crop' T.A x).mono T.A_AL) ((Here.crop' T.L x).mono T.L_AL))

lemma fixed {p : Cut Form} (h : Here T.B p ∨ Here T.A p ∨ Here T.L p) :
    (o.trail T).Q.Fixes p := by
  apply Pull.const_fixes
  change crop T.B p + crop T.A p + crop T.L p = (p : Form)
  rcases h with h|h|h
  · rw [h.other T.trio.ab.disjoint.symm, h.other T.trio.lb.disjoint.symm, add_zero, add_zero]
    exact h
  · rw [h.other T.trio.ab.disjoint, h.other T.trio.la.disjoint.symm, zero_add, add_zero]
    exact h
  · rw [h.other T.trio.lb.disjoint, h.other T.trio.la.disjoint, zero_add, zero_add]
    exact h

lemma rigid_b : (o.trail T).Q.Rigid T.scene T.B :=
  fun _ _ ha hb _ => o.fixed T (.inl (.cut T ha hb))

lemma rigid_a : (o.trail T).Q.Rigid T.scene T.A :=
  fun _ _ ha hb _ => o.fixed T (.inr (.inl (.cut T ha hb)))

lemma rigid_l : (o.trail T).Q.Rigid T.scene T.L :=
  fun _ _ ha hb _ => o.fixed T (.inr (.inr (.cut T ha hb)))

end Pit

namespace Here

variable {T : Theme} {t : Form}

lemma ba (h : Here T.A t) : (Fork T .ba).Spot t 0 t t := Fork.right T .ba h

lemma al (h : Here T.A t) : (Fork T .al).flip.Spot t 0 t t := (Fork.left T .al h).flip

lemma l (h : Here T.A t) : (Fork T .bal).flip.Spot t 0 t t :=
  (Fork.left T .bal (h.mono T.A_BA)).flip

lemma b (h : Here T.A t) : (Fork T .bal').Spot t 0 t t :=
  Fork.right T .bal' (h.mono T.A_AL)

end Here
end BSD.P4.Dawn
end
end

/-!
# Exposure on decks

A deck for each voice (`Show`). Exterior identification on primitive
cells (`Show.Exposure`); should be compatible with played wires and the
associator (`Clear`).

The slot instances of exposure on faces are the ones used for
calibration (identification with the client-provided coefficient
objects).
-/

@[expose] public section
noncomputable section

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake BSD.P4.Maneuver
open scoped Cut

namespace BSD.P4.Maneuver.Room

variable {ι T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {S : Scene ι T} (A : Room) (X : Bundle S A.Ch)

/-- Underlying complex at a formal twist. -/
abbrev view (t : T) : A.View := A.see.obj (X.obj.obj t)

/-- Slot complex. -/
abbrev slot (R : List (Edge ι)) (t : T) : A.View := A.see.obj ((X.slot R).obj t)

lemma slot_calm (hx : A.temp.Calm X.obj) {R} (h : Forest R) :
    A.temp.Calm (X.slot R) := by
  induction R with
  | nil => exact hx
  | cons e R ih =>
    have hr : QSlot.Reg (X.slot R) (S.cut e) :=
      X.regular h _ (S.cuts R) (List.Subperm.refl _)
    specialize ih (List.nodup_cons.mp h).2
    intro t
    exact A.mild_right ((hr.ses_app t).map A.see) (ih _) (ih _)


abbrev readout (t : T) : (T ⥤ A.Ch) ⥤ A.View :=
  (evaluation _ _).obj t ⋙ A.see

variable [LinearOrder ι] {I : Finset ι} (Y : PosSys S A.Ch I)

abbrev picture (t : T) := Y.faces ⋙ A.readout t

lemma picture_mild (h : ∀ ⦃i⦄ (hi : i ∈ I), A.temp.Calm (Y.v hi).obj) (t) (s) :
    A.Mild ((A.picture Y t).obj s) :=
  A.slot_calm _ (h (apex_in s)) (forest_rays s) t

end BSD.P4.Maneuver.Room

namespace BSD.P4.Dawn

variable {T : Theme} {o : Pit}

variable (T o) in
/-- Decks, one per voice. -/
structure Show where
  deck (v : Voice) : Deck T (v.axes T) (o.room v).Ch

namespace Show

variable (D : Show T o)

abbrev L := (D.deck .l).l
abbrev A := (D.deck .a).a
abbrev B := (D.deck .b).b

abbrev BA := (D.deck .ba).ba
abbrev AL := (D.deck .al).al
abbrev co := (D.deck .ba).coeval
abbrev ev := (D.deck .al).eval
abbrev u := (D.deck .ba).vac
abbrev w := (D.deck .al).vac

abbrev triple := (D.deck .joint).triple
abbrev Y := D.triple.joint

abbrev Lpix := (o.room .l).picture D.L 0
abbrev Bpix := (o.room .b).picture D.B 0
abbrev Ypix (t) := (o.room .joint).picture D.Y t

abbrev Apix {a} (ha : a ∈ T.A) (t) := (o.room .a).view (D.A.v ha) t
abbrev upix (t) := (o.room .ba).view D.u t
abbrev wpix (t) := (o.room .al).view D.w t

abbrev BApix {a} (ha : a ∈ T.A) (t) :=
  (o.room .ba).picture (D.BA.swap.row ha) t

abbrev ALpix {a} (ha : a ∈ T.A) (t) :=
  (o.room .al).picture (D.AL.row ha) t

structure Exposure where
  calm (v : Voice) (i) : (o.room v).temp.Calm ((D.deck v).v i).obj
  film {p : Duet} {i j k} (z : p.Join i j k) :
    (o.merge T p).split.Exb ((D.deck p.left).v i)
      ((D.deck p.right).v j) ((D.deck p.out).v k)

namespace Exposure
variable {D} (e : D.Exposure)

include e

lemma left_mild (s) : (o.room .l).Mild (D.Lpix.obj s) :=
  (o.room .l).picture_mild D.L (fun _ _ => e.calm .l _) 0 s

lemma right_mild (s) : (o.room .b).Mild (D.Bpix.obj s) :=
  (o.room .b).picture_mild D.B (fun _ _ => e.calm .b _) 0 s

lemma neg_mild {a} (ha : a ∈ T.A) (t) : (o.room .a).Mild (D.Apix ha t) :=
  e.calm .a (.a ha) t

lemma u_mild (t) : (o.room .ba).Mild (D.upix t) := e.calm .ba .vac t

lemma w_mild (t) : (o.room .al).Mild (D.wpix t) := e.calm .al .vac t

abbrev piece {i a x} (hi : i ∈ T.B) (ha : a ∈ T.A) (hx : x ∈ T.L) :
    (o.hall T).Piece where
  B := (D.B.v hi).obj
  A := (D.A.v ha).obj
  C := (D.L.v hx).obj
  D := ((D.deck .ba).v (.ba' hi ha)).obj
  E := ((D.deck .al).v (.al' ha hx)).obj
  J := ((D.deck .joint).v (.tri' hi ha hx)).obj
  ba := e.film (.ba hi ha)
  ac := e.film (.al ha hx)
  up := e.film (.bal hi ha hx)
  dn := e.film (.bal' hi ha hx)
  lb := e.calm .b _
  la := e.calm .a _
  lc := e.calm .l _

/-- Wire and triple knot compatibility, on primitive cells only. -/
structure Clear : Prop where
  wire {p : Duet} {i j k i' k' f}
    (z : p.Join i j k) (z' : p.Join i' j k')
    (r : Run f i i') (u : Run f k k') :
    (e.film z).Keeps (e.film z') ((D.deck _).play r) ((D.deck _).play u)
  wire' {p : Duet} {i j k j' k' f}
    (z : p.Join i j k) (z' : p.Join i j' k')
    (r : Run f j j') (u : Run f k k') :
    (e.film z).flip.Keeps (e.film z').flip ((D.deck _).play r) ((D.deck _).play u)
  knot {i a x} (hi : i ∈ T.B) (ha : a ∈ T.A) (hx : x ∈ T.L) (t) :
    ((e.piece hi ha hx).patch ((o.trail T).meet t)).Coherent

end Exposure
end Show
end BSD.P4.Dawn

namespace BSD.P4.Maneuver.Forker

variable {ι T : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {S : Scene ι T} {I : Finset ι} {f : Forker T}

lemma ActiveOn.rays (h : f.ActiveOn S I) (s : Faces I) : f.ActiveSlot S (rays s) := by
  rintro ⟨i,j⟩ p
  obtain ⟨q, e : j = _⟩ := mem_rays.mp p
  subst j
  exact h (fringe_in s q) (apex_in s) (mem_fringe.mp q).2

end BSD.P4.Maneuver.Forker

namespace BSD.P4.Dawn

lemma Here.prev {T : Theme} {a} (ha : a ∈ T.A) :
    Here T.A (T.scene.prev T.A a) := by
  unfold Scene.prev
  exact Here.div T (Finset.filter_subset _ _) ha

namespace Show.Exposure
variable {T : Theme} {o : Pit} {D : Show T o} (e : D.Exposure)

abbrev slot {p : Duet} {i j k} (z : p.Join i j k) {R}
    (h : (Fork T p).ActiveSlot T.scene R) :=
  (e.film z).slot (e.calm _ _) h

abbrev slot' {p : Duet} {i j k} (z : p.Join i j k) {R}
    (h : (Fork T p).flip.ActiveSlot T.scene R) :=
  (e.film z).flip.slot (e.calm _ _) h

abbrev lSlot (s : Faces T.L) :=
  e.slot' (.l (apex_in s)) ((Fork.active' T .bal).rays s)

abbrev bSlot (s : Faces T.B) :=
  e.slot (.b (apex_in s)) ((Fork.active T .bal').rays s)

abbrev baSlot {a} (ha : a ∈ T.A) (s : Faces T.B) :=
  e.slot (.ba (apex_in s) ha) ((Fork.active T .ba).rays s)

abbrev alSlot {a} (ha : a ∈ T.A) (s : Faces T.L) :=
  e.slot' (.al ha (apex_in s)) ((Fork.active' T .al).rays s)

variable {t : Form}

abbrev left (h : Here T.A t) (s : Faces T.L) :
    (o.merge T .bal).rev.outer.obj (D.Lpix.obj s) (D.upix t) ≅
      (D.Ypix t).obj (subfan T.L_pos s) :=
  (o.merge T .bal).rev.raw (e.lSlot s) h.l

abbrev right (h : Here T.A t) (s : Faces T.B) :
    (o.merge T .bal').forward.outer.obj (D.Bpix.obj s) (D.wpix t) ≅
      (D.Ypix t).obj (subfan T.B_pos s) :=
  (o.merge T .bal').forward.raw (e.bSlot s) h.b

abbrev ba {a} (ha : a ∈ T.A) (h : Here T.A t) (s : Faces T.B) :
    (o.merge T .ba).forward.outer.obj (D.Bpix.obj s) (D.Apix ha t) ≅
      (D.BApix ha t).obj s :=
  (o.merge T .ba).forward.raw (e.baSlot ha s) h.ba

abbrev al {a} (ha : a ∈ T.A) (h : Here T.A t) (s : Faces T.L) :
    (o.merge T .al).rev.outer.obj (D.Lpix.obj s) (D.Apix ha t) ≅
      (D.ALpix ha t).obj s :=
  (o.merge T .al).rev.raw (e.alSlot ha s) h.al

end Show.Exposure
end BSD.P4.Dawn

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
