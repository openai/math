module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Hang
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Ticket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Spin

/-!
# Through both contexts

Update formulas on the final evaluated matrices on each pair of corresponding
atoms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}
variable {X Y Z : K} {g h k : Grade}

variable {c : Canvas K} {v : x.View} {d : ink x}
variable {P Q : Pattern K}

abbrev load (E : Costumer K) (T : Tray) (u t : Bead K) := waste E T (gain u t) u.aux t.aux

abbrev face (E : Costumer K) (T : Tray) (u : Bead K) := u.val (sky E T)

namespace Ticket
variable (p : Ticket x P) (q : Ticket x Q)

abbrev tile (T : Tray) (y) : Tab x (face E T (P.term y)) :=
  (p.tab y).bed T _

/-- Entry of a matrix in K coordinates after exposure. -/
abbrev showAt (i : Image v d c) (a : p.belt q T) (y z) :=
  gloss i (p.tile T y) (q.tile T z) (Ent.eval (a.at y z))

lemma show_stamp (i : Image v d c) (f : Engraving E T P Q) (y z) :
    p.showAt q i (p.stamp q f) y z = c.see.map (Ent.eval (f.at y z)) := by
  change gloss i (p.tile T y) (q.tile T z)
    (((p.tab y).stamp (q.tab z) (f.at y z)).act (add_sub_cancel ..)) = _
  rw [Tab.act]
  exact ((p.tile T y).traced (q.tile T z) _).gloss_eq i

end Ticket

lemma gloss_zero (i : Image v d c) (a : Tab x X) (b : Tab x Y) :
    gloss i a b 0 = 0 := by
  have z : a.Pull b 0 0 := a.frame.lifts_zero b.frame
  have h := z.gloss_eq i
  rwa [x.B.F.map_zero, c.see.map_zero] at h

namespace Lapel

abbrev row (l : Lapel K) (E : Costumer K) (T : Tray) (u t : Bead K) (y : l.ids) :=
  bip (face E T ((l.pkt u).term y)) (face E T ((l.pkt t).term y))

abbrev left (l : Lapel K) (y : l.ids) := l.L.term y.1.1
abbrev right (l : Lapel K) (y : l.ids) := l.R.term y.2

abbrev foldL (E : Costumer K) (T : Tray) (u t s : Bead K) :
    Zoom (load E T u t) (load E T (s.mul u) (s.mul t)) :=
  (Zoom.spinL ..).thru (.yard _ _ _ _ _
    (add_sub_add_left_eq_sub _ _ _).symm)

abbrev foldR (E : Costumer K) (T : Tray) (u t s : Bead K) :
    Zoom (load E T u t) (load E T (u.mul s) (t.mul s)) :=
  (Zoom.spinR ..).thru (.yard _ _ _ _ _
    (add_sub_add_right_eq_sub _ _ _).symm)

abbrev zoom (l : Lapel K) (E : Costumer K) (T : Tray) (u t : Bead K) (y : l.ids) :
    Zoom (load E T u t) (l.row E T u t y) :=
  ((foldL E T u t (l.left y)).thru (foldR _ _ _ _ (l.right y))).thru
    (.spend _ _ _ _ _ (add_sub_cancel ..))

variable {l : Lapel K} {u t : Bead K}

namespace Wear
variable (w : l.Wear x)

abbrev light (i : Image v d c) (a : (w.onBead u).belt (w.onBead t) T) (y z : l.ids) :=
  (w.onBead u).showAt (w.onBead t) i a y z

/-- End-to-end zoom image in K coordinates entry by entry. -/
structure Lit (i : Image v d c) (p : (w.onBead u).belt (w.onBead u) T)
    (a : (w.onBead u).belt (w.onBead t) T) (b : c.sys.pred (load E T u t)) : Prop where
  off {y z : l.ids} : y ≠ z → w.light i p y z = 0 ∧ w.light i a y z = 0
  diag (y) :
    icon c (w.light i p y y) (w.light i a y y) =
      (l.zoom E T u t y).eval c.sys b

abbrev Parcel (x : Costume E S) (T : Tray) (u t : Bead K) :=
  Ent (x.backdrop T) x.B.A (x.atom u) (x.atom t)

lemma dark (i : Image v d c) (f : Parcel x T u t) {y z : l.ids} (h : y ≠ z) :
    w.light i (w.wrap f) y z = 0 := by
  rw [light, Ticket.showAt, w.off _ h, Ent.eval_zero]
  exact gloss_zero ..

abbrev knot (u : Bead K) (p : x.Msg u.aux u.aux) : Parcel x T u u :=
  Ent.ofEq _ _ rfl p

theorem lit (s : Still x d) (i : Image v d c)
    (p : x.Msg u.aux u.aux) (f : Parcel x T u t) (b : c.sys.pred (load E T u t))
    (h : Seen i (Tab.pure x _) (Tab.pure x _) p f b) :
    w.Lit i (w.wrap (knot u p)) (w.wrap f) b := by
  constructor
  · exact fun ne => ⟨w.dark i _ ne, w.dark i _ ne⟩
  intro y
  rw [zoom, Zoom.chain, Zoom.chain, foldL, foldR, Zoom.chain, Zoom.chain]
  rw [light, light, Ticket.showAt, Ticket.showAt, w.diag, w.diag, knot, Ent.wl_ofEq,
    Ent.wr_ofEq, Ent.eval, Ent.ofEq, Car.act_regrade, Car.act_pure]
  exact Seen.act s
    ((((h.left s (w.lft.tab y.1.1)).regrade
      (add_sub_add_left_eq_sub _ _ _).symm).right s (w.rgt.tab y.2)).regrade
      (add_sub_add_right_eq_sub _ _ _).symm)
    (add_sub_cancel ..) |>.observed

end Wear
end Lapel

open Lapel.Wear

/-- Shipment through the focused year. -/
structure ParcelNote (x : Costume E S) (r : S.Record) (T : Tray) (u t : Bead K) where
  peg : x.Msg u.aux u.aux
  num : x.entry r u t
  bud : Msg x (sky E T).v u t

namespace ParcelNote
variable {l : Lapel K} {u t : Bead K} (n : ParcelNote x r T u t)

abbrev mail : x.Msg u.aux (load E T u t) := duo x n.peg n.bud

abbrev shadow (i : Image v d c) : c.sys.pred (load E T u t) :=
  (i.print n.mail).range

abbrev numLift : Parcel x T u t := boat x n.bud
abbrev pegLift : Parcel x T u u := knot u n.peg

abbrev pin : x.entry r u u := Ent.ofEq _ _ rfl n.peg

structure Sound (j : x.Jacket r T) (d : ink x) : Prop where
  peg : d.ok n.peg
  bud : d.ok n.bud
  hood : (hang j).Hood n.num n.bud

lemma move_car (j : x.Jacket r T) :
    (hang j).car n.bud = n.numLift := by
  change n.bud ≫ₐ x.B.F.map (_ ≫ₐ (_ ◁ₐ aid _)) = n.bud ≫ₐ _
  simp
  rfl

namespace Sound
variable {n} {j : x.Jacket r T}

lemma mail (h : n.Sound j d) (s : Still x d) : d.ok n.mail :=
  s.duo h.peg h.bud

lemma rep (h : n.Sound j d) : j.coat.Rep n.num n.numLift := by
  erw [← n.move_car j]
  exact (Carrier.hood_rep _).mp h.hood

lemma num_ok (h : n.Sound j d) (s : Still x d) : d.ok n.numLift.arr :=
  d.seq h.bud (s.join ..).2

lemma lit (h : n.Sound j d) (s : Still x d) (w : l.Wear x) (i : Image v d c) :
    w.Lit i (w.wrap n.pegLift) (w.wrap n.numLift) (n.shadow i) :=
  w.lit s i _ _ _ (sees_boat s i _ _ h.peg h.bud)

section
variable {D : j.coat.Ink x.B.A}

lemma peg_masks (h : n.Sound j D.toMedium) (w : l.Wear x) :
    Masks j D.toMedium (w.onBead u) (w.onBead u) (w.wrap n.pin) (w.wrap n.pegLift) :=
  w.masks j D ((j.coat.pure ..).regrade _) (ok_regrade _ (D.pure h.peg) _)

lemma num_masks (h : n.Sound j D.toMedium) (s : Still x D.toMedium) (w : l.Wear x) :
    Masks j D.toMedium (w.onBead u) (w.onBead t) (w.wrap n.num) (w.wrap n.numLift) :=
  w.masks j D h.rep (h.num_ok s)

end
end Sound

end ParcelNote
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
