module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Pigment

/-!
# Aisle and binder

`binder` is a subquotient presentation: it presents
a packet on a pocket wire, i.e., in the common wire
language, via a ticket. For the packet just given by
the ticket, see `Icarus.Camera.page` in `Stripe`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Camera
open scoped Ac
open LatticeModifications Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {v : x.View} {r : S.Record} {T : Tray}
variable {P Q : Pattern K} {c : Canvas K}
variable (a : Camera x r T)
variable (p : Ticket x P) (q : Ticket x Q)

/-- How to read a lifted action: with or without identification with the pocket wire. -/
theorem swing (i : Image v a.ink c) {m : p.belt q T}
    (h : a.ink.ok (a.plank p q m)) :
    a.snap i p q m ≫ₐ (a.aisle q i).hom =
      (a.aisle p i).hom ≫ₐ i.film.sp (a.plank p q m) := by
  unfold snap
  rw [← a.aisle_plank p q i _ h]
  have cancel {C : Ac.{0}} {A A' B B' : C} (e : IsoA A A') (d : IsoA B B') (f : Mor A' B') :
      (e.hom ≫ₐ f ≫ₐ d.inv) ≫ₐ d.hom = e.hom ≫ₐ f := by simp
  exact (cancel (a.aisle p i) (a.aisle q i) (i.film.sp (a.plank p q m)) :)

abbrev seatRoom (x : Costume E S) (r : S.Record) (v : x.View) (b : Pattern x.B.N) :=
  (x.eye v).eval (b.val (x.gear r))

abbrev observation (v : x.View) := mirror x v a.ink

variable (v) {b b' : Pattern x.B.N}

def binder (e : b = p.pkt) :
    Sq ((live x v).see (pocket E T P)) (seatRoom x r v b) := by
  subst b
  exact (head (a.aisle p (a.observation v)) (a.packet p v).q :)

theorem binder_hem (e : b = p.pkt) {u} (h : a.Tint (a.observation v) u) (t) :
    hem (a.binder v p e) t = u.cut P t := by
  subst b
  apply (a.aisle p (a.observation v)).hom_monic.push_injective
  exact ((head_hem (a.aisle p (a.observation v)) (a.packet p v).q t).trans (h.cut p t) :)

theorem binder_snap {f : p.line q r} {m : p.belt q T}
    (h : Masks a.jacket a.ink p q f m) :
    (a.binder v p rfl).Square (a.binder v q rfl)
      (a.snap (a.observation v) p q m) ((x.eye v).map f.eval) := by
  obtain ⟨ok,fit⟩ := a.plank_fit v p q _ _ h
  exact (head_square _ _ (a.swing p q (a.observation v) ok) fit :)


theorem binder_match {f : p.line q r} {g : Engraving E T P Q}
    (h : Match a.jacket p q g f) :
    (a.binder v p rfl).Square (a.binder v q rfl)
      ((live x v).see.map g.eval) ((x.eye v).map f.eval) := by
  erw [← a.navigate (a.observation v) p q _ _ h]
  exact a.binder_snap v p q (h.masks a.still)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Camera
