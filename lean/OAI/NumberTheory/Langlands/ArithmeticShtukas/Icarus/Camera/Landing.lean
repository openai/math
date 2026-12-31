module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Camera.Binder
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist.Permit

/-!
# Landing

To compute in a pose with inked lifts, we can do the calculation
on pocket wires (in the common wire language) and still produce
witnesses through the door (after identification with packet
ambient wires). We'll need such witnesses for the annual reading
requirement of the receipt.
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
variable (i : Image v a.ink c)
variable (p : Ticket x P) (q : Ticket x Q)


abbrev booth (v : x.View) (b : Pattern x.B.N) :=
  a.store.packet (x.eye v) b

abbrev club (b) :=
  i.film.v (a.booth v b).wire

abbrev lease {b b'} (f : Mat (x.gear r) x.B.A b b') (u : Mor (a.club i b) (a.club i b')) :=
  ∃ g, a.ink.ok g ∧ (a.booth v b).Fits (a.booth v b') g ((x.eye v).map f.eval) ∧
    i.film.sp g = u

abbrev fence (b) (t : Bool) : Sb (a.club i b) :=
  i.film.wash _ (hem (a.booth v b).q t)

open Classical in
def door (b) : Mor (c.see (pocket E T P)) (a.club i b) :=
  if h : b = p.pkt then h.symm ▸ (a.aisle p i).hom else 0

theorem door_eq :
    a.door i p p.pkt = (a.aisle p i).hom := by
  unfold door
  rw [dite_eq_left rfl]

theorem door_iso {b} (e : b = p.pkt) : (a.door i p b).IsIso := by
  subst b
  rw [door_eq]
  exact (a.aisle p i).hom_isIso

theorem door_fence {b} (e : b = p.pkt) {u} (h : a.Tint i u) (t) :
    (a.door i p b).push (u.cut P t) = a.fence i b t := by
  subst b
  rw [door_eq]
  exact (h.cut p t).symm

theorem approach {f : p.line q r} {m}
    (h : Masks a.jacket a.ink p q f m) :
    ∃ t, a.lease i f t ∧
      a.snap i p q m ≫ₐ a.door i q q.pkt = a.door i p p.pkt ≫ₐ t := by
  rw [door_eq, door_eq]
  obtain ⟨ok,fit⟩ := a.plank_fit v p q _ _ h
  exact ⟨_, ⟨_,ok,fit,rfl⟩, a.swing p q i ok⟩

theorem dock_static {f : p.line q r} {g : Engraving E T P Q}
    (h : Match a.jacket p q g f) :
    ∃ t, a.lease i f t ∧
      a.door i p p.pkt ≫ₐ t = c.see.map g.eval ≫ₐ a.door i q q.pkt := by
  obtain ⟨t,h₁,h₂⟩ := a.approach i p q (h.masks a.still)
  rw [← a.navigate i p q _ _ h]
  exact ⟨t,h₁,h₂.symm⟩

theorem dock_pair {f : p.line p r} {g : p.line q r} {m n y}
    (h : Masks a.jacket a.ink p p f m) (h' : Masks a.jacket a.ink p q g n)
    (knot : icon c (a.snap i p p m) (a.snap i p q n) = y) :
    Mist.Passage (a.door i p p.pkt) (a.door i q q.pkt)
      (a.lease i f) (a.lease i g) y := by
  obtain ⟨_,h₁,h₂⟩ := a.approach i _ _ h
  obtain ⟨_,s₁,s₂⟩ := a.approach i _ _ h'
  exact ⟨_,_,_,_,h₁,s₁,h₂,s₂,knot⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Camera
