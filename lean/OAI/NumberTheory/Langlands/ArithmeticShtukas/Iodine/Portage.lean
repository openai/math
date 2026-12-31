module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine.Negative

/-!
# Portage on a depot pass

Here we get the ambient operators and ratio equation for
the receipt (see `pegged`): a common operator lifts
the transferred old action and also works for any
peg-and-numerator pair meeting the requirements given here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
open scoped Ac
open Filter LatticeModifications Icarus Atlas Depot Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet}
variable {T : I → Tray}
variable {P Q : I → Pattern B.N.op} {u t : I → Bead B.N.op}

open Negative Display
variable {e : Bool} {c : Cabin} {w : Pass x e c}
variable (o : Ground x) (z : Depot k n T) (s : Sight w)

abbrev Sky :=
  Coat.Air V (fun j => (s.canvas j).H)

variable (d : Sky s)

abbrev sunset : Mist.Beacon B.N.op V :=
  ⟨s.canvas,d⟩

abbrev channel : Mist.Dispatch (sunrise o) (sunset s d) x.b :=
  ⟨z.fork s⟩

abbrev Passageway :=
  Mist.Link (channel o z s d)

structure Pad (s : Sight w) (T : I → Tray) (P : I → Pattern B.N.op) where
  old : Negative x P
  room (j : J) : (s.canvas j).H.C
  door (j : J) : Mor ((s.canvas j).see (rolls x T P (x.b.base j))) (room j)
  ae : ∀ᶠ j in V.f, (door j).IsIso


abbrev Pad.club {s : Sight w} (d : Sky s) (p : Pad s T P) : (sunset s d).world :=
  Bulk.obj d p.room

abbrev foil (p : Pad s T P) :
    Mist.Foil (channel o z s d) (rolls x T P) (p.old.payloadEra o) (p.club d) :=
  ⟨p.old.expose o z,p.door,p.ae⟩

namespace Passageway
variable {o z s d} (l : Passageway o z s d)
variable (p : Pad s T P) (q : Pad s T Q)

abbrev page :=
  Mist.Link.sheet l (foil o z s d p)

theorem rim (b) (r : ∀ j, Sb (p.room j))
    (eq : ∀ᶠ j in V.f, (p.door j).push ((z.paintsD s j).cut (P _) b) = r j) :
    hem (l.page p) b = (sunset s d).plan.sub (p.club d) r :=
  Mist.Link.rim l (foil o z s d p) _ _ (Mist.track (channel o z s d) (z.colors s b P))
    b r (p.old.exposed_rim o z b) eq

abbrev arrow (a : Job p.old q.old) :=
  l.α.map (wage o _ _ a)

abbrev take (g : Spool x T P Q) :=
  l.walk (foil o z s d p) (foil o z s d q) (Mist.event (sunrise o) g)

theorem square (a : Job p.old q.old) (g : Spool x T P Q)
    (h : ∀ᶠ i in U.f, Accepts z p.old q.old i (a i) (g i)) :
    (l.page p).Square (l.page q) (l.take p q g) (l.arrow p q a) :=
  Mist.Link.square l _ _ _ _ (p.old.square o z q.old g a h)

theorem static
    (g : ∀ i, Mor (rolls x T P i) (rolls x T Q i))
    (a : Job p.old q.old)
    (r : Mist.Tide (p.club d) (q.club d))
    (old : ∀ᶠ i in U.f, Accepts z p.old q.old i (a i) ((x.source i).see.map (g i)))
    (dst : ∀ᶠ j in V.f, ∃ h, r j h ∧ p.door j ≫ₐ h =
      (s.canvas j).see.map (g (x.b.base j)) ≫ₐ q.door j) :
    ∃ h, (l.page p).Square (l.page q) h (l.arrow p q a) ∧ Mist.Permit r h :=
  ⟨_, l.square p q a (fun i => (x.source i).see.map (g i)) old,
    (Mist.Link.static_permit l (foil _ _ _ _ p) (foil _ _ _ _ q) ⟨g⟩ r dst :)⟩

section

variable (f : Sale x u t) (lps : I → Lapel B.N.op)
variable (p : Pad s T (fun i => (lps i).pkt (u i))) (q : Pad s T (fun i => (lps i).pkt (t i)))

/-- The same arrow will work for all postings of this sale
against this lapel. -/
abbrev Handles (h : Mor (p.club d) (q.club d)) :=
  ∀ (m : Targets (T := T) (u := u) (t := t) s), z.Posts s f m →
  ∀ (r : Mist.Tide (p.club d) (p.club d)) (n : Mist.Tide (p.club d) (q.club d)),
    (∀ᶠ j in V.f,
      Mist.Passage (c := s.canvas j) (p.door j) (q.door j) (r j) (n j)
        ((m j).knot (lps (x.b.base j)))) →
    Mist.Cascade r n h

theorem pegged
    (a : Job p.old q.old)
    (old : ∀ᶠ i in U.f, ∃ g,
      Accepts z p.old q.old i (a i) g ∧
      (x.source i).see.graphSb g = (z.crest f i).knot (lps i)) :
    ∃ h, (l.page p).Square (l.page q) h (l.arrow p q a) ∧ Handles (z := z) f lps p q h := by
  obtain ⟨g,hg⟩ := Mist.seek old
  refine ⟨_, l.square p q a g (hg.mono fun _ h => h.1), ?_⟩
  intro m hm r n dst
  exact Mist.Link.ticket_permit l (foil o z s d p) (foil o z s d q) g r n
    (Mist.track (channel o z s d) (Posts.lifts z s f hm lps))
    (hg.mono fun _ h => h.2) dst

end
end Passageway

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
