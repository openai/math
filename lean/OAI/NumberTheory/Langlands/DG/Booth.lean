module

public import OAI.NumberTheory.Langlands.DG.Audible

/-!
# Performing through a display

Suppose actors act on a display-measured category and each actor
individually lifts. Under restriction to a graph being fully
faithful (for relevant functors upstairs, and also after applying
display), and faithfulness of display on the relevant edges, the
action lifts provided certain arrows at graph vertices lift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.DG
open _root_.CategoryTheory
open scoped Ac

variable {D E : DGCat.{0}} [Stable D] [Stable E] {Q : Graph}
  {i : AF D.triCat.ac E.triCat.ac} (I : OverAF i)

/-- Data and enhancement, without coherence. -/
structure Concert (D : DGCat.{0}) [Stable D] (A : Ac.{0}) [Tensor A] where
  data : Orch D.triCat.ac A
  perform : Perform data

def Concert.actor {A : Ac.{0}} [Tensor A] (t : Concert D A) (a) :=
  (t.perform.obj a).enh

def Performance.concert {A : Ac.{0}} [Tensor A] (s : Performance D A) : Concert D A :=
  ⟨s.data,s.perform⟩

structure Booth (X : Q.Rep D.Obj) (P : Enh D D → Prop) (R : Enh D E → Prop) : Prop where
  inner : Audible X P
  outer : Audible X R
  see {F} : P F → R (I.enh.comp F)
  id : P D.eta
  seq {F G} : P F → P G → P (G.comp F)
  iso {x y} (u : Mor x y) : (i.map u).IsIso → u.IsIso
  sharp {j k : Q.Obj} (h : j = k ∨ Nonempty (Q.edge j k)) {F G} :
    P F → P G → Function.Injective (@i.map (F.ob (X.obj j)) (G.ob (X.obj k)))

namespace Booth

variable {I} {X : Q.Rep D.Obj} {P : Enh D D → Prop} {R : Enh D E → Prop}
  (s : Booth I X P R)

section
variable {f g : AF D.triCat.ac D.triCat.ac} {F : OverAF f} {G : OverAF g}

include s

lemma seq' (hf : P F.enh) (hg : P G.enh) : P (F.seq G).enh := by
  rw [OverAF.seq_enh]
  exact s.seq hf hg

lemma see' (hf : P F.enh) : R (F.seq I).enh := by
  rw [OverAF.seq_enh]
  exact s.see hf

variable (hf : P F.enh) (hg : P G.enh)
include hf hg

lemma sharp' {j k} (h : j = k ∨ Nonempty (Q.edge j k)) :
    Function.Injective (@i.map (f (X.seat j)) (g (X.seat k))) :=
  s.sharp (F := F.enh) (G := G.enh) h hf hg

lemma raise (a : AT (f.seq i) (g.seq i)) (ha : (F.seq I).promoted (G.seq I) a)
    (lift : ∀ j, ∃ u, i.map u = a.app (X.seat j)) :
    ∃ b, F.promoted G b ∧ b.post i = a := by
  choose u e using lift
  have n {j k} (w : Q.edge j k) :
      f.map (X.speak w) ≫ₐ u k = u j ≫ₐ g.map (X.speak w) := by
    apply s.sharp' hf hg (.inr ⟨w⟩)
    rw [AF.map_seq, AF.map_seq, e, e]
    exact a.natural _
  obtain ⟨b,h,d⟩ := s.inner.lift_mor hf hg u n
  refine ⟨b,h,s.outer.promoted_ext (s.see' hf) (s.see' hg) (h.post I) ha (fun j => ?_)⟩
  rw [AT.post_app,d,e]

variable {f' g' : AF E.triCat.ac E.triCat.ac} {F' : OverAF f'} {G' : OverAF g'}
  (p : Join I I F F') (q : Join I I G G')

/-- Liftability at vertex object x, compatibly with links. -/
def Seat (l : i.Link i f f') (m : i.Link i g g') (a : AT f' g') (x : D.triCat.ac) : Prop :=
  ∃ u, a.app (i x) ≫ₐ (m.cmp.app x).hom =
    (l.cmp.app x).hom ≫ₐ i.map u

lemma usher (a : AT f' g') (ha : F'.promoted G' a)
    (seat : ∀ j, Seat p.link q.link a (X.seat j)) :
    ∃ b, F.promoted G b ∧ p.link.Rel q.link b a := by
  have e j : ∃ u, i.map u = (p.give q a).app (X.seat j) := by
    obtain ⟨u,w⟩ := seat j
    exact ⟨u, by simp [Join.give,w]⟩
  obtain ⟨b,h,d⟩ := s.raise hf hg _ (p.give_promoted q ha) e
  exact ⟨b,h,p.rel_give q d⟩

lemma usherIso (a : AI f' g') (ha : F'.promoted G' a.hom)
    (seat : ∀ j, Seat p.link q.link a.hom (X.seat j)) :
    ∃ b : AI f g, F.promoted G b.hom ∧ p.link.Rel q.link b.hom a.hom := by
  obtain ⟨b,h,d⟩ := s.usher hf hg p q _ ha seat
  exact ⟨b.iso (fun x => s.iso _ ((d.isIso_cmp x).mp (a.app _).hom_isIso)), h,d⟩

end

variable {A : Ac.{0}} [Tensor A] (t : Concert E A)

include s in
lemma sound {H : Orch D.triCat.ac A} (b : H.Bridge t.data i) (a : Perform H)
    (laws : ∀ j, t.data.Laws (i (X.seat j)))
    (atom : ∀ d, P (a.obj d).enh) : H.Sound := by
  have mem w : P (a.word w).enh := by
    induction w with
    | nil => exact s.id
    | cons d w ih => exact s.seq' ih (atom d)
  refine a.sound X.seat ?_ (fun {v w} => s.inner.promoted_ext (mem v) (mem w))
  intro j v w q r e
  exact s.sharp' (mem v) (mem w) (.inl rfl) ((b.compat q r).mp (laws j e))

/-- Lifts of actors through-display. -/
structure Cast (t : Concert E A) (I : OverAF i) where
  f : A → AF D.triCat.ac D.triCat.ac
  actor (a) : OverAF (f a)
  matchUp (a) : Join I I (actor a) (t.perform.obj a)

variable {t} (c : Cast t I)

/-- The seat-lifting criterion for putting on the performance. -/
structure Works (X : Q.Rep D.Obj) (P : Enh D D → Prop) : Prop where
  mem (a) : P (c.actor a).enh
  map {a b} (f : Mor a b) (j) :
    Seat (c.matchUp a).link (c.matchUp b).link (t.data.map f) (X.seat j)
  assoc (a b) (j) :
    Seat ((c.matchUp a).link.seq (c.matchUp b).link) (c.matchUp _).link
      (t.data.assoc a b).hom (X.seat j)
  unit (j) : Seat (c.matchUp _).link (.id _) t.data.unit.hom (X.seat j)

variable {c} (w : Works c X P)
include s w

lemma actorMap {a b} (f : Mor a b) :
    ∃ u, (c.actor a).promoted (c.actor b) u ∧
      (c.matchUp a).link.Rel (c.matchUp b).link u (t.data.map f) :=
  s.usher (w.mem _) (w.mem _) _ _ _ (t.perform.arrow f) (w.map f)

lemma actorAssoc (a b) :
    ∃ u : AI ((c.f a).seq (c.f b)) (c.f (a ⊗ₒ b)),
      ((c.actor a).seq (c.actor b)).promoted (c.actor _) u.hom ∧
      ((c.matchUp a).link.seq (c.matchUp b).link).Rel (c.matchUp _).link
        u.hom (t.data.assoc a b).hom :=
  s.usherIso (s.seq' (w.mem _) (w.mem _)) (w.mem _)
    ((c.matchUp a).seq (c.matchUp b)) (c.matchUp _)
    _ (t.perform.assoc a b) (w.assoc a b)

lemma actorUnit :
    ∃ u : AI (c.f (tUnit A)) (AF.id _), (c.actor _).promoted (.id D) u.hom ∧
      (c.matchUp _).link.Rel (.id _) u.hom t.data.unit.hom :=
  s.usherIso (w.mem _) (by rw [OverAF.id_enh]; exact s.id)
    (c.matchUp _) (.id I) _ t.perform.unit w.unit

def act : Orch D.triCat.ac A :=
  ⟨c.f,fun f => (s.actorMap w f).choose,
    fun a b => (s.actorAssoc w a b).choose, (s.actorUnit w).choose⟩

def basis : Perform (s.act w) where
  obj := c.actor
  arrow f := (s.actorMap w f).choose_spec.1
  assoc a b := (s.actorAssoc w a b).choose_spec.1
  unit := (s.actorUnit w).choose_spec.1

def link : (s.act w).Bridge t.data i where
  square a := (c.matchUp a).link
  map f := (s.actorMap w f).choose_spec.2
  assoc a b := (s.actorAssoc w a b).choose_spec.2
  unit := (s.actorUnit w).choose_spec.2

/-- Performance lifted through the display. Actors are definitionally
the ones in the cast. -/
def showtime (laws : ∀ j, t.data.Laws (i (X.seat j))) : Performance D A :=
  ⟨s.act w,s.basis w,s.sound t (s.link w) (s.basis w) laws w.mem⟩

end Booth
end OAI.NumberTheory.Langlands.DG
