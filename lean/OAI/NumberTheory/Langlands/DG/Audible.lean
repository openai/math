module

public import OAI.NumberTheory.Langlands.PerformLink
public import OAI.NumberTheory.Langlands.DG.QuiverRep

/-!
# Restriction to generators

Suppose that for some arrows out of D a graph detects and lifts
transformations. Then we can lift the compatibility for moving
coefficients through an arrow out of D, from compatibility on the
graph.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.DG
open _root_.CategoryTheory
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {D E : DGCat.{0}} {Q : Graph}

/-- Restriction to X is fully faithful on these functors. -/
structure Audible (X : Q.Rep D.Obj) (P : Enh D E → Prop) : Prop where
  ext {F G} : P F → P G → ∀ {u v : F ⟶ G}, (∀ i, atV u (X.obj i) = atV v (X.obj i)) → u = v
  lift {F G} : P F → P G → ∀ t : X.post F.h ⟶ X.post G.h,
    ∃ u : F ⟶ G, ∀ i, atV u (X.obj i) = t.app i

variable [Stable D] [Stable E]

def Graph.Rep.seat (X : Q.Rep D.Obj) (i : Q.Obj) : D.triCat.ac := X.obj i

def Graph.Rep.speak (X : Q.Rep D.Obj) {i j} (e : Q.edge i j) : Mor (X.seat i) (X.seat j) :=
  X.map e

namespace Audible
variable {X : Q.Rep D.Obj} {P : Enh D E → Prop} (r : Audible X P)

section
variable {f g : AF D.triCat.ac E.triCat.ac} {F : OverAF f} {G : OverAF g}
  (hf : P F.enh) (hg : P G.enh)
include r hf hg

lemma promoted_ext {a b} (ha : F.promoted G a) (hb : F.promoted G b)
    (h : ∀ i, a.app (X.seat i) = b.app (X.seat i)) : a = b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  have e : u = v := r.ext hf hg h
  subst v; rfl

lemma lift_mor (t : ∀ i, Mor (f (X.seat i)) (g (X.seat i)))
    (nat : ∀ {i j} (e : Q.edge i j),
      f.map (X.speak e) ≫ₐ t j = t i ≫ₐ g.map (X.speak e)) :
    ∃ a, F.promoted G a ∧ ∀ i, a.app (X.seat i) = t i := by
  have n {i j} (e : Q.edge i j) := nat e
  obtain ⟨u,h⟩ := r.lift hf hg ⟨t, fun e => by
    have w := n e
    rw [← F.map_eq, ← G.map_eq] at w
    exact w⟩
  exact ⟨_, F.promoted_under G u, h⟩

lemma iso_of_seat {a : AT f g} (ha : F.promoted G a)
    (hi : ∀ i, (a.app (X.seat i)).IsIso) (x) : (a.app x).IsIso := by
  let t := fun i => (hi i).iso
  have n {i j} (e : Q.edge i j) :
      g.map (X.speak e) ≫ₐ (t j).inv = (t i).inv ≫ₐ f.map (X.speak e) := by
    have m : f.map _ ≫ₐ (t j).hom = (t i).hom ≫ₐ _ := a.natural (X.speak e)
    apply (t i).hom_isIso.cancel_left.mp
    rw [IsoA.hom_inv_seq, ← Mor.seq_assoc, ← m, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  obtain ⟨b,hb,h⟩ := r.lift_mor hg hf (fun i => (t i).inv) n
  have e := r.promoted_ext hf hf (ha.seq hb) F.promoted_id (fun i => by
    rw [AT.seq_app,h]; exact (t i).hom_inv)
  have d := r.promoted_ext hg hg (hb.seq ha) G.promoted_id (fun i => by
    rw [AT.seq_app,h]; exact (t i).inv_hom)
  exact ⟨b.app x, congrArg (·.app x) e, congrArg (·.app x) d⟩

lemma lift_iso (t : ∀ i, IsoA (f (X.seat i)) (g (X.seat i)))
    (nat : ∀ {i j} (e : Q.edge i j),
      f.map (X.speak e) ≫ₐ (t j).hom = (t i).hom ≫ₐ g.map (X.speak e)) :
    ∃ a : AI f g, F.promoted G a.hom ∧ ∀ i, a.hom.app (X.seat i) = (t i).hom := by
  obtain ⟨a,h,e⟩ := r.lift_mor hf hg (fun i => (t i).hom) nat
  refine ⟨a.iso (r.iso_of_seat hf hg h ?_),h,e⟩
  intro i; rw [e]; exact (t i).hom_isIso

lemma iso (t : ∀ i, IsoA (f (X.seat i)) (g (X.seat i)))
    (nat : ∀ {i j} (e : Q.edge i j),
      f.map (X.speak e) ≫ₐ (t j).hom = (t i).hom ≫ₐ g.map (X.speak e)) :
    Nonempty (F.enh ≅ G.enh) := by
  obtain ⟨_,h,_⟩ := r.lift_iso hf hg t nat
  exact (OverAF.promoted_iso h).nonempty

end
end Audible

variable {A : Ac.{0}} [Tensor A]

/-- Partial evidence of compatibility with actions, on graph generators. -/
structure Tune (X : Q.Rep D.Obj) (s : ActionA D.triCat.ac A)
    (t : ActionA E.triCat.ac A) (f : AF D.triCat.ac E.triCat.ac) where
  app (i : Q.Obj) (a) : IsoA (t (f (X.seat i)) a) (f (s (X.seat i) a))
  edge {i j} (e : Q.edge i j) (a) :
    t.map (f.map (X.speak e)) (aid a) ≫ₐ (app j a).hom =
      (app i a).hom ≫ₐ f.map (s.map (X.speak e) (aid a))
  natural (i) {a b} (u : Mor a b) :
    t.map (aid _) u ≫ₐ (app i b).hom =
      (app i a).hom ≫ₐ f.map (s.map (aid _) u)

namespace Audible
variable {X : Q.Rep D.Obj} {P : Enh D E → Prop} (r : Audible X P)
  (s : Performance D A) (t : Performance E A)
  {f : AF D.triCat.ac E.triCat.ac} (F : OverAF f)
  (left : ∀ a, P (F.enh.comp (s.actor a)))
  (right : ∀ a, P ((t.actor a).comp F.enh))
include r left right

lemma move (p : Tune X s.action t.action f) :
    ∃ m : s.action.Move t.action f, ∀ i a, m.app (X.seat i) a = p.app i a := by
  have l a : P ((s.perform.obj a).seq F).enh := by rw [OverAF.seq_enh]; exact left a
  have h a : P (F.seq (t.perform.obj a)).enh := by rw [OverAF.seq_enh]; exact right a
  choose k q d using fun a => r.lift_iso (h a) (l a) (fun i => p.app i a)
    (fun e => by
      have w := p.edge e a
      erw [Orch.action_aid t.sound, Orch.action_aid s.sound] at w
      exact w)
  have nat {a b} (u : Mor a b) :
      ((t.data.map u).pre f).seq (k b).hom = (k a).hom.seq ((s.data.map u).post f) := by
    refine r.promoted_ext (h a) (l b) (((t.perform.arrow u).pre F).seq (q b))
      ((q a).seq ((s.perform.arrow u).post F)) ?_
    intro i
    have w := p.natural i u
    erw [Orch.action_aid_left t.sound, Orch.action_aid_left s.sound] at w
    rw [AT.seq_app, AT.seq_app, d, d]
    exact w
  let b : Orch.Shuttle s.data t.data f :=
    ⟨fun a => ⟨k a⟩, fun u x => congrArg (·.app x) (nat u)⟩
  exact ⟨b.cross s.sound t.sound, fun i a => IsoA.ext (d a i)⟩

end Audible
end OAI.NumberTheory.Langlands.DG
