module

public import OAI.CategoryTheory.Langlands.EpiGenerates.CoverNatural
import OAI.NumberTheory.Langlands.AFExact

/-!
# Gates

Bookkeeping for extending action and coherence from generators, especially
how equations need only be tested on generators.

* A point of an object is just a map into it from some generator.
* We can test a composite by tracking points. For the comparison it is
  enough to track one point which happens to be epic.
* A gate records how the generators are acted on by a given endofunctor;
  thus how points are carried through that gate.
* A passive family between gates satisfying naturality against the full
  active arrows extends by epi generation to a comparison of endofunctors:
  acting passively changes a point of one to a point of the other.
-/
@[expose] public section

noncomputable section
namespace OAI.CategoryTheory.Langlands.ZoomProof

open NumberTheory.Langlands

open Mor
open scoped Ac

variable {N C : Ac} {F : AF N C} {i j k : N} {X Y Z : C}

def Track (p : Mor (F i) X) (q : Mor (F j) Y) (f : Mor X Y) (a : Mor i j) : Prop :=
  p ≫ₐ f = F.map a ≫ₐ q

namespace Track
variable {p : Mor (F i) X} {q : Mor (F j) Y} {r : Mor (F k) Z} {f : Mor X Y} {a : Mor i j}

theorem one (p : Mor (F i) X) : Track p p (aid X) (aid i) := by simp [Track]

theorem go (p : Mor (F i) X) (f : Mor X Y) : Track p (p ≫ₐ f) f (aid i) := by simp [Track]

theorem seq (h : Track p q f a) {g b} (t : Track q r g b) :
    Track p r (f ≫ₐ g) (a ≫ₐ b) := by
  rw [Track, ← seq_assoc, h, seq_assoc, t, F.map_seq, seq_assoc]

theorem add (h : Track p q f a) {g b} (t : Track p q g b) :
    Track p q (f + g) (a + b) := by
  rw [Track, seq_add, h, t, F.map_add, add_seq]

theorem eq [Abel C] (h : Track p q f a) {g b} (t : Track p q g b) (hp : p.Epic)
    (e : a = b) : f = g :=
  hp.cancel.mp (by rw [h, t, e])

end Track

variable [Abel C]

/-- A chart for a right exact endofunctor, on generators and all arrows among these. -/
structure Gate (F : AF N C) (l : AF C C) (s : N → N)
    (a : ∀ {i j}, Mor (F i) (F j) → Mor (F (s i)) (F (s j))) where
  rex : l.RightExact
  e (i : N) : IsoA (l (F i)) (F (s i))
  law {i j : N} (f : Mor (F i) (F j)) : l.map f ≫ₐ (e j).hom = (e i).hom ≫ₐ a f

namespace Gate

variable {l m : AF C C} {s t : N → N}
variable {a : ∀ {i j}, Mor (F i) (F j) → Mor (F (s i)) (F (s j))}
variable {b : ∀ {i j}, Mor (F i) (F j) → Mor (F (t i)) (F (t j))}
variable (G : Gate F l s a) (D : Gate F m t b)

def pt (p : Mor (F i) X) : Mor (F (s i)) (l X) := (G.e i).inv ≫ₐ l.map p

theorem epi {p : Mor (F i) X} (hp : p.Epic) : (G.pt p).Epic :=
  (G.e _).inv_epic.seq (G.rex.map_epic hp)

theorem here (i : N) :
    Track (G.pt (aid (F i))) (aid _) (G.e i).hom (aid _) := by simp [Track, pt]

theorem inverse_law (f : Mor (F i) (F j)) :
    (G.e i).inv ≫ₐ l.map f = a f ≫ₐ (G.e j).inv := by
  apply (G.e j).hom_monic.cancel.mp
  rw [seq_assoc, G.law]
  simp

theorem track {p : Mor (F i) X} {q : Mor (F j) Y} {f : Mor X Y} {g : Mor i j}
    (h : Track p q f g) {k} (e : a (F.map g) = F.map k) :
    Track (G.pt p) (G.pt q) (l.map f) k := by
  rw [Track, pt, seq_assoc, ← l.map_seq, h, l.map_seq, ← seq_assoc,
    G.inverse_law, e, seq_assoc, pt]

def id (F : AF N C) : Gate F (.id C) (fun i => i) (fun f => f) where
  rex := fun _ _ _ _ _ h e => ⟨h, e⟩
  e i := IsoA.refl (F i)
  law f := by change f ≫ₐ aid _ = aid _ ≫ₐ f; simp

theorem pt_id (p : Mor (F i) X) : (id F).pt p = p := aid_seq _

def seq : Gate F (l.seq m) (fun i => t (s i)) (fun f => b (a f)) where
  rex := G.rex.seq D.rex
  e i := (m.iso (G.e i)).trans (D.e _)
  law {i j} f := by
    change m.map (l.map f) ≫ₐ m.map (G.e j).hom ≫ₐ (D.e _).hom =
      (m.map (G.e i).hom ≫ₐ (D.e _).hom) ≫ₐ _
    rw [← seq_assoc, ← m.map_seq, G.law, m.map_seq, seq_assoc, D.law, seq_assoc]

theorem pt_seq (p : Mor (F i) X) : (G.seq D).pt p = D.pt (G.pt p) := by
  change ((D.e _).inv ≫ₐ m.map (G.e _).inv) ≫ₐ m.map _ =
    (D.e _).inv ≫ₐ m.map ((G.e _).inv ≫ₐ _)
  rw [seq_assoc, m.map_seq]

variable (w : ∀ i, Mor (s i) (t i))

private theorem natural (h : ∀ ⦃i j⦄ (f : Mor (F i) (F j)),
    a f ≫ₐ F.map (w j) = F.map (w i) ≫ₐ b f)
    (f : Mor (F i) (F j)) :
    l.map f ≫ₐ (G.e j).hom ≫ₐ F.map (w j) ≫ₐ (D.e j).inv =
      ((G.e i).hom ≫ₐ F.map (w i) ≫ₐ (D.e i).inv) ≫ₐ m.map f := by
  rw [← seq_assoc, G.law, seq_assoc, ← seq_assoc (a f), h]
  simp only [seq_assoc, D.inverse_law]

private theorem reach (p : Mor (F i) X) (u : Mor (l X) (m X))
    (h : l.map p ≫ₐ u = ((G.e i).hom ≫ₐ F.map (w i) ≫ₐ (D.e i).inv) ≫ₐ m.map p) :
    Track (G.pt p) (D.pt p) u (w i) := by
  rw [Track, pt, seq_assoc, h]
  simp [pt]

theorem extend (c : EpiGenerates F.obj) (h : ∀ ⦃i j⦄ (f : Mor (F i) (F j)),
    a f ≫ₐ F.map (w j) = F.map (w i) ≫ₐ b f) :
    ∃ u : ∀ X, Mor (l X) (m X), ∀ ⦃i X⦄ (p : Mor (F i) X),
      Track (G.pt p) (D.pt p) (u X) (w i) := by
  obtain ⟨v, e⟩ := c.extend G.rex _ (fun _ _ f => G.natural D w h f)
  exact ⟨v.app, fun _ _ p => G.reach D w p _ (by rw [v.natural, e])⟩

theorem extendIso (c : EpiGenerates F.obj) (w : ∀ i, IsoA (s i) (t i))
    (h : ∀ ⦃i j⦄ (f : Mor (F i) (F j)),
      a f ≫ₐ F.map (w j).hom = F.map (w i).hom ≫ₐ b f) :
    ∃ u : ∀ X, IsoA (l X) (m X), ∀ ⦃i X⦄ (p : Mor (F i) X),
      Track (G.pt p) (D.pt p) (u X).hom (w i).hom := by
  obtain ⟨v, e⟩ := c.extend_iso G.rex D.rex
    (fun i => (G.e i).trans ((F.iso (w i)).trans (D.e i).symm))
    (fun _ _ f => G.natural D (fun i => (w i).hom) h f)
  exact ⟨v.app, fun _ _ p => G.reach D (fun i => (w i).hom) p _ (by rw [v.natural, e]; rfl)⟩

end Gate

omit [Abel C] in
theorem track_map (F : AF N C) (f : Mor i j) :
    Track (aid (F i)) (aid _) (F.map f) f := by simp [Track]

end OAI.CategoryTheory.Langlands.ZoomProof
