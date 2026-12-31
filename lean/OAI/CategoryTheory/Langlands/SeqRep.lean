module

public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Transferring diagrams along sequences

Some small additive categories D consist of objects represented by sequences
(each X has a specific underlying sequence `p.rep X`), and each sequence of
arrows between the representatives of X and Y maps to an arrow X → Y.

We don't require that every arrow arises this way. We require the represented
arrows to suffice to test naturality (for instance, there might be a calculus
of fractions).

Record that an object, arrow or functor transfers some sequence of objects,
arrows or functors. This lets one compose transfers through diagrams with
different paths, without the need for definitional equality at objects.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

structure SeqRep (D : Ac.{0}) {J : Type} (C : J → Ac.{0}) where
  rep : D → ∀ i, C i
  image (X Y : D) : (∀ i, Mor (rep X i) (rep Y i)) → Mor X Y
  image_id X : image X X (fun _ => aid _) = aid _
  image_seq X Y Z f g :
    image X Y f ≫ₐ image Y Z g = image X Z (fun i => f i ≫ₐ g i)
  image_sub X Y f g : image X Y f - image X Y g = image X Y (fun i => f i - g i)
  natural {E : Ac.{0}} (F G : AF D E) (a : ∀ X, Mor (F X) (G X)) :
    (∀ X Y f, F.map (image X Y f) ≫ₐ a Y = a X ≫ₐ G.map (image X Y f)) →
      ∀ {X Y} (g : Mor X Y), F.map g ≫ₐ a Y = a X ≫ₐ G.map g

namespace SeqRep

variable {J : Type} {c d e : J → Ac.{0}} {C D E : Ac.{0}}
variable (p : SeqRep C c) (q : SeqRep D d) (r : SeqRep E e)

/-- An object is represented by a sequence. -/
inductive Obj (X : C) : (∀ i, c i) → Prop
  | rep : Obj X (p.rep X)

/-- An arrow is represented by a sequence. -/
inductive Arrow {X Y : C} : Mor X Y → {x y : ∀ i, c i} → (∀ i, Mor (x i) (y i)) → Prop
  | image (a) : Arrow (p.image X Y a) a

/-- A functor acts on represented objects and arrows. -/
structure Thread (F : AF C D) (f : ∀ i, AF (c i) (d i)) : Prop where
  obj : ∀ {X x}, p.Obj X x → q.Obj (F X) (fun i => f i (x i))
  map : ∀ {X Y} {A : Mor X Y} {x y : ∀ i, c i} {a : ∀ i, Mor (x i) (y i)}, p.Arrow A a →
    q.Arrow (F.map A) (fun i => (f i).map (a i))

theorem rep_obj (X) : p.Obj X (p.rep X) := .rep

theorem image_arrow (X Y a) : p.Arrow (p.image X Y a) a := .image _

variable {p q r} {X Y Z : C} {x y z : ∀ i, c i}
section
variable {A B : Mor X Y} {a b : ∀ i, Mor (x i) (y i)}

theorem Obj.eq (h : p.Obj X x) : p.rep X = x := by cases h; rfl

theorem Arrow.source (h : p.Arrow A a) : p.Obj X x := by cases h; exact .rep

theorem Arrow.target (h : p.Arrow A a) : p.Obj Y y := by cases h; exact .rep

theorem Arrow.unique (h : p.Arrow A a) (k : p.Arrow B a) : A = B := by
  cases h; cases k; rfl

theorem Arrow.congr (h : p.Arrow A a) (k : p.Arrow B b) (eq : ∀ i, a i = b i) : A = B :=
  h.unique (funext eq ▸ k)

theorem Obj.aid_arrow (h : p.Obj X x) : p.Arrow (aid X) (fun i => aid (x i)) := by
  cases h
  rw [← p.image_id]
  exact .image _

theorem Arrow.seq (h : p.Arrow A a)
    {W : Mor Y Z} {w : ∀ i, Mor (y i) (z i)} (k : p.Arrow W w) :
    p.Arrow (A ≫ₐ W) (fun i => a i ≫ₐ w i) := by
  cases h; cases k
  rw [image_seq]
  exact .image _

theorem Arrow.sub (h : p.Arrow A a) (k : p.Arrow B b) :
    p.Arrow (A - B) (fun i => a i - b i) := by
  cases h; cases k
  rw [image_sub]
  exact .image _

end

noncomputable def Obj.send (h : p.Obj X x) (k : p.Obj Y y)
    (a : ∀ i, Mor (x i) (y i)) : Mor X Y := by
  cases h; cases k
  exact p.image X Y a

theorem Obj.send_arrow (h : p.Obj X x) (k : p.Obj Y y) (a) :
    p.Arrow (h.send k a) a := by cases h; cases k; exact .image _

theorem Arrow.isIso {A : Mor X Y} {a : ∀ i, Mor (x i) (y i)}
    (h : p.Arrow A a) (k : ∀ i, (a i).IsIso) : A.IsIso := by
  have l := h.target.send_arrow h.source (fun i => (k i).iso.inv)
  exact ⟨_, (h.seq l).congr h.source.aid_arrow (fun i => (k i).iso.hom_inv),
    (l.seq h).congr h.target.aid_arrow (fun i => (k i).iso.inv_hom)⟩

namespace Thread

noncomputable section

variable {F G : AF C D} {f g : ∀ i, AF (c i) (d i)}

theorem seq (h : p.Thread q F f) {H k} (j : q.Thread r H k) :
    p.Thread r (F.seq H) (fun i => (f i).seq (k i)) where
  obj hx := j.obj (h.obj hx)
  map ha := j.map (h.map ha)

variable (h : p.Thread q F f) (k : p.Thread q G g)

def trans (α : ∀ i, AT (f i) (g i)) : AT F G :=
  let t (X) := (h.obj .rep).send (k.obj .rep) (fun i => (α i).app (p.rep X i))
  ⟨t, p.natural F G t (fun X Y a => by
    have ht (Z) : q.Arrow (t Z) (fun i => (α i).app (p.rep Z i)) :=
      (h.obj .rep).send_arrow (k.obj .rep) _
    have u := p.image_arrow X Y a
    exact ((h.map u).seq (ht Y)).congr ((ht X).seq (k.map u)) fun i => (α i).natural (a i))⟩

theorem trans_arrow (α : ∀ i, AT (f i) (g i)) (hx : p.Obj X x) :
    q.Arrow ((h.trans k α).app X) (fun i => (α i).app (x i)) := by
  cases hx; exact (h.obj .rep).send_arrow (k.obj .rep) _

def iso (α : ∀ i, AI (f i) (g i)) : AI F G :=
  (h.trans k (fun i => (α i).hom)).iso fun _ =>
    (h.trans_arrow k _ .rep).isIso (fun i => ((α i).app _).hom_isIso)

theorem iso_arrow (α : ∀ i, AI (f i) (g i)) (hx : p.Obj X x) :
    q.Arrow ((h.iso k α).app X).hom (fun i => ((α i).app (x i)).hom) :=
  h.trans_arrow k (fun i => (α i).hom) hx

end
end Thread

end SeqRep
end OAI.CategoryTheory.Langlands
