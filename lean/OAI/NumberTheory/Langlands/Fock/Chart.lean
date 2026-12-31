module

public import OAI.NumberTheory.Langlands.DG.Cord.CordIso
public import OAI.CategoryTheory.Langlands.TensorBifunctor
public import OAI.NumberTheory.Langlands.CatExact

/-!
# Coordinates on generators

A chart expresses one object in the image of a functor, by an invertible
arrow from that generator. We use a predicate on total arrows so can
handle partial data (eventually valid) and object equalities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fock
open _root_.CategoryTheory DG
open scoped Ac

variable {E : Ac.{0}} {A : DGCat.{0}} (j : E ⥤ A.Obj)
    {x y z : E} {X Y : A.Obj}

@[instance_reducible]
def seedArrow (f : Mor x y) : Cord A := cord (j.map f.cat)

def Chart (x : E) (X : A.Obj) (p : Cord A) : Prop :=
  p.Links (j.obj x) X

/-- A charted expression for an arrow `u`. -/
structure Plots (p q : Cord A) (f : Mor x y) (u : Cord A) : Prop where
  left : Chart j x u.src p
  right : Chart j y u.tgt q
  sq : p ≫ₛ u = seedArrow j f ≫ₛ q

lemma seedArrow_id (x : E) : seedArrow j (aid x) = .id (j.obj x) :=
  Cord.congr (j.map_id x)

lemma seedArrow_seq (f : Mor x y) (g : Mor y z) :
    seedArrow j (f ≫ₐ g) = seedArrow j f ≫ₛ seedArrow j g :=
  (Cord.congr (j.map_comp f.cat g.cat)).trans (Cord.seq_cord ..).symm

lemma seedArrow_links {f : Mor x y} (h : f.IsIso) :
    (seedArrow j f).Links (j.obj x) (j.obj y) := by
  have : IsIso f.cat := (Ac.isIso_iff _).mpr h
  exact (Cord.isIso_iff (j.map f.cat)).mp (by infer_instance)

/-- Identity chart. -/
abbrev plain (x : E) : Cord A := .id (j.obj x)

lemma chart_plain (x : E) : Chart j x (j.obj x) (plain j x) := Cord.links_id _

lemma plots_plain (f : Mor x y) :
    Plots j (plain j x) (plain j y) f (seedArrow j f) :=
  ⟨chart_plain .., chart_plain ..,
   (Cord.id_seq (seedArrow j f)).trans (Cord.seq_id _).symm⟩

variable {j} {p q r u v : Cord A} {f : Mor x y}

lemma Chart.links (h : Chart j x X p) : p.Links (j.obj x) X := h

lemma Chart.id (h : Chart j x X p) : Plots j p p (aid x) (.id X) :=
  ⟨h,h,by rw [seedArrow_id, h.links.seq_id, h.links.id_seq]⟩

lemma Chart.arrow (h : Chart j x X p) : Plots j (plain j x) p (aid x) p :=
  ⟨by rw [h.links.src]; exact chart_plain .., by rw [h.links.tgt]; exact h, by rw [seedArrow_id]⟩

lemma Chart.lift (h : Chart j x X p) (k : Chart j y Y q) (l : f.IsIso) :
    ∃ u : Cord A, u.Links X Y ∧ Plots j p q f u := by
  have t := (seedArrow_links j l).seq k.links
  let u := h.links.back ≫ₛ seedArrow j f ≫ₛ q
  have s : u.Links X Y := h.links.back_links.seq t
  exact ⟨u,s,by rw [s.src]; exact h, by rw [s.tgt]; exact k,
    by unfold u; rw [← Cord.seq_assoc, h.links.seq_back, t.id_seq]⟩

namespace Plots

lemma seq (h : Plots j p q f u) {g : Mor y z} (k : Plots j q r g v) :
    Plots j p r (f ≫ₐ g) (u ≫ₛ v) :=
  ⟨h.left,k.right,by
    rw [seedArrow_seq, ← Cord.seq_assoc, h.sq, Cord.seq_assoc, k.sq, Cord.seq_assoc]⟩

lemma unique (h : Plots j p q f u) (k : Plots j p q f v) : u = v :=
  h.left.links.cancel_left rfl
    (k.left.links.tgt.symm.trans h.left.links.tgt)
    (h.sq.trans k.sq.symm)

lemma ext {g : Mor x y} (h : Plots j p q f u) (k : Plots j p q g v) (e : f = g) :
    u = v :=
  h.unique (e ▸ k)

lemma sq_id (h : Plots j p q (aid x) u) : p ≫ₛ u = q := by
  rw [h.sq, seedArrow_id, h.right.links.id_seq]

/-- Extend along changes of coordinates. -/
lemma along {p' q' a b} (h : Plots j p q f u)
    (l : Plots j p p' (aid x) a) (r : Plots j q q' (aid y) b)
    (s : v.src = a.tgt) (t : v.tgt = b.tgt)
    (square : a ≫ₛ v = u ≫ₛ b) :
    Plots j p' q' f v :=
  ⟨by rw [s]; exact l.right,
   by rw [t]; exact r.right,
   by rw [← l.sq_id, Cord.seq_assoc, square, ← Cord.seq_assoc, h.sq, Cord.seq_assoc, r.sq_id]⟩

end Plots

/-- A product realization on generators. -/
structure Weft (j : E ⥤ A.Obj) (m : BiAF E E E) where
  prod : Bia A A A
  cmp : E → E → Cord A
  chart (x y : E) : Chart j (m x y) (prod.obj (j.obj x) (j.obj y)) (cmp x y)
  plots {x x' y y' : E} (f : Mor x x') (g : Mor y y') :
    Plots j (cmp x y) (cmp x' y') (m.map f g) (prod.twin (seedArrow j f) (seedArrow j g))

namespace Weft

variable {m} (F : Weft j m)

def join (x y : E) (p q : Cord A) : Cord A :=
  F.cmp x y ≫ₛ F.prod.twin p q

lemma join_plain (x y : E) :
    F.join x y (plain j x) (plain j y) = F.cmp x y := by
  rw [join, plain, plain, Bia.twin_id, (F.chart x y).links.seq_id]

lemma mul (i : Chart j x X p) (k : Chart j y Y q) :
    Chart j (m x y) (F.prod.obj X Y) (F.join x y p q) :=
  (F.chart x y).links.seq (i.links.twin k.links F.prod)

lemma map {x' y' p' q'} {f : Mor x x'} {g : Mor y y'}
    (a : Plots j p p' f u) (b : Plots j q q' g v) :
    Plots j (F.join x y p q) (F.join x' y' p' q') (m.map f g) (F.prod.twin u v) where
  left := F.mul a.left b.left
  right := F.mul a.right b.right
  sq := by
    rw [join, Cord.seq_assoc,
      ← Bia.twin_seq _ _ _ _ _ a.left.links.tgt b.left.links.tgt,
      a.sq, b.sq, F.prod.twin_seq (seedArrow j f) (seedArrow j g) _ _
        a.right.links.src.symm b.right.links.src.symm,
      ← Cord.seq_assoc, (F.plots f g).sq, Cord.seq_assoc, join]

lemma map_id {p' q'}
    (a : Plots j p p' (aid x) u) (b : Plots j q q' (aid y) v) :
    Plots j (F.join x y p q) (F.join x y p' q') (aid (m x y)) (F.prod.twin u v) := by
  rw [← m.map_aid]
  exact F.map a b

/-- An associator family on products agrees in coordinates with α. -/
def AssocPlots {m₁ m₂ m₃ m₄} (P : Weft j m₁) (Q : Weft j m₂)
    (R : Weft j m₃) (S : Weft j m₄)
    (α : ∀ u v w : E, IsoA (m₂ (m₁ u v) w) (m₄ u (m₃ v w)))
    (a : A.Obj → A.Obj → A.Obj → Cord A) : Prop :=
  ∀ ⦃X Y Z x y z p q r⦄,
    Chart j x X p → Chart j y Y q → Chart j z Z r →
      Plots j (Q.join (m₁ x y) z (P.join x y p q) r)
        (S.join x (m₃ y z) p (R.join y z q r))
        (α x y z).hom (a X Y Z)

def BraidPlots {m₁ m₂} (P : Weft j m₁) (Q : Weft j m₂)
    (β : ∀ u v : E, IsoA (m₁ u v) (m₂ v u))
    (b : A.Obj → A.Obj → Cord A) : Prop :=
  ∀ ⦃X Y x y p q⦄,
    Chart j x X p → Chart j y Y q →
      Plots j (P.join x y p q) (Q.join y x q p)
        (β x y).hom (b X Y)

end Weft
end OAI.NumberTheory.Langlands.Fock
