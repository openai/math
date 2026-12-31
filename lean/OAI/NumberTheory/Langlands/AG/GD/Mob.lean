module

public import OAI.NumberTheory.Langlands.AG.GD.CartTarget
public import OAI.NumberTheory.Langlands.AG.SchemeFpqc

/-!
# Giving a lift through a Cartesian map of groupoids

One may give lifts on representatives and check every comparison edge
there. Neither the source groupoid nor the representatives need to be
sheaves.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.AG.GD
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z : Space k}
  {G : GD X} {H : GD Y} {I : GD Z}
  {f : X ⟶ Z} {l : Y ⟶ Z} (F : Map G I f) (L : Map H I l)

structure Mob (R : ∀ {A}, X A → Y A → Prop) : Prop where
  map {A B} (g : A ⟶ B) {x y} : R x y → R (X.map g x) (Y.map g y)
  over {A} {x : X A} {y} : R x y → l.app y = f.app x
  agree {A} {x x' : X A} {y y' a} :
    R x y → R x' y' → G.Edge a x x' →
    ∀ b, L.arr.app b = F.arr.app a → H.src.app b = y → H.tgt.app b = y'
  cover {A} (x : X A) : FLocal A fun g => ∃ u v a, R u v ∧ G.Edge a u (X.map g x)

namespace Mob

open Langlands

variable {R : ∀ {A}, X A → Y A → Prop} {F L} {A : CommAlgCat.{0} k} {x : X A} {y : Y A}

def Sat (_m : Mob F L R) (x : X A) (y : Y A) : Prop :=
  ∃ u v a b, R u v ∧ G.Edge a u x ∧ H.Edge b v y ∧ L.arr.app b = F.arr.app a

variable {m : Mob F L R}

lemma Sat.over (h : m.Sat x y) : l.app y = f.app x := by
  obtain ⟨_, _, _, _, -, ha, hb, e⟩ := h
  rw [← (hb.push L).tgt, e, (ha.push F).tgt]

lemma Sat.move (h : m.Sat x y) {x' y' a b} (ha : G.Edge a x x')
    (hb : H.Edge b y y') (e : L.arr.app b = F.arr.app a) : m.Sat x' y' := by
  obtain ⟨_, _, _, _, r, ha', hb', e'⟩ := h
  exact ⟨_, _, _, _, r, ha'.comp ha, hb'.comp hb, by rw [L.comp, F.comp]; exact I.comp_congr e' e⟩

lemma Sat.target (h : m.Sat x y) {z} (r : R x z) : y = z := by
  obtain ⟨_, _, _, _, r', ha, hb, e⟩ := h
  exact hb.tgt.symm.trans (m.agree r' r ha _ e hb.src)

lemma Sat.map (h : m.Sat x y) {B} (g : A ⟶ B) :
    m.Sat (X.map g x) (Y.map g y) := by
  obtain ⟨_, _, _, _, r, ha, hb, e⟩ := h
  exact ⟨_, _, _, _, m.map g r, ha.map g, hb.map g, by rw [L.arr.naturality, F.arr.naturality, e]⟩

lemma Sat.unique (cart : L.Cart) (h : m.Sat x y) {z} (h' : m.Sat x z) : y = z := by
  obtain ⟨_, _, a, b, r, ha, hb, e⟩ := h
  obtain ⟨c, ec, hc⟩ := cart.sq.exists_app (F.arr.app (G.inv.app a)) z
    ((ha.inv.push F).src.trans h'.over.symm)
  have move := h'.move ha.inv ⟨hc, rfl⟩ ec
  have : H.inv.app b = c := cart.tgtCart.app_ext
    (by rw [L.flipInv, e, ec, F.flipInv])
    (hb.inv.tgt.trans (move.target r).symm)
  rw [← hb.inv.src, this, hc]

lemma locally (m : Mob F L R) (cart : L.Cart) (x : X A) :
    FLocal A fun g => ∃ z, m.Sat (X.map g x) z := by
  refine (m.cover x).mono ?_
  rintro B g ⟨u, v, a, r, ha⟩
  obtain ⟨b, e, hb⟩ := cart.sq.exists_app (F.arr.app a) v
    ((ha.push F).src.trans (m.over r).symm)
  exact ⟨_, _, _, _, _, r, ha, ⟨hb, rfl⟩, e⟩

lemma lift [FpqcSheaf Y] [FpqcSheaf Z] (m : Mob F L R) (cart : L.Cart) :
    ∃ (p : X ⟶ Y) (P : Map G H p),
      p ≫ l = f ∧ P.arr ≫ L.arr = F.arr ∧ ∀ {A} {x : X A} {y}, R x y → p.app x = y := by
  obtain ⟨p, hp⟩ := FpqcSheaf.exists_hom m.Sat (fun g _ _ h => h.map g)
    (fun h => h.unique cart) (m.locally cart)
  have loc {A} (x : X A) : FLocal A fun g => m.Sat (X.map g x) (p.app (X.map g x)) :=
    (m.locally cart x).mono (by rintro _ _ ⟨_, h⟩; rwa [hp _ _ h])
  have over : p ≫ l = f := by
    ext A x
    exact FpqcSheaf.eq ((loc x).mono (fun g h => by
      rw [← Hom.naturality, ← Hom.naturality]; exact h.over))
  have ew : F.arr ≫ I.src = (G.src ≫ p) ≫ l := by rw [F.square_src, Category.assoc, over]
  let w := cart.sq.lift _ _ ew
  have wf {A} (a : G.arr A) : L.arr.app (w.app a) = F.arr.app a :=
    congrArg (·.app a) (cart.sq.lift_fst _ _ ew)
  have ws {A} (a : G.arr A) : H.src.app (w.app a) = p.app (G.src.app a) :=
    congrArg (·.app a) (cart.sq.lift_snd _ _ ew)
  have wt {A} (a : G.arr A) : H.tgt.app (w.app a) = p.app (G.tgt.app a) := by
    have ha : G.Edge a (G.src.app a) (G.tgt.app a) := ⟨rfl, rfl⟩
    have hb : H.Edge (w.app a) _ _ := ⟨ws a, rfl⟩
    refine FpqcSheaf.eq ((loc (G.src.app a)).mono ?_)
    intro B g h
    rw [p.naturality] at h
    rw [← p.naturality]
    exact (hp _ _ (h.move (ha.map g) (hb.map g)
      (by rw [L.arr.naturality, F.arr.naturality, wf]))).symm
  refine ⟨p, ⟨w, ws, wt, ?_⟩, over, cart.sq.lift_fst _ _ ew, ?_⟩
  · intro A a b e
    exact cart.sq.app_ext
      (by rw [wf, F.comp, L.comp]; exact I.comp_congr (wf a).symm (wf b).symm)
      (by rw [ws, src_comp, src_comp, ws])
  · intro A x y r
    exact FpqcSheaf.eq ((loc x).mono (fun g h => by
      rw [← p.naturality]; exact h.target (m.map g r)))

end Mob
end OAI.NumberTheory.Langlands.AG.GD
