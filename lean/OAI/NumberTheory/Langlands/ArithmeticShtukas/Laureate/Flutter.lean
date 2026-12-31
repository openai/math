module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Skein
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Reflect

/-!
# Inner conjugation preserving base
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG

open Filter Press

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {V : Stock K S}
  {Y : Type} {P : Plate K Y}
  {A D : DGCat.{0}} {r : P.graph.Rep A.Obj} {j : Enh A D}
  {L : Type} [Preorder L] {p : Print V (P.color V) L} {C : Canvas V L D.Obj}
  {t : Hue V (leaf r) j}
  {s : Staff V (P.color V)}
  (a : Frame C p t.rep)

include a in
lemma flutter [DirectedStore S] [Countable L]
    (c : C.Certain t.rep) (h : s.Clear p) (m : S.Move)
    (base : ∀ {u v} (e : P.edge u v) i,
      p.stroke (.base e) i = V.stored.move m (p.stroke (.base e) i))
    (aux : ∀ y ⦃X Z⦄ (f : V.arr X Z) i, p.stroke (.aux y (V.stored.move m f)) i =
      V.stored.move m (p.stroke (.aux y f) i)) :
    Shimmer S.tails t.rep (t.recolor (fun _ _ => V.stored.move m)).rep := by
  obtain ⟨w,k⟩ := a.inner c h m
  have step ⦃u v⦄ (e e' : Press.Dye P V u v)
      (hz : ∀ i, p.stroke e' i = V.stored.move m (p.stroke e i)) :
      ∀ᶠ d in S.tails,
        t.rep.map e ≫ (w d v).hom = (w d u).hom ≫ t.rep.map e' := by

    rw [((a.edge e').congr (Eventually.of_forall hz)).eq
      ((a.edge _).congr (h.move m e)) (c.checks ..)]
    exact k e
  refine ⟨w,?_⟩
  intro u v e
  induction e with
  | base e =>
    simpa only [Hue.base] using! step (.base e) (.base e) (base e)
  | aux y f =>
    simpa only [Hue.aux] using! step (.aux y f) (.aux y (V.stored.move m f)) (aux y f)
  | seq _ _ h k =>
    refine (h.and k).mono (fun i ht => ?_)
    obtain ⟨hi,ki⟩ := ht
    rw [Hue.seq,Hue.seq,Category.assoc,ki,← Category.assoc,hi,Category.assoc]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
