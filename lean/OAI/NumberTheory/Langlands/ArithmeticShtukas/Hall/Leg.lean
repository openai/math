module

public import OAI.NumberTheory.Langlands.DG.Brand.BrandWhisk

/-!
# Matching pairs and their words

For two eras related by horizontal wake, we often need to specify
matching maps (a square of enhancements). `Pier`, `Leg` package
this; later used in the passport ABI of the palette argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open CategoryTheory DG DG.Brand

structure Pier where
  A : DGCat.{0}
  O : DGCat.{0}
  η : Enh A O

structure Leg (X Y : Pier) where
  a : Enh X.A Y.A
  o : Enh X.O Y.O
  tag : Brand (Enh X.A Y.O)

namespace Leg
variable {X Y Z W : Pier}

def Fits (f : Leg X Y) : Prop := f.tag.Fits (Y.η.comp f.a) (f.o.comp X.η)

def refl (X : Pier) : Leg X X := ⟨X.A.eta, X.O.eta, 1⟩

def comp (g : Leg Y Z) (f : Leg X Y) : Leg X Z :=
  ⟨g.a.comp f.a, g.o.comp f.o, pre f.a g.tag * post g.o f.tag⟩

lemma fits_refl (X : Pier) : (refl X).Fits := by
  simp only [Fits, refl, DGCat.Obj.comp_eta, DGCat.Obj.eta_comp]
  exact .refl _


lemma pairFits {X Y Z : DGCat.{0}} {X' Y' Z' : DGCat.{0}}
    {x : Enh X X'} {y : Enh Y Y'} {z : Enh Z Z'}
    {f : Enh X Y} {f' : Enh X' Y'} {g : Enh Y Z} {g' : Enh Y' Z'}
    {t : Brand (Enh X Y')} {s : Brand (Enh Y Z')}
    (hg : s.Fits (z.comp g) (g'.comp y)) (hf : t.Fits (y.comp f) (f'.comp x)) :
    (pre f s * post g' t).Fits (z.comp (g.comp f)) ((g'.comp f').comp x) := by
  have e := hg.pre f
  simp only [DGCat.Obj.comp_assoc] at e ⊢
  exact e.trans (hf.post g')

lemma Fits.comp {g : Leg Y Z} {f : Leg X Y} (hg : g.Fits) (hf : f.Fits) : (g.comp f).Fits :=
  pairFits hg hf

lemma comp_assoc (h : Leg Z W) (g : Leg Y Z) (f : Leg X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  simp only [comp, map_mul, pre_post, post_comp, pre_comp, mul_assoc, DGCat.Obj.comp_assoc]

lemma refl_comp (f : Leg X Y) : (refl Y).comp f = f := by
  simp only [comp, refl, map_one, post_eta, one_mul, DGCat.Obj.eta_comp]

lemma comp_refl (f : Leg X Y) : f.comp (refl X) = f := by
  simp only [comp, refl, map_one, pre_eta, mul_one, DGCat.Obj.comp_eta]

/-- Compatibility along chosen iso words. -/
structure Compares (f g : Leg X Y)
    (a : Brand (Enh X.A Y.A)) (o : Brand (Enh X.O Y.O)) : Prop where
  left : a.Fits f.a g.a
  right : o.Fits f.o g.o

  square : f.tag * pre X.η o = post Y.η a * g.tag

namespace Compares
variable {f g k : Leg X Y}
    {a b : Brand (Enh X.A Y.A)} {o p : Brand (Enh X.O Y.O)}

lemma refl (f : Leg X Y) : f.Compares f 1 1 := ⟨.refl _, .refl _, by simp⟩

lemma symm (h : f.Compares g a o) : g.Compares f a⁻¹ o⁻¹ := by
  refine ⟨h.left.symm, h.right.symm, ?_⟩
  rw [map_inv, map_inv, eq_mul_inv_iff_mul_eq.mpr h.square, mul_assoc, inv_mul_cancel_left]

lemma trans (h : f.Compares g a o) (h' : g.Compares k b p) :
    f.Compares k (a*b) (o*p) := by
  refine ⟨h.left.trans h'.left, h.right.trans h'.right, ?_⟩
  rw [map_mul, map_mul, ← mul_assoc, h.square, mul_assoc, h'.square, mul_assoc]

lemma preLeg (h : f.Compares g a o) {k : Leg W X} (hk : k.Fits) :
    (f.comp k).Compares (g.comp k) (pre k.a a) (pre k.o o) := by
  refine ⟨h.left.pre _, h.right.pre _, ?_⟩
  have t := congrArg (pre k.a) h.square
  rw [map_mul, map_mul, pre_post] at t
  have i := interchange h.right hk
  rw [pre_comp, pre_comp] at i
  simp only [comp]
  rw [mul_assoc, i, ← mul_assoc, t, mul_assoc]


lemma postLeg (h : f.Compares g a o) {k : Leg Y Z} (hk : k.Fits) :
    (k.comp f).Compares (k.comp g) (post k.a a) (post k.o o) := by
  refine ⟨h.left.post _, h.right.post _, ?_⟩
  have t := congrArg (post k.o) h.square
  rw [map_mul, map_mul] at t
  have i := interchange hk h.left
  rw [post_comp, post_comp] at i
  simp only [comp]
  rw [pre_post, mul_assoc, t, ← mul_assoc, ← i, mul_assoc]

lemma fits (h : f.Compares g a o) (hf : f.Fits) : g.Fits := by
  unfold Fits at *
  rw [← inv_mul_eq_iff_eq_mul.mpr h.square]
  exact (h.left.post _).symm.trans (hf.trans (h.right.pre _))

end Compares
end Leg
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
