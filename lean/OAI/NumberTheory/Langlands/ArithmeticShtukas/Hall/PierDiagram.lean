module

public import OAI.NumberTheory.Langlands.DG.Brand.BrandDiagram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Leg

/-!
Diagram categories for matching pairs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open CategoryTheory DG DG.Brand

def Pier.raise (X : Pier) (K : Shape) : Pier :=
  ⟨_, _, X.η.post K⟩

def Pier.viewAt (X : Pier) {K : Shape} (i : K.Obj) : Leg (X.raise K) X :=
  ⟨(vert _ i).enh, (vert _ i).enh, 1⟩

namespace Leg
variable {X Y Z : Pier}

def raise (f : Leg X Y) (K : Shape) : Leg (X.raise K) (Y.raise K) :=
  ⟨f.a.post K, f.o.post K, high K f.tag⟩

lemma raise_comp (g : Leg Y Z) (f : Leg X Y) (K : Shape) :
    (g.comp f).raise K = (g.raise K).comp (f.raise K) := by
  simp only [raise, comp, DGCat.Obj.comp_post, map_mul, high_pre, high_post]
  rfl

lemma raise_refl (X : Pier) (K : Shape) :
    (refl X).raise K = refl (X.raise K) := by
  simp only [raise, refl, DGCat.Obj.eta_post, map_one]
  rfl

lemma Fits.raise {f : Leg X Y} (h : f.Fits) (K : Shape) : (f.raise K).Fits := by
  have t := h.high K
  rw [DGCat.Obj.comp_post, DGCat.Obj.comp_post] at t
  exact t

lemma Compares.raise {f g : Leg X Y} {a o} (h : f.Compares g a o) (K : Shape) :
    (f.raise K).Compares (g.raise K) (high K a) (high K o) := by
  refine ⟨h.left.high _, h.right.high _, ?_⟩
  have t := congrArg (high K) h.square
  rw [map_mul, map_mul, high_pre, high_post] at t
  exact t


section
variable {K : Shape}

lemma vert_comp_post {A C : DGCat.{0}} (f : Enh A C) (i : K.Obj) :
    (vert C i).enh.comp (f.post K) = f.comp (vert A i).enh := by
  rw [Strict.enh_comp, DGCat.Obj.vert_post]

lemma viewAt_raise (f : Leg X Y) (i : K.Obj) :
    (Y.viewAt i).comp (f.raise K) = f.comp (X.viewAt i) := by
  simp only [comp, Pier.viewAt, raise, map_one, one_mul, mul_one]
  erw [vert_comp_post, vert_comp_post, post_high]
  rfl

lemma fits_viewAt (X : Pier) (i : K.Obj) : (X.viewAt i).Fits :=
  (Brand.Fits.refl _).adjust rfl (vert_comp_post _ _).symm

end

end Leg
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
