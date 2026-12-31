module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.PierDiagram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Venue

/-!
Diagram categories for venues.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open CategoryTheory DG DG.Brand

variable {I : Type}

namespace Venue
variable (X : Venue I)

def raise (K : Shape) : Venue I where
  toPier := X.toPier.raise K
  C := K ⤇ X.C
  P := K ⤇ X.P
  j := X.j.post K
  d := X.d.post K
  u i := (X.u i).post K
  bond i := high K (X.bond i)

def viewAt {K : Shape} (i : K.Obj) : Passport (X.raise K) X :=
  ⟨X.toPier.viewAt i, (vert _ i).enh, (vert _ i).enh, fun _ => 1, 1, 1⟩

lemma Fits.raise {X : Venue I} (h : X.Fits) (K : Shape) : (X.raise K).Fits :=
  fun i => (h.gate i).raise K

end Venue

namespace Passport
variable {X Y Z : Venue I}

def raise (f : Passport X Y) (K : Shape) : Passport (X.raise K) (Y.raise K) :=
  ⟨f.toLeg.raise K, f.c.post K, f.p.post K, fun i => high K (f.yellow i),
    high K f.blue, high K f.mint⟩

lemma Fits.raise {f : Passport X Y} (h : f.Fits) (K : Shape) : (f.raise K).Fits := by
  refine ⟨h.leg.raise K, fun i => (h.wing i).raise K,
    (h.blue.high K).adjust (DGCat.Obj.comp_post ..) (DGCat.Obj.comp_post ..),
    (h.mint.high K).adjust (DGCat.Obj.comp_post ..) (DGCat.Obj.comp_post ..),
    fun i => ?_⟩
  have t := congrArg (high K) (h.square i)
  simp only [map_mul, high_pre, high_post] at t
  exact t


lemma raise_comp (g : Passport Y Z) (f : Passport X Y) (K : Shape) :
    (g.comp f).raise K = (g.raise K).comp (f.raise K) := by
  simp only [raise, comp, Leg.raise, Leg.comp, DGCat.Obj.comp_post, map_mul, high_pre, high_post]
  rfl

lemma raise_refl (X : Venue I) (K : Shape) :
    (refl X).raise K = refl (X.raise K) := by
  simp only [raise, refl, Leg.raise_refl, DGCat.Obj.eta_post, map_one]
  rfl

variable {K : Shape}

lemma fits_viewAt (X : Venue I) (i : K.Obj) : (X.viewAt i).Fits := by
  refine ⟨Leg.fits_viewAt X.toPier i, fun j => Leg.fits_viewAt (X.wing j) i, ?_, ?_, fun j => ?_⟩
  · exact (Brand.Fits.refl _).adjust rfl (Leg.vert_comp_post _ _).symm
  · exact (Brand.Fits.refl _).adjust rfl (Leg.vert_comp_post _ _).symm
  · simp only [Venue.viewAt, Pier.viewAt, map_one, one_mul, mul_one]
    erw [map_one, mul_one]
    exact (post_high i (X.bond j)).symm

private lemma parallel {X Y : Venue I} {r s : Passport X Y}
    (_ : r.toLeg = s.toLeg) (_ : r.c = s.c) (_ : r.p = s.p)
    (_ : r.yellow = s.yellow) (_ : r.blue = s.blue) (_ : r.mint = s.mint) : r = s := by
  cases r; cases s; congr

lemma viewAt_raise (f : Passport X Y) (i : K.Obj) :
    (Y.viewAt i).comp (f.raise K) = f.comp (X.viewAt i) := by
  refine parallel (Leg.viewAt_raise _ _) (Leg.vert_comp_post _ _) (Leg.vert_comp_post _ _)
    (funext fun j => ?_) ?_ ?_
  all_goals simp only [comp, Venue.viewAt, raise, map_one, one_mul, mul_one]
  · exact post_high i (f.yellow j)
  · exact post_high i f.blue
  · exact post_high i f.mint

end Passport
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
