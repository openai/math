module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Leg

/-!
# Passports

A `Venue` is a square with one side varying over markings. We
use vertices A (plain), O (pin), C (color), P (pin upgrade).

A `Passport` is a cube linking two venues, again with one side
varying over markings. One of its faces is the leg matching
plain and pin (restricting the venues each to a pier).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open CategoryTheory DG DG.Brand

structure Venue (I : Type) extends Pier where
  C : DGCat.{0}
  P : DGCat.{0}
  j : Enh A C
  d : Enh O P
  u : I → Enh C P
  bond : I → Brand (Enh A P)

variable {I : Type}

namespace Venue
variable (V : Venue I)

def Fits : Prop := ∀ i, (V.bond i).Fits ((V.u i).comp V.j) (V.d.comp V.η)

def wing (i : I) : Pier := ⟨V.C, V.P, V.u i⟩

def gate (i : I) : Leg V.toPier (V.wing i) := ⟨V.j, V.d, V.bond i⟩

lemma Fits.gate {V : Venue I} (h : V.Fits) (i : I) : (V.gate i).Fits := h i

end Venue

structure Passport (X Y : Venue I) extends Leg X.toPier Y.toPier where
  c : Enh X.C Y.C
  p : Enh X.P Y.P
  yellow : I → Brand (Enh X.C Y.P)
  blue : Brand (Enh X.A Y.C)
  mint : Brand (Enh X.O Y.P)

namespace Passport
variable {X Y Z W : Venue I}

def wing (f : Passport X Y) (i : I) : Leg (X.wing i) (Y.wing i) :=
  ⟨f.c,f.p,f.yellow i⟩


structure Fits (f : Passport X Y) : Prop where
  tag : f.tag.Fits (Y.η.comp f.a) (f.o.comp X.η)
  yellow (i) : (f.yellow i).Fits ((Y.u i).comp f.c) (f.p.comp (X.u i))
  blue : f.blue.Fits (Y.j.comp f.a) (f.c.comp X.j)
  mint : f.mint.Fits (Y.d.comp f.o) (f.p.comp X.d)
  square (i) :
    pre f.a (Y.bond i) * post Y.d f.tag * pre X.η f.mint =
    post (Y.u i) f.blue * (pre X.j (f.yellow i) * post f.p (X.bond i))

namespace Fits
variable {f : Passport X Y}

lemma leg (h : f.Fits) : f.toLeg.Fits := h.tag

lemma wing (h : f.Fits) (i : I) : (f.wing i).Fits := h.yellow i

lemma compares (h : f.Fits) (i : I) :
    Leg.Compares ((Y.gate i).comp f.toLeg) ((f.wing i).comp (X.gate i)) f.blue f.mint :=
  ⟨h.blue,h.mint,h.square i⟩

end Fits

def refl (X : Venue I) : Passport X X :=
  ⟨.refl _, X.C.eta, X.P.eta, fun _ => 1, 1, 1⟩

def comp (g : Passport Y Z) (f : Passport X Y) : Passport X Z :=
  ⟨g.toLeg.comp f.toLeg, g.c.comp f.c, g.p.comp f.p,
   fun i => pre f.c (g.yellow i) * post g.p (f.yellow i),
   pre f.a g.blue * post g.c f.blue,
   pre f.o g.mint * post g.p f.mint⟩

lemma fits_refl (X : Venue I) : (refl X).Fits := by
  refine ⟨Leg.fits_refl _, fun i => ?_, ?_, ?_, fun i => ?_⟩

  all_goals simp only [refl, Leg.refl, DGCat.Obj.comp_eta, DGCat.Obj.eta_comp, pre_eta,
    post_eta, map_one, mul_one, one_mul]
  all_goals exact .refl _

lemma Fits.comp {g : Passport Y Z} {f : Passport X Y}
    (hg : g.Fits) (hf : f.Fits) : (g.comp f).Fits := by
  refine ⟨Leg.pairFits hg.tag hf.tag, fun i => Leg.pairFits (hg.yellow i) (hf.yellow i),
    Leg.pairFits hg.blue hf.blue, Leg.pairFits hg.mint hf.mint, fun i => ?_⟩
  have l := (hg.compares i).preLeg hf.leg
  have r := (hf.compares i).postLeg (hg.wing i)
  rw [Leg.comp_assoc, Leg.comp_assoc] at l
  rw [← Leg.comp_assoc (g.wing i) (f.wing i)] at r
  exact (l.trans r).square

lemma comp_assoc (h : Passport Z W) (g : Passport Y Z) (f : Passport X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  simp only [comp, Leg.comp, map_mul, pre_post, post_comp, pre_comp, mul_assoc,
    DGCat.Obj.comp_assoc]

lemma refl_comp (f : Passport X Y) : (refl Y).comp f = f := by
  simp only [comp, Leg.comp, refl, Leg.refl, map_one, post_eta, one_mul, DGCat.Obj.eta_comp]

lemma comp_refl (f : Passport X Y) : f.comp (refl X) = f := by
  simp only [comp, Leg.comp, refl, Leg.refl, map_one, pre_eta, mul_one, DGCat.Obj.comp_eta]

end Passport
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
