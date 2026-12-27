module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TensorOf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Aug

/-!
# Insertion and augmentation on constant diagrams: box products

This extends the augmentation API in `Aug`. We use the following
abbreviations: ink = cycles on the bare complex, ends = augmentations
(degree-zero cocycles).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe u v u' v' w w'
namespace BSD.Plate.Dia

variable {C : Type u} {C' : Type u'} [Category.{v} C] [Category.{v'} C']
variable {S : Type w} [Category.{w'} S]
variable {D D' : Dia C} {E : Dia C'} {X Y Z : S} {d k : ℤ}

/-- Put X at every vertex. -/
abbrev here (D : Dia C) (X : S) : Dia S :=
  D.map ((Functor.const C).obj X)

abbrev hereMap (D : Dia C) (f : X ⟶ Y) : D.here X ⟶ᵈ D.here Y :=
  D.nat ((Functor.const C).map f)

lemma hereMap_id (D : Dia C) (X : S) : D.hereMap (𝟙 X) = (D.here X).id := rfl

lemma hereMap_comp (D : Dia C) (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.hereMap (f ≫ g) = D.hereMap f ≫ᵈ D.hereMap g := rfl

abbrev Hom.here (u : D.Hom D' k) (X : S) : (D.here X).Hom (D'.here X) k :=
  u.map ((Functor.const C).obj X)

lemma here_natural (u : D.Hom D' k) (f : X ⟶ Y) :
    u.here X ≫ᵈ D'.hereMap f = (u.here Y).pre (D.hereMap f) :=
  naturality u _

lemma here_natural₀ (u : D ⟶ᵈ D') (f : X ⟶ Y) :
    u.here X ≫ᵈ D'.hereMap f = D.hereMap f ≫ᵈ u.here Y :=
  here_natural u f

lemma here_map (D : Dia C) (F : C ⥤ C') (X : S) :
    (D.map F).here X = D.here X := rfl

lemma here_here (D : Dia C) (X : S) (Y : C') : (D.here X).here Y = D.here Y := rfl

abbrev Ink (D : Dia C) (d : ℤ) := D.Intro (-d)

abbrev Ends (D : Dia C) := D.Coda 0

/-- Signed product, sign convention as `boxDeg`. -/
abbrev Ink.weave (z : D.Ink d) (w : E.Ink k) : (D.box E).Ink (d+k) :=
  ((((z.boxDeg w).pre ((of (Discrete.mk ())).boxOf (Discrete.mk ())).inv).here (Discrete.mk ())).rez _ (neg_add ..).symm)

abbrev Ends.weave (b : D.Ends) (c : E.Ends) : (D.box E).Ends :=
  ((b.box c) ≫ᵈ ((of (Discrete.mk ())).boxOf (Discrete.mk ())).hom).here (Discrete.mk ())

lemma here_box (D : Dia C) (E : Dia C') (X Y : S) :
    (D.box E).here (X,Y) = (D.here X).box (E.here Y) := rfl

lemma Ink.weave_here (z : D.Ink d) (w : E.Ink k) (X Y : S) :
    (z.weave w).atObj (X,Y) =
      (((z.atObj X).boxDeg (w.atObj Y)).pre ((of X).boxOf Y).inv).rez _ (neg_add ..).symm :=
  congrArg (fun t => Hom.rez t _ (neg_add d k).symm)
    (Hom.map_pre (z.boxDeg w) ((of (Discrete.mk ())).boxOf (Discrete.mk ())).inv ((Functor.const _).obj (X,Y)))

lemma Ends.weave_here (b : D.Ends) (c : E.Ends) (X Y : S) :
    (b.weave c).atObj (X,Y) = (b.atObj X).box (c.atObj Y) ≫ᵈ ((of X).boxOf Y).hom :=
  Hom.map_post (b.box c) ((of (Discrete.mk ())).boxOf (Discrete.mk ())).hom ((Functor.const _).obj (X,Y))

/-! ### On words -/

abbrev edgeWord (D : Dia C) (i : D.I) : Word D.I := (D.δ i).map Sigma.fst

abbrev eraseWord (D : Dia C) (w : Word D.I) : Word D.I := w.bind D.edgeWord

lemma Ink.degree (z : D.Ink d) : z.word.All (fun i => D.deg i = d) := by
  simpa using z.word_deg

abbrev ink (D : Dia C) (d : ℤ) (w : Word D.I) (g : w.All (fun i => D.deg i = d))
    (h : D.eraseWord w = 0) : D.Ink d :=
  Intro.ofWord w (by simpa) h

@[simp]
lemma word_ink (D : Dia C) (d : ℤ) (w : Word D.I) (g h) :
    (D.ink d w g h).word = w := rfl

def Ink.Fades (z : D.Ink d) : Prop :=
  ∃ w : Word D.I, w.All (fun i => D.deg i = d+1) ∧ D.eraseWord w = z.word

lemma Ink.word_weave (z : D.Ink d) (w : E.Ink k) :
    (z.weave w).word = sg (k*d) • z.word.bind fun i => w.word.map (fun j => (i,j)) := by
  have h := DMat.box_apply D.bare.deg (-k) z.mat w.mat ((),())
  have e :
      (z.weave w).word = z.word.bind (fun i =>
        sg (-k*D.deg i) • w.word.map (fun j => (i,j))) :=
    congrArg (fun v => v.map Sigma.fst) h
  rw [e, ← Word.bind_zsmul]
  exact z.degree.bind_congr fun i hi => by rw [show D.deg i = d from hi, neg_mul, sg_neg]

lemma Ends.val_weave (b : D.Ends) (c : E.Ends) (i : D.I) (j : E.I) :
    (b.weave c).val (i,j) = b.val i * c.val j := by
  change (DMat.box (of (Discrete.mk ())).deg 0 b.mat c.mat (i,j)).run (fun _ => (1:ℤ)) = _
  rw [DMat.box_apply₀, b.mat_apply]
  simp [Coda.val]

end BSD.Plate.Dia

end OAI.NumberTheory.BirchSwinnertonDyer
