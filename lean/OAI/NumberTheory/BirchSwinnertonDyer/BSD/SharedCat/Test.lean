module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kar
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Testing maps on realized homology

Image of a short-complex homology map after realization into
an abelian category. Transport through exact extensions.
For tests out of the Karoubi envelope we may pass to underlying
complexes before realization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits ShortComplex

variable {C : Type*} [Category* C] [Preadditive C]
  {D : Type*} [Category* D] [Abelian D]


/-- Footprint on short-complex homology. -/
abbrev Stamp (F : C ⥤ D) [F.Additive] {S T : ShortComplex C} (p : S ⟶ T) :=
  image (homologyMap (F.mapShortComplex.map p))

namespace Stamp

variable {S T : ShortComplex C} (p : S ⟶ T)

def wider {A B X Y : D} {p : A ⟶ B} {q : X ⟶ Y}
    (i : X ⟶ A) (r : B ⟶ Y) [Epi i] [Mono r]
    (h : i ≫ p ≫ r = q) : image p ≅ image q :=
  have := strongEpi_of_epi (i ≫ factorThruImage p)
  image.isoStrongEpiMono (i ≫ factorThruImage p) (image.ι p ≫ r)
    (by rw [Category.assoc, image.fac_assoc,h])

def square {A B X Y : D} {p : A ⟶ B} {q : X ⟶ Y}
    (e : A ≅ X) (d : B ≅ Y)
    (w : p ≫ d.hom = e.hom ≫ q) : image p ≅ image q :=
  im.mapIso (Arrow.isoMk (f := Arrow.mk p) (g := Arrow.mk q) e d w.symm)


def iso {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    Stamp F p ≅ Stamp G p := by
  have w : F.mapShortComplex.map p ≫ (T.mapNatIso e).hom =
      (S.mapNatIso e).hom ≫ G.mapShortComplex.map p :=
    hom_ext _ _ (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)
  refine square ((homologyFunctor D).mapIso (S.mapNatIso e))
    ((homologyFunctor D).mapIso (T.mapNatIso e)) ?_
  erw [← homologyMap_comp, w, homologyMap_comp]
  rfl

variable (F : C ⥤ D) [F.Additive]
  {E : Type*} [Category* E] [Abelian E]
  (K : D ⥤ E) [K.Additive] [K.PreservesHomology]

def pushImage {A B : D} (p : A ⟶ B) :
    K.obj (image p) ≅ image (K.map p) :=
  have := strongEpi_of_epi (K.map (factorThruImage p))
  image.isoStrongEpiMono (K.map (factorThruImage p)) (K.map (image.ι p))
    (by rw [← K.map_comp,image.fac])

def push : Stamp (F ⋙ K) p ≅ K.obj (Stamp F p) :=
  square _ _ (mapHomologyIso_hom_naturality (F.mapShortComplex.map p) K)
    ≪≫ (pushImage K _).symm


def openOut {S' T' : ShortComplex C} {q : S' ⟶ T'}
    (i : S' ⟶ S) (l : S ⟶ S') (hi : l ≫ i = 𝟙 _)
    (r : T ⟶ T') (s : T' ⟶ T) (hr : r ≫ s = 𝟙 _)
    (h : i ≫ p ≫ r = q) : Stamp F p ≅ Stamp F q := by
  let G := F.mapShortComplex ⋙ homologyFunctor D
  have : Epi (G.map i) := epi_of_epi_fac (show G.map l ≫ G.map i = 𝟙 _ by
    rw [← G.map_comp, hi, G.map_id])
  have : Mono (G.map r) := mono_of_mono_fac (show G.map r ≫ G.map s = 𝟙 _ by
    rw [← G.map_comp, hr, G.map_id])
  refine wider (p := G.map p) (q := G.map q) (G.map i) (G.map r) ?_
  rw [← h, G.map_comp, G.map_comp]

end Stamp

namespace FKar

variable [FDel C] {S T : ShortComplex (FKar C)}

abbrev Loose (S : ShortComplex (FKar C)) : ShortComplex C :=
  .mk S.f.f S.g.f (congrArg Hom.f S.zero)

abbrev loose (p : S ⟶ T) : Loose S ⟶ Loose T :=
  homMk _ _ _ (congrArg Hom.f p.comm₁₂) (congrArg Hom.f p.comm₂₃)


lemma lin {P Q : FKar C} (f : P ⟶ Q) :
    P.ι ≫ (of C).map f.f = f ≫ Q.ι :=
  hom_ext (f.pre.trans f.post.symm)

lemma lout {P Q : FKar C} (f : P ⟶ Q) :
    P.π ≫ f = (of C).map f.f ≫ Q.π :=
  hom_ext (f.pre.trans f.post.symm)

def loosen (S : ShortComplex (FKar C)) :
    S ⟶ (of C).mapShortComplex.obj (Loose S) :=
  homMk _ _ _ (lin _) (lin _)

def close (S : ShortComplex (FKar C)) :
    (of C).mapShortComplex.obj (Loose S) ⟶ S :=
  homMk _ _ _ (lout _) (lout _)

lemma lc (S : ShortComplex (FKar C)) : loosen S ≫ close S = 𝟙 _ :=
  ShortComplex.hom_ext _ _ ι_π ι_π ι_π

lemma open_me {P Q : FKar C} (f : P ⟶ Q) :
    P.π ≫ f ≫ Q.ι = (of C).map f.f := by
  apply hom_ext
  change P.p ≫ f.f ≫ Q.p = f.f
  rw [f.post, f.pre]


def looseStamp (p : S ⟶ T) {F : C ⥤ D} [F.Additive]
    (G : FKar C ⥤ D) [G.Additive] (e : of C ⋙ G ≅ F) :
    Stamp G p ≅ Stamp F (loose p) :=
  Stamp.openOut (q := (of C).mapShortComplex.map (loose p)) p G _ _ (lc S) _ _ (lc T)
    (ShortComplex.hom_ext _ _ (open_me _) (open_me _) (open_me _)) ≪≫
      Stamp.iso (loose p) e

end FKar


namespace PMor

variable {X Y : CochainComplex C ℤ} {k i j l : ℤ}

abbrev run (X : CochainComplex C ℤ) (i j l : ℤ) : ShortComplex C :=
  .mk _ _ (X.d_comp_d i j l)

/-- Short complex on a partial map. -/
abbrev running (p : PMor k X Y) (hi : i ≤ k) (hj : j ≤ k) (l : ℤ) :
    run X i j l ⟶ run Y i j l :=
  homMk _ _ _ (p.comm _ _ hi) (p.comm _ _ hj)

def stampRunning (p : PMor k X Y) (hi : i ≤ k) (hj : j ≤ k) (F : C ⥤ D) [F.Additive]
    (e : i+1 = j) (d : j+1 = l) :
    image ((p.map F).H hj) ≅ Stamp F (p.running hi hj l) := by
  have ei : (ComplexShape.up ℤ).prev j = i := by simp; omega
  have el : (ComplexShape.up ℤ).next j = l := by simpa
  clear e d
  subst i l
  exact Iso.refl _

/-- Common three consecutive terms. -/
abbrev three (p : PMor k X Y) (m : ℤ) (h : m+1 ≤ k) :
    run X m (m+1) (m+1+1) ⟶ run Y m (m+1) (m+1+1) :=
  running p (by omega) h _

def stampThree (p : PMor k X Y) (m : ℤ) (h : m+1 ≤ k) (F : C ⥤ D) [F.Additive] :
    image ((p.map F).H h) ≅ Stamp F (p.three m h) :=
  stampRunning p _ h F rfl rfl

end PMor

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
