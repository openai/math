module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.DayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.All
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit

/-!
# Flat observations for box products

Say an observation is flat if as an additive functor on tests it
is exact. This passes through exact colimits and has two-of-three
for short exact sequences. Represented observations are flat.

Also recorded here some box helpers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex BSD.SharedCat

namespace BSD.P2.Obj

universe h

variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]

/-- Exactness as a functor on tests. -/
def Flat (X : Obj P) : Prop := IsExactFunctor X.obj

namespace Flat

variable {X Y Z : Obj P} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma via (hx : Flat X) (e : X ≅ Y) : Flat Y :=
  IsExactFunctor.iso hx ((AdditiveFunctor.forget _ _).mapIso e)

lemma zero (h : IsZero X) : Flat X :=
  IsExactFunctor.zero fun T => (eval T).map_isZero h

lemma reps (p : P) : Flat ((reps P).obj p) :=
  IsExactFunctor.auto (AdditiveFunctor.forget _ _ ⋙ (evaluation _ _).obj p)

lemma of_rep (h : (P2.reps P).essImage X) : Flat X := by
  obtain ⟨p,⟨e⟩⟩ := h
  exact via (reps p) e

lemma middle (s : IsSES f g) (hx : Flat X) (hz : Flat Z) : Flat Y := by
  refine IsExactFunctor.of_ses ?_
  intro a b c i j h
  exact IsSES.nine_mid (s.map (eval a)) (s.map (eval b)) (s.map (eval c))
    (IsExactFunctor.ses hx h) (IsExactFunctor.ses hz h) (by rw [← Y.obj.map_comp, h.zero, Y.obj.map_zero])
    (f.hom.naturality i).symm (g.hom.naturality i).symm
    (f.hom.naturality j).symm (g.hom.naturality j).symm


lemma left (s : IsSES f g) (h₁ : Flat Y) (h₂ : Flat Z) : Flat X := by
  refine IsExactFunctor.of_ses ?_
  intro a b c i j h
  exact IsSES.nine_left (s.map (eval a)) (s.map (eval b)) (s.map (eval c))
    (IsExactFunctor.ses h₁ h) (IsExactFunctor.ses h₂ h)
    (f.hom.naturality i).symm (g.hom.naturality i).symm
    (f.hom.naturality j).symm (g.hom.naturality j).symm


lemma right (s : IsSES f g) (h₁ : Flat X) (h₂ : Flat Y) : Flat Z := by
  refine IsExactFunctor.of_ses ?_
  intro a b c i j h
  exact IsSES.nine_right (s.map (eval a)) (s.map (eval b)) (s.map (eval c))
    (IsExactFunctor.ses h₁ h) (IsExactFunctor.ses h₂ h)
    (f.hom.naturality i).symm (g.hom.naturality i).symm
    (f.hom.naturality j).symm (g.hom.naturality j).symm


variable {I : Type*} [Category* I] [HasColimitsOfShape I AddCommGrpCat.{h}]
  [HasExactColimitsOfShape I AddCommGrpCat.{h}] {D : I ⥤ Obj P}

lemma colim {c : Cocone D} (hc : IsColimit c) (h : ∀ i, Flat (D.obj i)) :
    Flat c.pt := by
  let ev {a b : TestAb P} (f : a ⟶ b) : eval a ⟶ eval b :=
    Functor.whiskerLeft (AdditiveFunctor.forget _ _) ((evaluation _ _).map f)
  refine IsExactFunctor.of_ses ?_
  intro x y z i j e
  exact IsSES.of_isColimit (isColimitOfPreserves (eval x) hc)
    (isColimitOfPreserves (eval y) hc) (isColimitOfPreserves (eval z) hc)
    (Functor.whiskerLeft D (ev i)) (Functor.whiskerLeft D (ev j))
    (fun k => IsExactFunctor.ses (h k) e)
    (fun k => ((c.ι.app k).hom.naturality i).symm)
    (fun k => ((c.ι.app k).hom.naturality j).symm)

end Flat

attribute [local instance] Abelian.hasFiniteBiproducts

instance : AB4OfSize.{0} (Obj P) := AB4.of_AB5 _

lemma Flat.parts {I : Type*} {X : Obj P} {Y : I → Obj P}
    (s : Parts Y X) (h : ∀ i, Flat (Y i)) : Flat X := by
  refine IsExactFunctor.of_ses ?_
  intro x y z i j e
  have w {a b : TestAb P} (g : a ⟶ b) :
      X.obj.map g = (s.map (eval a)).diag (s.map (eval b)) (fun k => (Y k).obj.map g) :=
    Parts.eq_diag_of_ι _ _ _ (fun k => ((s.ι k).hom.naturality g).symm)
  rw [w i, w j]
  exact Parts.diag_isSES _ _ _ _ _ (fun k => IsExactFunctor.ses (h k) e)

lemma projective_parts {I : Type*} {X : Obj P} {Y : I → Obj P}
    (s : Parts Y X) (h : ∀ i, Projective (Y i)) : Projective X where
  factors f g _ := by
    choose v hv using (fun i => Projective.factors (s.ι i ≫ f) g)
    exact ⟨s.desc v, s.ι_ext (by simp [hv])⟩

variable (μ : BiAdd P Q R)

lemma Flat.left_day {X : Obj P} (hx : Flat X) : IsExactFunctor (μ.day.left X) := by
  obtain ⟨_,_⟩ := hx
  exact .auto _

lemma right_day (Y : Obj Q) : IsExactFunctor (μ.day.right Y) := .auto _

lemma projective_day {X : Obj P} {Y : Obj Q}
    (hx : (reps P).essImage X) (hy : (reps Q).essImage Y) :
    Projective (μ.day.obj X Y) := by
  obtain ⟨p,⟨e⟩⟩ := hx
  obtain ⟨q,⟨f⟩⟩ := hy
  exact Projective.of_iso ((μ.dayReps.app p q).symm ≪≫ μ.day.iso e f) inferInstance

/-- Bounded below and termwise flat. -/
structure Mild (X : CochainComplex (Obj P) ℤ) : Prop where
  lower : CochainLower X
  flat : ∀ i, Flat (X.X i)

namespace Mild

variable {X Y Z : CochainComplex (Obj P) ℤ}
  {f : X ⟶ Y} {g : Y ⟶ Z}

lemma zero (h : IsZero X) : Mild X :=
  have w (i) : IsZero (X.X i) := (HomologicalComplex.eval _ _ i).map_isZero h
  ⟨⟨0,(CochainComplex.isStrictlyGE_iff ..).mpr fun i _ => w i⟩,
    fun i => .zero (w i)⟩

lemma middle (e : IsSES f g) (hx : Mild X) (hz : Mild Z) : Mild Y where
  lower := by
    obtain ⟨m,_⟩ := hx.lower.bound
    obtain ⟨n,_⟩ := hz.lower.bound
    exact ⟨min m n, (CochainComplex.isStrictlyGE_iff ..).mpr fun i hi =>
      (e.f i).toExactPair.isZero
        (X.isZero_of_isStrictlyGE m i (by omega)) (Z.isZero_of_isStrictlyGE n i (by omega))⟩
  flat i := .middle (e.f i) (hx.flat i) (hz.flat i)

lemma right (e : IsSES f g) (hx : Mild X) (hy : Mild Y) : Mild Z where
  lower := by
    obtain ⟨m,_⟩ := hy.lower.bound
    exact ⟨m, (CochainComplex.isStrictlyGE_iff ..).mpr fun i hi =>
      have := (e.f i).epi
      .of_epi_eq_zero _ ((Y.isZero_of_isStrictlyGE m i hi).eq_of_src (g.f i) 0)⟩
  flat i := .right (e.f i) (hx.flat i) (hy.flat i)

lemma via (hx : Mild X) (e : X ≅ Y) : Mild Y where
  lower := by
    obtain ⟨m,_⟩ := hx.lower.bound
    exact ⟨m, (CochainComplex.isStrictlyGE_iff ..).mpr fun i hi =>
      (X.isZero_of_isStrictlyGE m i hi).of_iso ((HomologicalComplex.eval _ _ i).mapIso e.symm)⟩
  flat i := .via (hx.flat i) ((HomologicalComplex.eval _ _ i).mapIso e)

lemma of_rep [CochainLower X] (h : ∀ n, (reps P).essImage (X.X n)) : Mild X :=
  ⟨inferInstance, fun i => .of_rep (h i)⟩

lemma flat₁ (hx : Mild X) : μ.day.Flat₁ X :=
  fun i => (hx.flat i).left_day μ

end Mild

lemma flat₂ (Y : CochainComplex (Obj Q) ℤ) : μ.day.Flat₂ Y :=
  fun _ => right_day μ _

lemma projective_rbox {X : CochainComplex (Obj P) ℤ} {Y : CochainComplex (Obj Q) ℤ}
    [CochainLower X] [CochainLower Y]
    (hx : ∀ n, (reps P).essImage (X.X n)) (hy : ∀ n, (reps Q).essImage (Y.X n)) (i) :
    Projective ((μ.day.flip.box Y X).X i) :=
  projective_parts (μ.day.flip.boxParts Y X i) (fun _ => projective_day μ (hx _) (hy _))

end BSD.P2.Obj

end OAI.NumberTheory.BirchSwinnertonDyer
