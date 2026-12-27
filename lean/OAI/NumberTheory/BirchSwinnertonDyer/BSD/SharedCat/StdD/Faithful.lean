module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Induction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Push

/-!
# Bounded derived full faithfulness and essential image
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category _root_.HomologicalComplex HomologicalComplex

namespace BSD.SharedCat.StdD

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {X Y Z : CochainComplex C ℤ}

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def factor (K : CochainComplex C ℤ) :
    F.mapDerivedCategory.obj (locD.obj K) ≅ locD.obj ((send F).obj K) :=
  F.mapDerivedCategoryFactors.app K

@[reassoc]
lemma factor_map (f : X ⟶ Y) :
    F.mapDerivedCategory.map (locD.map f) ≫ (factor F Y).hom =
      (factor F X).hom ≫ push F (locD.map f) := by
  rw [push_map]
  exact F.mapDerivedCategoryFactors_hom_naturality f

lemma factor_push (f : locD.obj X ⟶ locD.obj Y) :
    F.mapDerivedCategory.map f ≫ (factor F Y).hom = (factor F X).hom ≫ push F f := by
  obtain ⟨_, s, g, _, e⟩ := roof f
  rw [← cancel_epi (F.mapDerivedCategory.map (locD.map s)),
    ← F.mapDerivedCategory.map_comp_assoc, factor_map_assoc,
    ← push_comp, e, factor_map]

lemma bijective_push_iff :
    Function.Bijective (push F (X := X) (Y := Y)) ↔
      Good F.mapDerivedCategory (locD.obj X) (locD.obj Y) := by
  let e := (factor F X).homCongr (factor F Y)
  have t (f : locD.obj X ⟶ locD.obj Y) :
      e (F.mapDerivedCategory.map f) = push F f := by
    change (factor F X).inv ≫ _ ≫ (factor F Y).hom = _
    rw [factor_push, Iso.inv_hom_id_assoc]
  constructor
  · intro h
    rw [Good, show F.mapDerivedCategory.map = e.symm ∘ push F from
      funext fun f => e.eq_symm_apply.mpr (t f)]
    exact e.symm.bijective.comp h
  · intro h
    rw [show push F = e ∘ F.mapDerivedCategory.map from funext fun f => (t f).symm]
    exact e.bijective.comp h

lemma bddFF_iff : BddFF F ↔ GoodAll F := by
  constructor
  · intro h X Y a b c d _ _ _ _
    have := TStructure.t.isGE_of_ge X (min a c) a (min_le_left ..)
    have := TStructure.t.isGE_of_ge Y (min a c) c (min_le_right ..)
    have := TStructure.t.isLE_of_le X b (max b d) (le_max_left ..)
    have := TStructure.t.isLE_of_le Y d (max b d) (le_max_right ..)
    obtain ⟨_, _, _, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isGE_of_isLE (min a c) (max b d)
    obtain ⟨_, _, _, ⟨i⟩⟩ := Y.exists_iso_Q_obj_of_isGE_of_isLE (min a c) (max b d)
    exact good_iso _ e i ((bijective_push_iff F).mp (h (min a c) (max b d) _ _))
  · intro h a b X Y _ _ _ _
    exact (bijective_push_iff F).mpr (h (Q.obj X) (Q.obj Y) a b a b)

theorem bddFF_of_refines [F.Full] [F.Faithful] (h : RefinesLeft F ∨ RefinesRight F) :
    BddFF F :=
  (bddFF_iff F).mpr (goodAll F (goodSingles h))

variable {F}

theorem BddFF.range (h : BddFF F) : BddRange F := by
  intro a b K _ _ hk
  obtain ⟨X, _, _, ⟨e⟩⟩ := ((bddFF_iff F).mp h).hit (Q.obj K) a b
    (fun i _ _ => (hk i).ofIso ((homologyFunctorFactors D i).app K).symm)
  obtain ⟨L, _, _, ⟨i⟩⟩ := X.exists_iso_Q_obj_of_isGE_of_isLE a b
  exact ⟨L, inferInstance, inferInstance,
    ⟨(factor F L).symm ≪≫ F.mapDerivedCategory.mapIso i.symm ≪≫ e⟩⟩

/-- The easy direction (any exact functor). -/
lemma in_range {K : CochainComplex D ℤ}
    (e : locD.obj ((send F).obj X) ≅ locD.obj K) (i : ℤ) :
    F.essImage (K.homology i) :=
  ⟨_, ⟨(X.mapHomologyIso F i).symm ≪≫ asIso (coh e.hom i)⟩⟩

end BSD.SharedCat.StdD

end OAI.NumberTheory.BirchSwinnertonDyer
