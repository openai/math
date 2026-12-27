module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# Homology preserves exact colimits

Instances for both short complexes and homological complexes. Also a
five lemma for preservation of a colimit of an exact shape.

For homology preserving exact limits (homological complexes), see
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.SharedCat

variable {J : Type*} [Category* J] {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape J C]

section

variable {D : Type*} [Category* D] {A B E F G : D ⥤ C}
    (X : J ⥤ D)

omit [Abelian C] in
private lemma post_comm [HasColimit X] (a : A ⟶ B) :
    colimit.post X A ≫ a.app (colimit X) =
      colim.map (Functor.whiskerLeft X a) ≫ colimit.post X B := by
  refine colimit.hom_ext fun i => ?_
  erw [colimit.ι_post_assoc, colimit.ι_map_assoc, colimit.ι_post]
  exact a.naturality _

variable [HasExactColimitsOfShape J C]

private lemma colim_pair {a : A ⟶ B} {b : B ⟶ E} (h : ExactPair a b) :
    ExactPair (colim.map (Functor.whiskerLeft X a)) (colim.map (Functor.whiskerLeft X b)) :=
  ExactPair.map (.of_app fun i => h.app (X.obj i)) colim

/-- Five lemma for preservation of an exact-shape colimit. -/
lemma preservesColimit_five
    {a : A ⟶ B} {b : B ⟶ E} {c : E ⟶ F} {d : F ⟶ G}
    (h₁ : ExactPair a b) (h₂ : ExactPair b c) (h₃ : ExactPair c d)
    [PreservesColimit X A] [PreservesColimit X B] [PreservesColimit X F] [PreservesColimit X G] :
    PreservesColimit X E := by
  refine .mk' fun _ => ?_
  suffices IsIso (colimit.post X E) from preservesColimit_of_isIso_post _ _
  exact ExactPair.five
    (colim_pair X h₁) (colim_pair X h₂) (colim_pair X h₃)
    (h₁.app _) (h₂.app _) (h₃.app _)
    (colimit.post X A) (colimit.post X B) (colimit.post X E) (colimit.post X F)
    (colimit.post X G)
    (post_comm X a) (post_comm X b) (post_comm X c) (post_comm X d)
    (inferInstanceAs (Epi (colimit.post X A))) (inferInstanceAs (IsIso (colimit.post X B)))
    (inferInstanceAs (IsIso (colimit.post X F))) (inferInstanceAs (Mono (colimit.post X G)))

lemma preservesColimit_left
    {a : A ⟶ B} {b : B ⟶ E} (h : ExactPair a b) (ha : Mono a)
    [PreservesColimit X B] [PreservesColimit X E] :
    PreservesColimit X A := by
  have he : ExactPair (𝟙 B) (0 : B ⟶ A) :=
    ⟨comp_zero, (ShortComplex.exact_iff_epi _ rfl).mpr (inferInstanceAs (Epi (𝟙 B)))⟩
  exact preservesColimit_five X he ⟨zero_comp, (ShortComplex.exact_iff_mono _ rfl).mpr ha⟩ h

lemma preservesColimit_right
    {a : A ⟶ B} {b : B ⟶ E} (h : ExactPair a b) (hb : Epi b)
    [PreservesColimit X A] [PreservesColimit X B] :
    PreservesColimit X E := by
  have he : ExactPair (0 : E ⟶ B) (𝟙 B) :=
    ⟨zero_comp, (ShortComplex.exact_iff_mono _ rfl).mpr (inferInstanceAs (Mono (𝟙 B)))⟩
  exact preservesColimit_five X h ⟨comp_zero, (ShortComplex.exact_iff_epi _ rfl).mpr hb⟩ he

end

open ShortComplex

section

variable [HasExactColimitsOfShape J C]

instance : PreservesColimitsOfShape J (cyclesFunctor C) where
  preservesColimit {X} := by
    have h : ExactPair (iCyclesNatTrans C) π₂Toπ₃ :=
      .of_app fun S => .of_isKernel S.iCycles_g S.cyclesIsKernel
    exact preservesColimit_left X h ((NatTrans.mono_iff_mono_app _).mpr fun S =>
      inferInstanceAs (Mono S.iCycles))

instance : PreservesColimitsOfShape J (opcyclesFunctor C) where
  preservesColimit {X} := by
    have h : ExactPair π₁Toπ₂ (pOpcyclesNatTrans C) :=
      .of_app fun S => .of_isCokernel S.f_pOpcycles S.opcyclesIsCokernel
    exact preservesColimit_right X h ((NatTrans.epi_iff_epi_app _).mpr fun S =>
      inferInstanceAs (Epi S.pOpcycles))

instance : PreservesColimitsOfShape J (homologyFunctor C) where
  preservesColimit {X} := by
    let b : cyclesFunctor C ⟶ homologyFunctor C :=
      ⟨fun S => S.homologyπ, fun _ _ f => (homologyπ_naturality f).symm⟩
    have h : ExactPair (toCyclesNatTrans C) b :=
      .of_app fun S => .of_isCokernel S.toCycles_comp_homologyπ S.homologyIsCokernel
    exact preservesColimit_right X h ((NatTrans.epi_iff_epi_app _).mpr fun S =>
      inferInstanceAs (Epi S.homologyπ))

end

open HomologicalComplex

variable {ι : Type*} (c : ComplexShape ι)

instance (i j k) : PreservesColimitsOfShape J (shortComplexFunctor' C c i j k) where
  preservesColimit := ⟨fun ht => ⟨isColimitOfIsColimitπ _
    (isColimitOfPreserves (eval C c i) ht)
    (isColimitOfPreserves (eval C c j) ht)
    (isColimitOfPreserves (eval C c k) ht)⟩⟩

instance (i) : PreservesColimitsOfShape J (shortComplexFunctor C c i) := by
  unfold shortComplexFunctor
  infer_instance

variable [HasExactColimitsOfShape J C] (i : ι)

instance : PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor C c i) :=
  preservesColimitsOfShape_of_natIso (HomologicalComplex.homologyFunctorIso C c i).symm

instance : PreservesColimitsOfShape J (HomologicalComplex.cyclesFunctor C c i) :=
  inferInstanceAs (PreservesColimitsOfShape J
    (shortComplexFunctor C c i ⋙ ShortComplex.cyclesFunctor C))

instance : PreservesColimitsOfShape J (HomologicalComplex.opcyclesFunctor C c i) :=
  inferInstanceAs (PreservesColimitsOfShape J
    (shortComplexFunctor C c i ⋙ ShortComplex.opcyclesFunctor C))

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
