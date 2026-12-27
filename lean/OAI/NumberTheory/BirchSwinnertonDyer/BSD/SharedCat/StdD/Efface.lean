module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Effacement at the source and target
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Category DerivedCategory HomologicalComplex

namespace BSD.SharedCat.StdD

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasDerivedCategory C] [HasDerivedCategory D]

variable {A B : C} {i j : ℤ}

local notation "S" => single C (ComplexShape.up ℤ)

omit [HasDerivedCategory C] in
private lemma cycle_epi {P : CochainComplex C ℤ} (s : P ⟶ (S i).obj A) [QuasiIso s] :
    ∃ (p : P.cycles i ⟶ A), Epi p ∧ ∃ r, r ≫ s = (S i).map p := by
  refine ⟨P.homologyπ i ≫ homologyMap s i ≫ (singleObjHomologySelfIso _ _ _).hom,
    inferInstance, mkHomFromSingle (P.iCycles i) (fun _ _ => by simp), from_single_hom_ext ?_⟩
  rw [homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom,
    single_map_f_self, comp_f, mkHomFromSingle_f, singleObjCyclesSelfIso_hom,
    assoc, assoc, assoc, Iso.hom_inv_id, comp_id, cyclesMap_i]

omit [HasDerivedCategory C] in
private lemma opcycle_mono {P : CochainComplex C ℤ} (s : (S j).obj B ⟶ P) [QuasiIso s] :
    ∃ (p : B ⟶ P.opcycles j), Mono p ∧ ∃ r, s ≫ r = (S j).map p := by
  refine ⟨(singleObjHomologySelfIso _ _ _).inv ≫ homologyMap s j ≫ P.homologyι j,
    inferInstance, mkHomToSingle (P.pOpcycles j) (fun _ _ => by simp), to_single_hom_ext ?_⟩
  rw [homologyι_naturality, singleObjHomologySelfIso_inv_homologyι_assoc,
    single_map_f_self, comp_f, mkHomToSingle_f, singleObjOpcyclesSelfIso_hom,
    assoc, assoc, Iso.hom_inv_id_assoc, p_opcyclesMap_assoc]

omit [HasDerivedCategory C] in
private lemma vanishes (h : i ≠ j) (g : (S i).obj A ⟶ (S j).obj B) :
    g = 0 :=
  from_single_hom_ext ((isZero_single_obj_X _ _ _ _ h).eq_of_tgt ..)

lemma efface_left (h : i ≠ j)
    (f : (singleFunctor C i).obj A ⟶ (singleFunctor C j).obj B) :
    ∃ (A' : C) (p : A' ⟶ A), Epi p ∧ (singleFunctor C i).map p ≫ f = 0 := by
  change Q.obj ((S i).obj A) ⟶ Q.obj ((S j).obj B) at f
  obtain ⟨P, s, b, g, rfl⟩ := right_fac f
  have : QuasiIso s := (isIso_Q_map_iff_quasiIso ..).mp b
  obtain ⟨p, e, r, t⟩ := cycle_epi s
  refine ⟨_, p, e, ?_⟩
  change Q.map ((S i).map p) ≫ inv (Q.map s) ≫ Q.map g = 0
  rw [← t, Q.map_comp, assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp,
    vanishes h (r ≫ g), Q.map_zero]

lemma efface_right (h : i ≠ j)
    (f : (singleFunctor C i).obj A ⟶ (singleFunctor C j).obj B) :
    ∃ (B' : C) (p : B ⟶ B'), Mono p ∧ f ≫ (singleFunctor C j).map p = 0 := by
  change Q.obj ((S i).obj A) ⟶ Q.obj ((S j).obj B) at f
  obtain ⟨P, g, s, b, rfl⟩ := left_fac f
  have : QuasiIso s := (isIso_Q_map_iff_quasiIso ..).mp b
  obtain ⟨p, e, r, t⟩ := opcycle_mono s
  refine ⟨_, p, e, ?_⟩
  change (Q.map g ≫ inv (Q.map s)) ≫ Q.map ((S j).map p) = 0
  rw [← t, Q.map_comp, assoc, IsIso.inv_hom_id_assoc, ← Q.map_comp,
    vanishes h (g ≫ r), Q.map_zero]

end BSD.SharedCat.StdD

end OAI.NumberTheory.BirchSwinnertonDyer
