module

public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.OverH

/-!
# Further compatibilities for the homology comparison iso

For an exact functor between abelian categories, the iso identifying the
images of homology objects with homology of the image complex is

* natural also in the choice of functor;
* compatible with cochain representatives and connecting maps.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

section
variable {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex C c)
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (τ : F ⟶ G) (i : ι)

namespace HomologicalComplex

@[reassoc]
lemma mapCyclesIso_inv_naturality_natTrans :
    τ.app _ ≫ (K.mapCyclesIso G i).inv =
      (K.mapCyclesIso F i).inv ≫ cyclesMap ((NatTrans.mapHomologicalComplex τ _).app K) i := by
  rw [← cancel_mono (((G.mapHomologicalComplex _).obj K).iCycles i),
    Category.assoc, mapCyclesIso_inv_iCycles, Category.assoc, cyclesMap_i,
    mapCyclesIso_inv_iCycles_assoc]
  exact (τ.naturality _).symm

@[reassoc]
lemma mapHomologyIso_inv_naturality_natTrans :
    τ.app _ ≫ (K.mapHomologyIso G i).inv =
      (K.mapHomologyIso F i).inv ≫ homologyMap ((NatTrans.mapHomologicalComplex τ _).app K) i := by
  rw [← cancel_epi (F.map (K.homologyπ i)), τ.naturality_assoc, mapHomologyIso_inv_π_assoc,
    mapHomologyIso_inv_π, homologyπ_naturality, mapCyclesIso_inv_naturality_natTrans_assoc]

end HomologicalComplex

end

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

namespace CochainComplex
open _root_.CochainComplex

variable (K : CochainComplex C ℤ) {A : C}
  (i : ℤ) (x : A ⟶ K.X i) (hx : x ≫ K.d i (i+1) = 0)

include hx in
omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
lemma cycle_map_eq_zero :
    F.map x ≫ ((F.mapHomologicalComplex _).obj K).d i (i+1) = 0 :=
  (F.map_comp _ _).symm.trans (by rw [hx, F.map_zero])

end CochainComplex

namespace CategoryTheory

lemma ExactPair.mapComplex
    {ι : Type*} {c : ComplexShape ι} {X Y Z : HomologicalComplex C c}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g) :
    ExactPair ((F.mapHomologicalComplex _).map f)
      ((F.mapHomologicalComplex _).map g) :=
  .of_f fun i => (h.f i).map F

namespace IsSES

lemma mapComplex
    {ι : Type*} {c : ComplexShape ι} {X Y Z : HomologicalComplex C c}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) :
    IsSES ((F.mapHomologicalComplex _).map f)
      ((F.mapHomologicalComplex _).map g) :=
  .of_f fun i => (h.f i).map F

open _root_.CochainComplex CochainComplex

variable {X Y Z : CochainComplex C ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g)

include h in
/-- Representatives computing a connecting arrow after precomposition with an epi. -/
lemma exists_δ_repr (i j : ℤ) :
    ∃ (T : C) (x : T ⟶ Z.X i) (hx : x ≫ Z.d i (i+1) = 0)
        (_ : Epi (Z.clsHom i x hx))
        (y : T ⟶ Y.X i) (_ : y ≫ g.f i = x)
        (z : T ⟶ X.X j), z ≫ f.f j = y ≫ Y.d i j := by
  have := (h.f i).epi
  obtain ⟨T, p, hp, y, hy⟩ := surjective_up_to_refinements_of_epi (g.f i) (Z.iCycles i)
  have hy' : (y ≫ Y.d i j) ≫ g.f j = 0 := by
    rw [Category.assoc, ← g.comm, ← Category.assoc, ← hy]
    simp
  refine ⟨T, p ≫ Z.iCycles i, by simp, ?_, y, hy.symm, _, (h.f j).lift_f _ hy'⟩
  rw [← Z.comp_clsHom i _ (by simp), clsHom_iCycles]
  infer_instance

@[reassoc]
lemma map_δ' (i j : ℤ) (hij : i+1=j) :
    F.map (h.δ' i j hij) ≫ (X.mapHomologyIso F j).inv =
      (Z.mapHomologyIso F i).inv ≫ (h.mapComplex F).δ' i j hij := by
  obtain ⟨T,x,hx,hpx,y,hy,z,hz⟩ := h.exists_δ_repr i j
  rw [← cancel_epi (F.map (Z.clsHom i x hx)), ← Category.assoc, ← F.map_comp,
    h.clsHom_δ' i j hij x hx y hy z hz, map_clsHom, map_clsHom_assoc]
  symm
  apply (h.mapComplex F).clsHom_δ' i j hij (F.map x) _ (F.map y) _ (F.map z)
  · exact (F.map_comp _ _).symm.trans ((congrArg F.map hz).trans (F.map_comp _ _))
  · exact (F.map_comp _ _).symm.trans (congrArg F.map hy)

end IsSES
end CategoryTheory

end OAI.NumberTheory.BirchSwinnertonDyer
