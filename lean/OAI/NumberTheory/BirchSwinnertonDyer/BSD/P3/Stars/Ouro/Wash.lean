module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Through
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StationExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AbelianJoin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.JoinEval

/-!
# Loop realization vanishing for the long system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open _root_.CategoryTheory CategoryTheory Limits SharedCat Mix

universe v
variable {ι G : Type} [Group G] [LinearOrder ι]
variable {p : Aster ι G → Prop} {b : Base ι G} {ℓ : ℝ} {bw : ι → ℝ}
variable {C : Type*} [Category.{v} C]

open HomologicalComplex
attribute [local instance] Abelian.hasFiniteBiproducts

variable {J : Finset ι}

section Fold

variable {A L : Tests p J} {j : Join A.sample A.sample} (f : j.Fold L.sample)
variable {X : Subtype p ⥤ C} (R : j.View X)

def move : L ⟶ A :=
  homOfLE ((Sample.sample_le L A).mp (Sample.ofArrow f.target))

lemma fold_target (x) :
    (R.fold f).app (target J J x) ≫ R.targetIso.hom.app x =
      ((Tests.diagram X J).map (move f)).app x :=
  (Reading.const X _ _).res_proj (R.read _) (f.le _) _
    ((Thread.le_const ..).mp (j.art_target x).le)

lemma fold_source (x) :
    (R.fold f).app (source J J x) ≫ R.sourceIso.hom.app x =
      ((Tests.diagram X J).map (move f)).app x :=
  (Reading.const X _ _).res_proj (R.read _) (f.le _) _
    ((Thread.le_const ..).mp (j.art_source x).le)

lemma fold_copy (x) :
    (R.fold f).app (target J J x) ≫ (copy R).app x = (R.fold f).app (source J J x) := by
  erw [copy, NatTrans.comp_app, ← Category.assoc, fold_target,
    ← fold_source f R x, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end Fold

variable [Preadditive C] [FDel C] [HasFastSums C] [HasFastSplitting C]
variable {D : Type*} [Category* D] [Abelian D]
variable (U : C ⥤ D) [U.Additive] (u : Inverting U)
include u

lemma move_zero
    {A L : Tests p J} {j : Join A.sample A.sample} (f : j.Fold L.sample)
    {X : Subtype p ⥤ C} (R : j.View X)
    {r B : ℝ} (k : Gust (copy R) r B) (hr : 0 ≤ r) (hb : J.card * r < B)
    (d i : ℤ) (size : i - d < J.card) :
    homologyMap ((Sample.tower d (X ⋙ U)).map ((Sample.ofTests p J).map (move f))) i = 0 := by
  erw [Sample.tower_map_ofTests]
  refine k.zero d U hr hb u i size (A:=L.sample.stars ⋙ X ⋙ U)
    (Functor.whiskerRight (R.fold f) U) ?_
    ((Tests.diagram (X ⋙ U) J).map (move f)) (Functor.whiskerRight R.targetIso.hom U) ?_
  · intro x
    exact (U.map_comp ..).symm.trans (congrArg U.map (fold_copy f R x))
  · intro x
    exact (U.map_comp ..).symm.trans (congrArg U.map (fold_target f R x))

variable {X : Subtype b.Valid ⥤ C} (h : Fast13 X ℓ bw) (pos : 0 < ℓ)
include h pos

/-- Restriction to a firm scheme kills realized cohomology below top
if we start at a sufficiently large scheme. -/
lemma to_firm (A : Tests b.Valid J) (firm : A.val.Firm ℓ bw) :
    ∃ L, ∃ f : L ⟶ A, ∀ d i : ℤ, i - d < J.card →
      homologyMap ((Sample.tower d (X ⋙ U)).map ((Sample.ofTests _ J).map f)) i = 0 := by
  have hp := Stage.long b pos
  obtain ⟨r,a,hr⟩ := (A.sample.eventually_bounded.and (Filter.eventually_ge_atTop 0)).exists
  obtain ⟨B,hb⟩ := exists_gt (J.card * r)
  obtain ⟨j,l,e⟩ := Join.exists_forward hp A.sample firm A.sample B
  choose read k using fun x => Reading.exists_precise hp.domain.habitat h.fastPlacid (j.art x)
  let R : j.View X := ⟨read⟩
  obtain ⟨L,f⟩ := j.exists_fold A.axes le_rfl le_rfl
  exact ⟨L,move f,move_zero U u f R (gust hp.domain.habitat k h l a e) hr hb⟩

omit [LinearOrder ι] u h in
lemma cofinally_firm (A : Tests b.Valid J) (bw) :
    ∃ L ≤ A, L.val.Firm ℓ bw := by
  obtain ⟨M,m,r,hr,e⟩ := exists_firm b J A.axes pos bw
  obtain ⟨L,p,q⟩ := exists_le_le A ⟨M,fun s => (m s).1⟩
  exact ⟨L,p,r,hr,fun s x k => (q s).2 (e s x k)⟩

lemma to_scheme (A : Tests b.Valid J) :
    ∃ L, ∃ f : L ⟶ A, ∀ d i : ℤ, i - d < J.card →
      homologyMap ((Sample.tower d (X ⋙ U)).map ((Sample.ofTests _ J).map f)) i = 0 := by
  obtain ⟨N,p,k⟩ := cofinally_firm pos A bw
  obtain ⟨L,f,z⟩ := to_firm U u h pos N k
  exact ⟨L,f ≫ homOfLE p,fun d i size => by
    rw [Functor.map_comp,Functor.map_comp,homologyMap_comp,z d i size, zero_comp]⟩

/-- Positive-delay vanishing. -/
theorem vanish [HasLimitsOfSize.{0,0} D] [AB5StarOfSize.{0,0} D]
    (F : FaceLimit (X ⋙ U)) (axes : (↑J : Set ι) ⊆ b.axes)
    (d i : ℤ) (size : i - d < J.card) :
    IsZero (((faceCochain d J).obj F.diagram).homology i) := by
  rw [IsZero.iff_id_eq_zero]
  refine F.ext_eval d i axes fun A => ?_
  obtain ⟨L,f,z⟩ := to_scheme U u h pos A
  have e := F.evalFrom_map d (J:=J) le_rfl ((Sample.ofTests _ J).map f)
  erw [F.evalFrom_refl d L.sample,F.evalFrom_refl d A.sample] at e
  erw [zero_comp, Category.id_comp, ← e, homologyMap_comp,z d i size, comp_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
