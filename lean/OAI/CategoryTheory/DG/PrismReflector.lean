import OAI.CategoryTheory.DG.PrismExtension
import OAI.CategoryTheory.DG.SplitDiagram.MatchingResolution
import OAI.CategoryTheory.DG.SplitPrismAction

/-!
We construct a reflector on split diagrams by factoring the maps induced by a prism action.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open Limits SplitDiagram ProductIndex _root_.CategoryTheory.Prod

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  [HasProjections J] [HasProjections K]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

namespace PrismReflector

set_option quotPrecheck false

local notation "π" => fst J Topology.Prismᵒᵖ
local notation "π'" => fst (ActiveCat J) Topology.Prismᵒᵖ
local notation "τ" => (OAI.CategoryTheory.DG.ProductIndex.preservesSlots_fst : PreservesSlots π)
local notation "U" => (τ).pull C

local notation "p₀" => (Opposite.op Topology.Prism.unit)

private theorem constant {X Y : SplitDiagram J C} (f : (U).obj X ⟶ (U).obj Y)
    (z : J × Topology.Prismᵒᵖ) :
    f.app z = f.app (z.1, p₀) := by
  let a : p₀ ⟶ z.2 := (Topology.Prism.const _ (Topology.Prism.point _)).op
  have ha : Active (𝟙 z.1 ×ₘ a) := Active.id z.1
  have h := f.natural ha
  change X.map (Active.id z.1) ≫ f.app z = f.app (z.1, p₀) ≫ Y.map (Active.id z.1) at h
  erw [SplitDiagram.map_id, SplitDiagram.map_id, id_comp, comp_id] at h
  exact h

local instance : (U).Faithful where
  map_injective h := congrArg ((preservesSlots_sectL p₀).pull C).map h

local instance : (U).Full where
  map_surjective f := ⟨((preservesSlots_sectL p₀).pull C).map f,
    SplitDiagram.Hom.ext (funext fun z => (constant f z).symm)⟩

local notation "pk" => (pack : ActiveCat J × Topology.Prismᵒᵖ ⥤ _)

section
variable [Relative C]

omit [MonoidalCategory C] [SymmetricCategory C] in
private lemma lan_iff {A : ActiveCat (J × Topology.Prismᵒᵖ) ⥤ C} {Y : ActiveCat J ⥤ C}
    (f : DerivedHom A ((τ).activeCat ⋙ Y)) :
    IsLan (τ).activeCat f ↔ IsLan π' (Y := Y) (res pk f) := by
  have h : IsLan pk (Y := A) (𝟙 _) := by
    constructor
    · intro B g
      refine ⟨res unpack g, ?_⟩
      rw [id_comp, ← res_comp]
      exact res_id g
    · intro B a b e
      replace e := (cancel_epi _).mp e
      replace e := congrArg (fun d => res unpack d) e
      erw [← res_comp, ← res_comp, res_id, res_id] at e
      exact e
  rw [← h.then_iff, id_comp]
  rfl

variable [HasColimitsOfSize.{0, 0} C]

private lemma lan_unit (X : SplitDiagram J C) :
    IsLan (τ).activeCat ((τ).underlyingMap (ho (((τ).splitExtensionAdj C).unit.app
            ((U).obj X)))) := by
  have h0 (Y : ActiveCat J ⥤ C) : IsLan π' (Y := Y) (𝟙 _) := {
    exists_desc g := ⟨_, (id_comp _).trans (PrismAction.res_fst_sectL p₀ g)⟩
    ext e := PrismAction.res_fst_injective ((cancel_epi _).mp e) }
  rw [lan_iff, ← Adjunction.inv_counit_map]
  have i := (WeakEq.iso (inv ((U).map (((τ).splitExtensionAdj C).counit.app X)))).isIso
  unfold PreservesCuts.underlyingMap
  nth_rw 1 [← comp_id (res pk (derivedForget _))]
  exact (h0 _).pre _

end

variable (o : SplitPrismAction J)

local notation "L" => (τ).splitExtension C
local notation "ad" => (τ).splitExtensionAdj C
local notation "H" => ((τ).pullNat C o.preservesCuts o.insertion o.active)

variable [HasColimitsOfSize.{0, 0} C] [HasLimitsOfSize.{0, 0} C]
  [HasCofFactorization C] [MatchingAcyclicity C]
local notation "d" => (SplitDiagram.factorization _ C)
local notation "M" => (OAI.CategoryTheory.DG.SplitDiagram.FactorNatTrans.middle d H)
local notation "i" => (OAI.CategoryTheory.DG.SplitDiagram.FactorNatTrans.left d H)
local notation "q" => (FactorNatTrans.right d H)

private def R : SplitDiagram J C ⥤ SplitDiagram J C := M ⋙ L

private def unit : 𝟭 (SplitDiagram J C) ⟶ R o :=
  inv (ad).counit ≫ whiskerRight i L

private lemma underlyingCof_unit (X : SplitDiagram J C) :
    underlyingCof J C ((unit o).app X) :=
  (underlyingCof J C).comp_mem ((inv (ad).counit).app X) _
    ((underlyingCof J C).of_isIso _) ((τ).underlyingCof_splitExtension
        (FactorNatTrans.left_mem d H X))

private lemma pull_unit (X : SplitDiagram J C) :
    (U).map ((unit o).app X) = (i).app X ≫ (ad).unit.app ((M).obj X) := by
  change (U).map ((inv (ad).counit).app X ≫ (L).map ((i).app X)) = _
  rw [Functor.map_comp, NatIso.isIso_inv_app, (U).map_inv,
    (ad).inv_counit_map]
  exact ((ad).unit.naturality ((i).app X)).symm

variable [Relative C] [CofCategory C] [LeftProper C]

private lemma prismReflection (X : SplitDiagram J C) :
    o.activeCat.PrismReflection (derivedForget (ho ((unit o).app X))) := by
  let v := (ad).unit.app ((M).obj X)
  have lan : IsLan π' (Y := ((R o).obj X).activeCat)
      (res pk ((τ).underlyingMap (ho v))) :=
    (lan_iff _).mp
      ((τ).underlyingMap_unit_extend (FactorNatTrans.left_mem d H X) (lan_unit X))
  have := (objectwiseTrivialFib_weakEq (FactorNatTrans.right_mem d H X)).isIso
  let t := res pk (derivedForget (ho ((q).app X)))
  have : IsIso t := by unfold t; infer_instance
  refine ⟨_, lan.pre (inv t), ?_⟩
  have key :
      res pk (derivedForget (ho ((i).app X))) ≫ t = ho (whiskerRight o.activeCat.insertion X.activeCat) := by
    unfold t
    rw [← HoAction.comp, ← HoAction.comp, ← ho_comp, FactorNatTrans.factor, derivedForget_ho,
        res_ho]
    rfl

  unfold PreservesCuts.underlyingMap v
  erw [← key, assoc, IsIso.hom_inv_id_assoc, ← HoAction.comp, ← HoAction.comp, ← ho_comp,
    ← pull_unit, ← (τ).derivedPull_ho, (τ).derivedForget_derivedPull, ← res_comp]

end PrismReflector

variable (C) [HasColimitsOfSize.{0, 0} C] [HasLimitsOfSize.{0, 0} C]
  [HasCofFactorization C] [MatchingAcyclicity C] [Relative C] [CofCategory C] [LeftProper C]

/-- Strict reflector. -/
def SplitPrismAction.reflector (o : SplitPrismAction J) : SplitReflector C o.activeCat where
  real := o.real_activeCat
  R := PrismReflector.R o
  η := PrismReflector.unit o
  prismReflection := PrismReflector.prismReflection o

lemma SplitPrismAction.underlyingCof_eta (o : SplitPrismAction J) (X) :
    underlyingCof J C ((o.reflector C).η.app X) :=
  PrismReflector.underlyingCof_unit o X

namespace SplitReflector

set_option quotPrecheck false

variable {C} {u : J ⥤ K} (h : PreservesSlots u)
  {m : PrismAction (ActiveCat K)} (r : SplitReflector C m)

local notation "L" => h.splitExtension C
local notation "U" => h.pull C
local notation "ad" => h.splitExtensionAdj C
local notation "Q₀" => SplitDiagram.replacement J C

private def extension : SplitDiagram J C ⥤ SplitDiagram K C := (Q₀ ⋙ L) ⋙ r.R

private def unitLeg : Q₀ ⟶ extension h r ⋙ U :=
  whiskerLeft Q₀ (ad).unit ≫ whiskerRight (whiskerLeft (Q₀ ⋙ L) r.η) U

private def counitLeg : U ⋙ extension h r ⟶ r.R :=
  whiskerRight (whiskerRight (whiskerLeft U augmentation) L ≫ (ad).counit) r.R

def prismExtension (a : h.InitialLan C) : PrismExtension C h.toPreservesCuts m where
  toSplitReflector := r
  E := extension h r
  Q := Q₀
  replacementMap := augmentation
  unitLeg := unitLeg h r
  counitLeg := counitLeg h r
  weakEq_replacementMap := weakEq_augmentation

  reflectedLan X := by
    let X' := (Q₀).obj X
    change m.ReflectedLan h.activeCat (h.underlyingMap (ho ((ad).unit.app X' ≫
      (U).map (r.η.app ((L).obj X')))))
    rw [ho_comp, ← h.derivedPull_ho, h.underlyingMap_post]
    exact (r.prismReflection _).reflectedLan ((underlyingCofibrant_replacement X).isLan h a)
  compat Y := by
    let X := (U).obj Y
    let g : (L).obj ((Q₀).obj X) ⟶ Y :=
      (L).map (augmentation.app X) ≫ (ad).counit.app Y
    change ((ad).unit.app ((Q₀).obj X) ≫ (U).map (r.η.app ((L).obj ((Q₀).obj X)))) ≫
      (U).map (r.R.map g) = _
    have k : r.η.app ((L).obj ((Q₀).obj X)) ≫ r.R.map g = g ≫ r.η.app Y :=
      (r.η.naturality g).symm
    erw [assoc, ← (U).map_comp, k, (U).map_comp, ← assoc]
    unfold g
    erw [(U).map_comp, ← (ad).unit.naturality_assoc (augmentation.app X),
      (ad).right_triangle_components, comp_id]
    rfl

end SplitReflector

def SplitPrismAction.prismExtension (o : SplitPrismAction K) {u : J ⥤ K} (h : PreservesSlots u)
    (a : h.InitialLan C) : PrismExtension C h.toPreservesCuts o.activeCat :=
  (o.reflector C).prismExtension h a

end

end OAI.CategoryTheory.DG
