import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Presentable.Adjunction
import OAI.AlgebraicTopology.SimplicialSet.KanQuillen

/-!
This module constructs the projective model structure on diagrams of simplicial sets.
-/

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest.ProjectiveModel

open _root_.CategoryTheory Limits SSet HomotopicalAlgebra SimplicialObject
open SSet.modelCategoryQuillen
open scoped Simplicial
open scoped KanModel
universe u

noncomputable section
variable {A B X Y Z : SSet.{u}}
open Classical Function MorphismProperty

variable {C : Type u}[SmallCategory C]

abbrev Diagram (C : Type u) [SmallCategory C] := C⥤SSet.{u}

variable {K M N P : Diagram C}
section
variable (C : Type u)[SmallCategory C]
scoped instance weakEquivalences : CategoryWithWeakEquivalences (C⥤ SSet.{u}) := ⟨(_root_.HomotopicalAlgebra.weakEquivalences SSet).functorCategory C⟩
scoped instance fibrations : CategoryWithFibrations (C ⥤ SSet.{u}) := ⟨(_root_.HomotopicalAlgebra.fibrations SSet).functorCategory C⟩
scoped instance cofibrations : CategoryWithCofibrations (C ⥤ SSet.{u}) := ⟨(trivialFibrations (C⥤SSet)).llp⟩
private lemma twoOutOfThree (C : Type u)[SmallCategory C] :
    (_root_.HomotopicalAlgebra.weakEquivalences (C⥤SSet.{u})).HasTwoOutOfThreeProperty where
 comp_mem f g h k j := IsStableUnderComposition.comp_mem (f.app j) (g.app j) (h j) (k j)
 of_postcomp _f _g h k j := IsWeakEquiv.of_after (h j) (k j)
 of_precomp _f _g h k j := IsWeakEquiv.of_before (h j) (k j)

end

variable {ι : Type} {W η : ι→SSet.{u}} (i : ∀ j, W j⟶ η j)

abbrev generators (C : Type u)[SmallCategory C] :=
  MorphismProperty.ofHoms (fun x : C × ι => (evaluationLeftAdjoint _ x.1).map (i x.2))

variable (C : Type u)[SmallCategory C]

lemma rlp_generators_eq : ((ofHoms i).rlp).functorCategory C = (generators i C).rlp := by
 ext X Y f
 constructor
 · intro h A B g w
   obtain ⟨d, j⟩ := w
   apply ((evaluationAdjunctionRight SSet.{u} _).hasLiftingProperty_iff _ _).mpr; exact h d (i j) ⟨j⟩
 intro h j A B g m; cases m with
 | mk a=> apply ((evaluationAdjunctionRight SSet.{u} j).hasLiftingProperty_iff _ _).mp; exact h _ (show generators i C ((evaluationLeftAdjoint SSet.{u} j).map _) from ⟨(j,a)⟩)

private instance weakFactorizationSystem_of_small (T : MorphismProperty (Diagram C))[h :
      HasSmallObjectArgument.{u} T] :
    IsWeakFactorizationSystem T.rlp.llp T.rlp where
 rlp := rlp_llp_rlp _
 llp := rfl

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType
private instance : MorphismProperty.IsSmall.{u} (generators i C) := isSmall_ofHoms ..

private lemma isCardinalForSmallObjectArgument [∀j, IsFinitelyPresentable.{u} (W j)] :
    IsCardinalForSmallObjectArgument (generators i C) Cardinal.aleph0.{u} where
 preservesColimit {A B X Y} f hf g hg := by
   have : IsFinitelyPresentable.{u} A := by
      cases hf with | mk j=> exact (evaluationAdjunctionRight SSet.{u} _).isCardinalPresentable_leftAdjoint_obj ..
   infer_instance

private theorem weakFactorizationSystem_generators [∀j, IsFinitelyPresentable.{u} (W j)] :
    IsWeakFactorizationSystem ((ofHoms i).rlp.functorCategory C).llp
      ((ofHoms i).rlp.functorCategory C) := by
 rw[rlp_generators_eq]; let := isCardinalForSmallObjectArgument i C; let : HasSmallObjectArgument.{u} (generators i C) := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩; infer_instance

private lemma trivialFibrations_eq :
    trivialFibrations (Diagram C) = (trivialFibrations SSet).functorCategory C :=
  le_antisymm (fun _ _ _ h j => ⟨h.1 j, h.2 j⟩) (fun _ _ _ h => ⟨fun j => (h j).1,
        fun j => (h j).2⟩)

private lemma horns_eq_ofHoms :
    J.{u} = ofHoms (fun k:Σ n : ℕ, Fin (n+2) => (horn (k.1+1) k.2).ι) := by
 ext X Y f; rw[SSet.modelCategoryQuillen.J, iSup_iff]; refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ?_⟩
 · cases hn with | mk i=> apply ofHoms.mk (f:=fun k: Σ n:ℕ,Fin (n+2)=> (horn.{u} (k.1+1) k.2).ι) (⟨n,i⟩)
 cases h with | mk p=> exact ⟨_,⟨p.2⟩⟩
local instance weakFactorizationSystem_cofibrations : IsWeakFactorizationSystem (_root_.HomotopicalAlgebra.cofibrations (Diagram C)) (trivialFibrations (Diagram C)):= by
 have h : trivialFibrations (Diagram C) = (I.rlp).functorCategory C := by
   rw[ProjectiveModel.trivialFibrations_eq]; rw [← rlp_monomorphisms]; congr 1
   exact (rlp_eq_of_wfs (C := _) (_root_.HomotopicalAlgebra.cofibrations SSet)
       (trivialFibrations SSet)).symm
 change IsWeakFactorizationSystem (trivialFibrations _).llp _; rw[h]
 apply weakFactorizationSystem_generators
local instance weakFactorizationSystem_fibrations : IsWeakFactorizationSystem (_root_.HomotopicalAlgebra.fibrations (Diagram C)).llp (_root_.HomotopicalAlgebra.fibrations (Diagram C)):= by
 change IsWeakFactorizationSystem ((J.rlp).functorCategory C).llp ((J.rlp).functorCategory C)
 rw[horns_eq_ofHoms]; apply weakFactorizationSystem_generators

set_option backward.isDefEq.respectTransparency false in
private lemma fibration_evaluationRightAdjoint {i : X⟶Y} (h : J.rlp i) (j : C) :
    _root_.HomotopicalAlgebra.fibrations (Diagram C) ((evaluationRightAdjoint _ j).map i) :=
  show ((J.rlp).functorCategory C) _ from fun k A B p hp => by
  constructor
  intro a b s
  let t (f : k⟶j) : CommSq (a≫Pi.π _ f) p i (b≫Pi.π _ f) := ⟨by
    rw[Category.assoc, ←Category.assoc p, ←s.w, Category.assoc]; congr 1; symm; apply Pi.lift_comp_π⟩
  have := h p hp
  refine CommSq.HasLift.mk' ⟨Pi.lift (fun f => (t f).lift), ?_, ?_⟩
  · exact Pi.hom_ext _ _ (fun f => by erw [Category.assoc, Pi.lift_comp_π]; exact (t f).fac_left)
  exact Pi.hom_ext _ _ (fun f => by rw[Category.assoc]; erw[Pi.lift_comp_π, Pi.lift_comp_π_assoc];exact (t f).fac_right)

variable {C}

lemma weakEquivalence_app_of_llp {K M : Diagram C} {f : K⟶M} (h : (_root_.HomotopicalAlgebra.fibrations (Diagram _)).llp f)
    (j : C) :
    WeakEquivalence (f.app j) := by
 have v : (_root_.HomotopicalAlgebra.fibrations SSet).llp (f.app j) :=
   fun _ _ p hp => ((evaluationAdjunctionLeft SSet j).hasLiftingProperty_iff f p).mpr
     (h _ (fibration_evaluationRightAdjoint _ hp j))
 exact (mem_trivialCofibrations_iff _).mp
   (by rwa [← llp_eq_of_wfs (trivialCofibrations SSet) (_root_.HomotopicalAlgebra.fibrations SSet.{u})]) |>.2

variable (C : Type u) [SmallCategory C]

private theorem llp_fibrations_eq : (_root_.HomotopicalAlgebra.fibrations (Diagram C)).llp = (trivialCofibrations _) := by
 ext X Y f
 refine ⟨fun h => ⟨antitone_llp (trivialFibrations_sub_fibrations _) _ h,
       fun j => (_root_.HomotopicalAlgebra.weakEquivalence_iff _).mp
       (weakEquivalence_app_of_llp h j)⟩, fun h => ?_⟩
 let F :=
   factorizationData (_root_.HomotopicalAlgebra.fibrations (Diagram C)).llp
     (_root_.HomotopicalAlgebra.fibrations (Diagram C)) f
 have ℓ : trivialFibrations (Diagram C) F.p := ⟨F.hp, fun j => IsWeakEquiv.of_before ((KanModel.weakEquivalence_iff).1 (weakEquivalence_app_of_llp F.hi j)) (by rw [show F.i.app j≫F.p.app j = f.app j from congr_app F.fac j]; exact h.2 j)⟩
 have := (show (trivialFibrations _).llp f from h.1) F.p ℓ
 exact of_retract (RetractArrow.ofLeftLiftingProperty F.fac) F.hi
local instance : IsWeakFactorizationSystem (trivialCofibrations (Diagram C)) (_root_.HomotopicalAlgebra.fibrations (Diagram C)):= by rw [← llp_fibrations_eq]; infer_instance
attribute [local instance] ProjectiveModel.twoOutOfThree
@[instance_reducible] scoped instance modelCategory : ModelCategory (C ⥤ SSet.{u}):= ModelCategory.mk' _

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest.ProjectiveModel
