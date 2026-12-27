module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Topology
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Reduced sheaves closed under limits and colimits

The only presheaf colimit calculation needed here is evaluation
at quiet probes: unchanged by sheafification since the only covering
sieve there is the maximal one.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Opposite

namespace BSD.Probe

universe u v w
variable {P : Probe.{u}}

@[expose] def RAb.ofSheaf (F : Sheaf P.top AddCommGrpCat.{u})
    (h : (PreAb.ofPresheaf F.obj).Reduced) : P.RAb :=
  ⟨PreAb.ofPresheaf F.obj, (PreAb.isSheaf_iff _).mpr F.property, h⟩

variable {J : Type u} [SmallCategory J]

@[instance_reducible] private def createsLim (F : J ⥤ P.RAb) : CreatesLimit F P.toSheaf := by
  refine createsLimitOfFullyFaithfulOfIso' (limit.isLimit (F ⋙ P.toSheaf))
    (RAb.ofSheaf (limit (F ⋙ P.toSheaf)) ?_) (Iso.refl _)
  intro U hU
  let G := sheafToPresheaf P.top AddCommGrpCat.{u} ⋙ (evaluation _ _).obj (op U)
  let h := isLimitOfPreserves G (limit.isLimit (F ⋙ P.toSheaf))
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    (h.isZero_pt ((Functor.isZero_iff _).mpr fun j =>
      AddCommGrpCat.isZero_iff_subsingleton.mpr ((F.obj j).reduced hU)))

private theorem reduced_sheafify (F : P.Cᵒᵖ ⥤ AddCommGrpCat.{u}) (h : (PreAb.ofPresheaf F).Reduced) :
    (PreAb.ofPresheaf (sheafify P.top F)).Reduced := by
  intro U hU
  let f := toSheafify P.top F
  have surj (y : (sheafify P.top F).obj (op U)) : ∃ x, f.app (op U) x = y := by
    obtain ⟨x,hx⟩ := ((mem_top _).mp (Presheaf.imageSieve_mem P.top f y)).now_quiet hU
    exact ⟨x,hx.trans ((sheafify P.top F).map_id_apply _ y)⟩

  constructor
  intro y y'
  obtain ⟨x,rfl⟩ := surj y
  obtain ⟨x',rfl⟩ := surj y'
  exact congrArg _ ((h hU).allEq x x')

@[instance_reducible] private def createsColim (F : J ⥤ P.RAb) : CreatesColimit F P.toSheaf := by
  let G := F ⋙ P.toSheaf
  let H := G ⋙ sheafToPresheaf _ _
  let S := presheafToSheaf P.top AddCommGrpCat.{u}
  let i : H ⋙ S ≅ G := Functor.isoWhiskerLeft G (asIso (sheafificationAdjunction _ _).counit)
  let c := (IsColimit.precomposeInvEquiv i _).symm (isColimitOfPreserves S (colimit.isColimit H))
  refine createsColimitOfFullyFaithfulOfIso' c
    (RAb.ofSheaf (S.obj (colimit H)) (reduced_sheafify (colimit H) ?_)) (Iso.refl _)
  intro U hU
  let h := isColimitOfPreserves ((evaluation _ _).obj (op U)) (colimit.isColimit H)
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    (h.isZero_pt ((Functor.isZero_iff _).mpr fun j =>
      AddCommGrpCat.isZero_iff_subsingleton.mpr ((F.obj j).reduced hU)))

private theorem results :
    HasLimits P.RAb ∧ HasColimits P.RAb ∧
    PreservesLimits P.toSheaf ∧ PreservesColimits P.toSheaf ∧
    ∀ U : P.C, PreservesLimits (RAb.eval U) := by
  let : CreatesLimits P.toSheaf := ⟨⟨fun {F} => createsLim F⟩⟩
  let : CreatesColimits P.toSheaf := ⟨⟨fun {F} => createsColim F⟩⟩
  refine ⟨hasLimits_of_hasLimits_createsLimits P.toSheaf,
    hasColimits_of_hasColimits_createsColimits P.toSheaf, inferInstance, inferInstance, fun U => ?_⟩
  change PreservesLimits (P.toSheaf ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U))
  infer_instance

variable {Q : Probe.{u}}

instance [UnivLE.{v,u}] [UnivLE.{w,u}] : HasLimitsOfSize.{v,w} Q.RAb := by
  have : HasLimits Q.RAb := results.1
  exact hasLimitsOfSizeOfUnivLE.{u,u,v,w} _

instance [UnivLE.{v,u}] [UnivLE.{w,u}] : HasColimitsOfSize.{v,w} Q.RAb := by
  have : HasColimits Q.RAb := results.2.1
  exact hasColimitsOfSizeOfUnivLE.{u,u,v,w} _

instance [UnivLE.{v,u}] [UnivLE.{w,u}] : PreservesLimitsOfSize.{v,w} Q.toSheaf := by
  have : PreservesLimits Q.toSheaf := results.2.2.1
  exact preservesLimitsOfSize_of_univLE.{u,u,v,w} _

instance [UnivLE.{v,u}] [UnivLE.{w,u}] : PreservesColimitsOfSize.{v,w} Q.toSheaf := by
  have : PreservesColimits Q.toSheaf := results.2.2.2.1
  exact preservesColimitsOfSize_of_univLE.{u,u,v,w} _

instance [UnivLE.{v,u}] [UnivLE.{w,u}] (U : Q.C) : PreservesLimitsOfSize.{v,w} (RAb.eval U) := by
  have : PreservesLimits (RAb.eval U) := results.2.2.2.2 U
  exact preservesLimitsOfSize_of_univLE.{u,u,v,w} _

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
