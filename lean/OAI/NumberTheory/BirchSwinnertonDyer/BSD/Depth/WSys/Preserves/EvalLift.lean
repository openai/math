module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Uplift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Center

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.WSys.Preserves

open CategoryTheory P3.Vol

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [CostCat C] [CostCat D]
  {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [Linear 𝕜 D] [CostLinear 𝕜 C] [CostLinear 𝕜 D]
  {P : C ⥤ D} [P.Additive] [P.Linear 𝕜]
  (hp : (weightSys.{0} C).Preserves (weightSys D) P id)

/-- The functor induced on entire propagators commutes with evaluation. -/
theorem pentire_eval {X Y : EntCat C} (z : 𝕜) (f : X ⟶ Y) :
    hp.lift.map ((EntCat.eval z).map f) =
      (EntCat.eval z).map (hp.pentire.lift.map f) := by
  refine MatSystem.hom_ext (Mat.ext fun i j => ?_)
  have a := Mat.hasSum_iff.mp (f.entireEntries.hasSum_eval z) i j
  have b := Mat.hasSum_iff.mp ((hp.pentire.lift.map f).entireEntries.hasSum_eval z) i j
  refine (a.map (P.mapAddHom) (hp.continuous _ _)).unique ?_
  exact b.congr_fun (fun n => P.map_smul _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.WSys.Preserves
