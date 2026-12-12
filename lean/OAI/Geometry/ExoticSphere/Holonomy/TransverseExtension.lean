import OAI.CategoryTheory.DG.MoritaDescent
import OAI.CategoryTheory.DG.PresheafModels
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.CategoryTheory.DG.PrismReflector
import OAI.CategoryTheory.DG.SegalReflection
import OAI.Geometry.ExoticSphere.Holonomy.FilteredRestriction

/-!
The integration construction supplies extensions of transverse operations and their derived
comparison maps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

universe u v
open Limits
variable (C : Type u) [Category.{v} C] [Relative C] [MonoidalCategory C] [SymmetricCategory C]

variable [HasLimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C]
  [CofCategory C]
  [LeftProper C] [MatchingAcyclicity C] [CofibrantUnit C] [Finality C] [RelativeTensor C]
    [ContinuousTensor C]

instance : AdmitsExtension C where
  ok A k := by
    let t := reindexContexts A.withDisk false (fun _ : Unit => Atlas.start k)
    let e : PrismExtension C (includeDisk A k) _ :=
      (diskInclusionData A.withDisk).prismExtension C t.strictOnSlots.preservesSlots (t.fiberComparison_initialLan C)
    exact ⟨e, fun X _ => t.segal_reflectedLan (diskInclusionData A.withDisk)
        (e.reflectedLan_arrow X)⟩

end Holonomy

end

end OAI.Geometry.ExoticSphere

/-! Discharging the `IntegrationHypotheses` hypotheses. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

instance : IntegrationHypotheses where
  body := inferInstance
  city_stable _ := inferInstance
  body_final := inferInstance
  day_final _ := inferInstance

end Holonomy

end

end OAI.Geometry.ExoticSphere
