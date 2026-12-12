import OAI.CategoryTheory.BigradedDG.Morita.ThickGeneration
import OAI.Geometry.Skein.SignedDisk.Generators.PlanarCriterion

/-!
Construction by shifts and cones implies generation.
-/

/-! From strict generation to generation. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

variable {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {I J : Type} {X : I → S} {Y : J → S}
  {z : S}

lemma GeneratedByCones.toBuilt (h : GeneratedByCones X z) : S.BuiltFrom (Set.range X) z := by
  induction h with
  | start i => exact .of ⟨i,rfl⟩
  | zero a e => exact .zero e
  | shift _ c v => exact .shift c v
  | cone o _ _ a b => exact .second (CategoryTheory.BigradedDG.Morita.BundledCategory.perfectTriangleOpen o) b a

lemma GeneratedByCones.generates (h : ∀ z, GeneratedByCones X z) : S.Generates X :=
  CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff.mpr fun z => (h z).toBuilt

lemma GeneratedByCones.bind (h : GeneratedByCones X z) (f : ∀ i, GeneratedByCones Y (X i)) :
    GeneratedByCones Y z := by
  induction h with
  | start i => exact f i
  | zero a e => exact .zero _ e
  | shift _ c v => exact .shift v c
  | cone o _ _ a b => exact .cone o a b

end

end OAI.Geometry.Skein.SignedDisk.Generators
