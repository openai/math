module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Stereographic projection identifies the punctured four-sphere with Euclidean space. -/

namespace OAI

@[expose] public section

/-!
Reductions for Freedman's open characterization route on our homotopy sphere. Punctured X
is all that needs to be identified topologically. No condition at the puncture or near infinity
on the identification is needed.
-/
namespace AlgebraicTopology.Compactification.Stereographic
-- namespace clashes Topology?
open _root_.Topology Function Set Filter TopologicalSpace Metric

noncomputable section
abbrev away {X : Type*} (x : X) : Set X := {x}ᶜ

section Compactify
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (x : X) (y : Y) [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

/-- One point compactification even in case x is isolated. -/
def reclose : OnePoint (away x) ≃ₜ X := OnePoint.equivOfIsEmbeddingOfRangeEq
  x (fun p : away x => (p : X)) IsEmbedding.subtypeVal (Subtype.range_coe)

theorem reclose_infty : reclose x (OnePoint.infty) = x := rfl

/-- For compact Hausdorff spaces a homeomorphism of punctures suffices. -/
def extend (e : (away x) ≃ₜ (away y)) : X ≃ₜ Y :=
  ((reclose x).symm.trans e.onePointCongr).trans (reclose y)

theorem extend_point (e : (away x) ≃ₜ (away y)) : extend x y e x = y := by
  change reclose y (e.onePointCongr ((reclose x).symm x)) = y
  -- recognizer after compactifying is pointed
  rw [show (reclose x).symm x = OnePoint.infty from ((reclose x).symm_apply_eq).mpr rfl]
  rfl

end Compactify

abbrev S4 := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4+1) := ⟨by simp⟩

def openSphere (y : S4) : (away y) ≃ₜ EuclideanSpace ℝ (Fin 4) :=
 let f := stereographic' 4 y
 ((Homeomorph.setCongr (show away y = f.source by rw [show f.source = {y}ᶜ from stereographic'_source ..])).trans f.toHomeomorphSourceTarget).trans ((Homeomorph.setCongr (stereographic'_target ..)).trans (Homeomorph.Set.univ _))

/-- Reduction to the open classification; exact interface with standard Euclidean dimension 4. -/
theorem punct_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (x : X) :
    Nonempty (X ≃ₜ S4) ↔ Nonempty ((away x) ≃ₜ EuclideanSpace ℝ (Fin 4)) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(e.subtype (fun z => by simp [away])).trans (openSphere (e x))⟩
  · rintro ⟨e⟩
    obtain ⟨y, h⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one : S4.Nonempty)
    exact ⟨extend x (⟨y, h⟩ : S4) (e.trans (openSphere _).symm)⟩
end
end AlgebraicTopology.Compactification.Stereographic

end

end OAI
