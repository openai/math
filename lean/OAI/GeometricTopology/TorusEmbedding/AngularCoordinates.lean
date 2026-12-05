module

public import OAI.GeometricTopology.TorusEmbedding.Model
public import OAI.GeometricTopology.TorusSubdivision.Preservation

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusEmbedding
open Function Set Metric Topology TopologicalSpace SmoothEmbedding InvarianceOfDomain Point TorusSubdivision _root_.OAI.GeometricTopology.Shrinking
open scoped TorusSubdivision InvarianceOfDomain.Point -- avoid OnePoint
set_option autoImplicit false
noncomputable section

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def normPreservingMap (f : E ≃L[ℝ] F) (x : E) := (‖x‖/‖f x‖) • f x
variable (f : E≃L[ℝ] F) (x : E)
theorem norm_cast' : ‖normPreservingMap f x‖=‖x‖ := by
 by_cases e : x = 0; subst x; simp [normPreservingMap]
 rw [normPreservingMap, norm_smul_of_nonneg (by positivity : 0 ≤ ‖x‖/‖f x‖), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ((EmbeddingLike.map_ne_zero_iff (f := f)).mpr e))]
theorem at_zero : normPreservingMap f 0 = 0 := by simp [normPreservingMap]
theorem continuous_cast : Continuous (normPreservingMap f) :=
    continuous_iff_continuousAt.mpr (fun x => by
 by_cases e : x = 0
 · subst x; rw [Metric.continuousAt_iff]; refine fun ε h => ⟨ε, h, fun _ v =>?_⟩
   rwa [at_zero, dist_zero_right, norm_cast',←dist_zero_right]
 apply ContinuousAt.smul _ f.continuous.continuousAt; exact continuousAt_id.norm.div (f.continuous.continuousAt.norm)
   (norm_ne_zero_iff.mpr ((EmbeddingLike.map_ne_zero_iff (f := f)).mpr e)))
theorem invert' : normPreservingMap f.symm (normPreservingMap f x) = x := by
 by_cases e : x = 0; subst x; rw [at_zero, at_zero]
 have i := norm_pos_iff.mpr e; have v := norm_pos_iff.mpr ((EmbeddingLike.map_ne_zero_iff (f := f)).mpr e)
 have b : f.symm (normPreservingMap f x) = (‖x‖/‖f x‖) • x := by rw [normPreservingMap, map_smul, f.symm_apply_apply]
 rw [normPreservingMap, norm_cast', b, norm_smul_of_nonneg (by positivity : 0 ≤ ‖x‖/‖f x‖), smul_smul]
 field_simp; simp
def radialHomeomorph : E≃ₜ F :=
    ⟨⟨normPreservingMap f,normPreservingMap f.symm,invert' f,invert' f.symm⟩,continuous_cast f,continuous_cast _⟩
end

def squareHomeomorph : ℂ≃ₜ Plane := radialHomeomorph Complex.equivRealProdCLM
@[simp] theorem norm_meter (x : ℂ) : ‖squareHomeomorph x‖=‖x‖ := norm_cast' _ _
@[simp] theorem norm_ameter (x : Plane) : ‖squareHomeomorph.symm x‖=‖x‖ := by simpa using (norm_meter (squareHomeomorph.symm x)).symm
lemma square_smul (x : ℂ) (r : ℝ) : squareHomeomorph (r • x) = r • squareHomeomorph x := by
 change normPreservingMap _ _ = _ • normPreservingMap _ _; unfold normPreservingMap; rw [map_smul, norm_smul, norm_smul]
 by_cases h : r = 0; subst r; simp
 rw [mul_div_mul_left _ _ (norm_ne_zero_iff.mpr h), smul_comm]
lemma squareHomeomorph_symm_smul (x : Plane) (r : ℝ) : squareHomeomorph.symm
    (r • x) = r • squareHomeomorph.symm x := by
 apply squareHomeomorph.injective; rw [Homeomorph.apply_symm_apply, square_smul, Homeomorph.apply_symm_apply]

/-- Same geometry, converting norm conventions. `measure` shouldn't be used as a smooth map
across corners! (Doesn't matter how it relates to the linear structure defined for that metric
space.) -/
abbrev squareCoordinates : ComplexPlanePair≃ₜ PlaneProduct :=
    squareHomeomorph.prodCongr squareHomeomorph
abbrev compactify (x : ComplexPlanePair) : CompactifiedSpace := point (squareCoordinates x)
lemma isOpenEmbedding_compactify : IsOpenEmbedding compactify :=
    OnePoint.isOpenEmbedding_coe.comp squareCoordinates.isOpenEmbedding

abbrev unitDirection (x : SquareBoundary) : UnitCircle :=
    ⟨squareHomeomorph.symm (circlePoint x), mem_sphere_zero_iff_norm.mpr (by simp)⟩
def circleEquiv : SquareBoundary≃ₜ UnitCircle where
 toFun := unitDirection
 invFun x := boundaryEquivSphere.symm ⟨squareHomeomorph (circleCoord x), mem_sphere_zero_iff_norm.mpr (by simp)⟩
 left_inv x := by apply Subtype.ext ∘ Subtype.ext; apply squareHomeomorph.apply_symm_apply
 right_inv x := by apply Subtype.ext; apply squareHomeomorph.symm_apply_apply
 continuous_toFun := (squareHomeomorph.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
 continuous_invFun := boundaryEquivSphere.symm.continuous.comp ((squareHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _)
namespace TorusParametrization
variable (p : TorusParametrization)
abbrev attachingMap (x : SquareBoundary × Disk) :=
    compactify (p (torusPoint (circleEquiv x.1) (squareHomeomorph.symm x.2.val)))
lemma isEmbedding_attachingMap : IsEmbedding p.attachingMap := by
 have f : MapsTo (fun x : SquareBoundary × Disk => torusPoint (circleEquiv x.1) (squareHomeomorph.symm x.2.val)) univ (TorusEmbedding.solidTorus 1) := fun x _ => by simp [ball_bound]
 apply isOpenEmbedding_compactify.toIsEmbedding.comp
 apply IsClosedEmbedding.isEmbedding; exact Continuous.isClosedEmbedding (continuousOn_univ.mp (p.smooth_embedding.cont.comp
   (((continuous_subtype_val.comp (circleEquiv.continuous.comp continuous_fst)).prodMk
    (squareHomeomorph.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))).continuousOn) f)) (injOn_univ.mp (p.smooth_embedding.inj.comp ((IsEmbedding.prodMap
    (IsEmbedding.subtypeVal.comp circleEquiv.isEmbedding) (squareHomeomorph.symm.isEmbedding.comp IsEmbedding.subtypeVal)).injective.injOn) f)) -- need comp defs
lemma attachingMap_polar {r : TorusSubdivision.HeightInterval}
    (d : TorusSubdivision.RadiusProfile r) (x y : SquareBoundary) (s : ℝ) (h : s ∈ r.closedInterval) :
    p.attachingMap (x, d.disk y h) = compactify (p (polarPoint (circleEquiv x) (circleEquiv y) (d.r s))) := by
 dsimp only [attachingMap, RadiusProfile.disk]; rw [squareHomeomorph_symm_smul]; rfl
end TorusParametrization
end
end GeometricTopology.TorusEmbedding

end

end OAI
