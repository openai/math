import OAI.Geometry.ExoticSphere.SphereHomology
import OAI.Geometry.Skein.FramedTube

/-!
A change of model identifies the smooth four-manifold with its Euclidean presentation and transports
the framed tube.
-/

/-! ## The actual torus-and-neighborhood in the signed four-ball theory convention -/

namespace OAI.Geometry.ExoticSphere

open scoped _root_.Manifold ContDiff _root_.Topology
open _root_.Manifold Function Set _root_.Topology Filter Manifold.PartialDiffeomorph
open Skein ExoticSphere Manifold.Gluing
open CapGluing ExoticSphere

noncomputable section
namespace Cap

/-- Euclidean charts from the given smooth structure. -/
abbrev manifoldModel : SmoothStructure CappedManifold 4 where
  E := Manifold.TorusModel.E₄; H := Manifold.TorusModel.CornerSpace₄; I := Manifold.TorusModel.I₄; dim := Manifold.TorusModel.finrank_E₄

lemma dimension : Module.finrank ℝ AmbientSpace = 4 := finrank_euclideanSpace_fin
scoped instance euclideanCharts : ChartedSpace AmbientSpace CappedManifold := SmoothStructure.remodeled (𝓡 4) dimension manifoldModel
scoped instance smoothEuclideanCharts : IsManifold (𝓡 4) ∞ CappedManifold := SmoothStructure.remodeled_manifold (𝓡 4) dimension manifoldModel

def changeModel : Diffeomorph Manifold.TorusModel.I₄ (𝓡 4) CappedManifold CappedManifold ∞ :=
  SmoothStructure.changeModelDiffeo (𝓡 4) dimension manifoldModel

def orientation : Manifold.ChartOrientation AmbientSpace CappedManifold :=
 Manifold.ChartOrientation.ofTangentOrientation
   (Manifold.TangentOrientation.AtlasOrientation.pullback changeModel.symm.isLocalDiffeomorph
     dimension (Classical.choice orientable_cappedManifold))

/-- `X` contains *whole* `T² × plane`. -/
abbrev capTube := capTubes.tube (3 : Fin 4)

abbrev toPlane : Skein.Euclidean 2 ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

private def changeTubeModel :
    Diffeomorph 𝓘(ℝ, TubeModel) Manifold.TorusModel.I₄ TorusTube Manifold.TorusModel.Tube ∞ := by

  refine {
    toEquiv := Equiv.prodCongr (Equiv.refl Torus) toPlane.toLinearEquiv.toEquiv
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · have e :
        ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) Manifold.TorusModel.I₄ ∞
          (fun p : Manifold.TorusModel.Torus × Skein.Euclidean 2 => (p.1, toPlane p.2)) :=
      contMDiff_fst.prodMk (toPlane.contDiff.contMDiff.comp contMDiff_snd)
    rw [← modelWithCornersSelf_prod] at e
    replace e : ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) Manifold.TorusModel.I₄ ∞ (fun p : TorusTube => (p.1, toPlane p.2)) := e
    rw [← modelWithCornersSelf_prod] at e
    exact e
  have e :
      ContMDiff Manifold.TorusModel.I₄ (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) ∞
        (fun p : Manifold.TorusModel.Torus × ℂ => (p.1, toPlane.symm p.2)) :=
      contMDiff_fst.prodMk (toPlane.symm.contDiff.contMDiff.comp contMDiff_snd)
  rw [← modelWithCornersSelf_prod] at e
  replace e : ContMDiff Manifold.TorusModel.I₄ (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞ (fun p : Manifold.TorusModel.Tube => (p.1, toPlane.symm p.2)) := e
  rw [← modelWithCornersSelf_prod] at e
  exact e

private abbrev embedTube : TorusTube → CappedManifold :=
  changeModel ∘ capTube.embedding ∘ changeTubeModel

private theorem isLocalDiffeomorph_embedTube :
    IsLocalDiffeomorph 𝓘(ℝ, TubeModel) (𝓡 4) ∞ embedTube := by
  intro p
  exact (changeTubeModel.isLocalDiffeomorph p).comp _ _ ((capTube.isLocalDiffeomorph _).comp _ _
      (changeModel.isLocalDiffeomorph _))

def tube : FramedTube CappedManifold := by
  let f := embedTube
  let h : IsLocalDiffeomorph 𝓘(ℝ, TubeModel) (𝓡 4) ∞ f := isLocalDiffeomorph_embedTube
  have i : Injective f :=
    changeModel.injective.comp (capTube.isOpenEmbedding.injective.comp changeTubeModel.injective)
  let g := Function.invFun f
  have k : Function.LeftInverse g f := leftInverse_invFun i
  refine ⟨{
    toFun := f
    invFun := g
    source := univ
    target := range f
    open_source := isOpen_univ
    open_target := h.isOpen_range
    map_source' := fun x _ => mem_range_self _
    map_target' := fun x _ => mem_univ _
    left_inv' := fun x _ => k x
    right_inv' := fun x ⟨t, ht⟩ => ht ▸ congrArg f (k t)
    contMDiffOn_toFun := h.contMDiff.contMDiffOn
    contMDiffOn_invFun := ?_ }, subset_univ _⟩
  rintro _ ⟨x, rfl⟩
  apply ((h x).localInverse_contMDiffAt.congr_of_eventuallyEq _).contMDiffWithinAt
  filter_upwards [(h x).localInverse.open_source.mem_nhds (h x).localInverse_mem_source] with y l
  exact calc
    g y = g (f ((h x).localInverse y)) := congrArg g (h x|>.localInverse_right_inv l).symm
    _ = _ := k _

lemma tube_chart_apply (x : TorusTube) : tube.chart x = capTube.embedding (x.1, toPlane x.2) := rfl

lemma tube_total : tube.chart.source = (univ : Set TorusTube) := rfl

end Cap

end

end OAI.Geometry.ExoticSphere
