module

public import OAI.DifferentialTopology.Handles.CommonExterior.MoveBoundary

/-! Construct a topological disk filling inside the prescribed tower neighborhood, relative to the attaching circle. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.CommonExterior
open GeometricTopology.InvarianceOfDomain Point GeometricTopology.TorusSubdivision GeometricTopology.TorusSubdivision.InitialBand
open GeometricTopology.TorusEmbedding (TorusParametrization compactify isOpenEmbedding_compactify squareCoordinates)
open scoped GeometricTopology.TorusSubdivision GeometricTopology.InvarianceOfDomain.Point OnePoint

lemma straighten_collar (g:FramedCircle):∃ e:complexTwoSpace ≃ₜ complexTwoSpace, IsDiffeomorphism ⇑e ∧ SameBoundaryGerm (e ∘ g.chart) id:=by
 have p : EmbeddingOn circleInPlane univ := ⟨fun _ _ => (thickening_circleCollar _).immersionAt, inj_circleInPlane.injOn⟩
 have q : EmbeddingOn g.circle univ := p.join g.diffeoOn.embeddingOn (fun x _ => circleInPlane_attachingCircle x)
 have y : HomotopicOn g.circle circleInPlane univ univ := ⟨fun z => z.1 • circleInPlane z.2+(1-z.1) • g.circle z.2,
     Continuous.continuousOn (by fun_prop), mapsTo_univ .., by simp, by simp, by simp⟩
 obtain ⟨e, a, _, v⟩ := HomotopicOn.ambient_isotopy q p isCompact_univ localDim_complexTwoSpace
    (n := 1) size_unitCircle (by norm_num) isOpen_univ y
 let k := g.map a.diffeo
 obtain ⟨m, b, d⟩ := exists_plane_isomorphism_of_sign (detSign (differential k.chart (circleInPlane 1)))
 let M:= (1:ℂ→L[ℝ] ℂ).prodMap m

 have n : M.IsInvertible := (iso_one ℂ).prodMap b
 have h : IsDiffeomorphism ⇑M := ⟨fun x => LocalDiffeoAt.of_iso (SmoothAt.lin _ _) (by rw[differential_lin]; exact n), n.bijective⟩
 have l : HasNullFrameLoop M := (show FramedDisk M univ from ⟨fun _ _ => h.localDiffeoAt _, fun _ _ => trivial⟩).nullFrameLoop
 have j : EqOn k.chart M attachingCircle := by
    rintro _ ⟨x, rfl⟩
    exact (v.self_of_nhdsSet (mem_univ x)).trans (by simp [circleInPlane, M])
 have t : detSign (differential M (circleInPlane 1)) = detSign (differential k.chart (circleInPlane 1)) := by
    erw[differential_lin M, show M = (ContinuousLinearMap.prodMap 1 m) from rfl, detSign_prod (iso_one _) b, detSign_one, one_mul, d]
 obtain ⟨f, u,-, w⟩ := HasNullFrameLoop.ambientIsotopy_of_frame_condition (U := univ) k.diffeoOn (fun _ _ => h.localDiffeoAt _) k.nullFrameLoop l univ_mem j t.symm
 refine ⟨(e.trans f).trans h.toHomeomorph.symm,
    (a.diffeo.trans u.diffeo).trans ((show IsDiffeomorphism h.toHomeomorph from h).symm),
    w.mono fun x z => (congrArg h.toHomeomorph.symm z).trans (h.toHomeomorph.symm_apply_apply _)⟩

theorem fill_tower_disk : TowerDiskFilling := by
   intro x o j U k m h
   obtain ⟨e, w, c⟩ := straighten_collar x.attachingBoundary
   rw [←x.map_attachingBoundary w] at c
   have v : InwardBoundary (x.map w).attachingBoundary (e '' U) :=
       fun z a => (m _ a).mono fun y b => by
         rwa[x.map_attachingBoundary, comp_apply, e.injective.mem_set_image]
   obtain ⟨f, d, a⟩ := exists_filling_of_normalization c (o.admissible_image w) (Tower.hasLevels_map j w)
         (e.isOpenMap _ k) v (x.map_interiorSupport w ▸ image_mono h)
   have t := d.trans c.symm
   rw[x.map_attachingBoundary] at t
   refine ⟨f.trans e.symm, t.mono fun _ v => (congrArg e.symm v).trans (e.symm_apply_apply _), fun z i =>?_⟩
   change e.symm (diskMap f z) ∈ _
   exact (e.image_eq_preimage_symm U ▸ a i : diskMap f z ∈ e.symm ⁻¹' U)

end DifferentialTopology.Handles.CommonExterior

end

end

end OAI
