module

public import OAI.DifferentialTopology.Handles.TowerModel.Existence
public import OAI.DifferentialTopology.Handles.CommonExterior.LocateExterior
public import OAI.DifferentialTopology.Handles.SurfaceSpine.CompressSurface
public import OAI.GeometricTopology.TorusEmbedding.Assembly

/-! The standard attaching torus in the open exterior. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.CommonExterior
open GeometricTopology.InvarianceOfDomain Point GeometricTopology.TorusSubdivision GeometricTopology.TorusSubdivision.InitialBand
open GeometricTopology.TorusEmbedding (TorusParametrization compactify isOpenEmbedding_compactify squareCoordinates)
open scoped GeometricTopology.TorusSubdivision GeometricTopology.InvarianceOfDomain.Point OnePoint
open TowerModel
open GeometricTopology.TorusEmbedding (SupportedEmbedding)

def identityChart : TorusParametrization :=
    ⟨id, GeometricTopology.SmoothEmbedding.RegularEmbedding.id⟩
lemma matches_root {A : Set complexTwoSpace}
    (b : GeometricTopology.TorusEmbedding.SupportedEmbedding SupportsTower identityChart A) :
    b.attachingRegion.attachingMap = GeometricTopology.TorusSubdivision.InitialBand.standardAttachment := by
    open GeometricTopology.TorusEmbedding in
    funext x
    apply congrArg point
    exact Prod.ext (GeometricTopology.TorusEmbedding.squareHomeomorph.apply_symm_apply _) (GeometricTopology.TorusEmbedding.squareHomeomorph.apply_symm_apply _)
lemma subset_image_ball {A : Set complexTwoSpace}
    (b : GeometricTopology.TorusEmbedding.SupportedEmbedding SupportsTower identityChart A) :
     ∃ r : ℝ, 0<r ∧ b.attachingRegion.carrier ⊆ point '' ball 0 r := by
 obtain ⟨r, k, e⟩ := (b.isCompact.image squareCoordinates.continuous).isBounded.subset_ball_lt 0 0
 exact ⟨_, k, by rw[show b.attachingRegion.carrier = (point ∘ squareCoordinates) '' A from rfl, image_comp]; exact image_mono e⟩

def exteriorRegion (C : Set CompactifiedSpace) := (compactify ⁻¹' C)ᶜ \ innerRegion
lemma root_in_open_exterior {x : Tower} {U C} (z : CompactExterior x U C) :
    IsOpen (exteriorRegion C) ∧ CollarFits identityChart (exteriorRegion C) := by
 have o : IsOpen (compactify ⁻¹' C)ᶜ := (z.compact.isClosed.preimage isOpenEmbedding_compactify.continuous).isOpen_compl
 refine ⟨o.sdiff (compact_region ..).isClosed, eventually_nhdsSet_iff_forall.mpr fun y d =>?_⟩
 have v : y ∈ openAnnularBlock 0 3 2 := by rw [openAnnularBlock_iff]; have := collar_norms d; grind
 filter_upwards[o.eventually_mem (disjoint_left.mp z.exteriorControl d),
   (isOpen_region ..).eventually_mem v] with b e f
 change b ∈ (compactify ⁻¹' C)ᶜ\ closedAnnularBlock 1 3 2 ↔ _
 rw[Set.mem_sdiff, closedAnnularBlock_iff]
 rw[openAnnularBlock_iff] at f; grind

theorem transfer_from_compactification {x : Tower} {U} (v : x.Admissible)
    (g : x.HasLevels Tower.cappingPattern) (m : AgreesOnCollar identityChart x.attachingBoundary.chart)
    (w : AdmissibleNeighborhood x U) :
    ∃e:complexTwoSpace ≃ₜ complexTwoSpace,
      EqOn e id (closedAnnularBlock (5/4) (5/2) GeometricTopology.TorusSubdivision.innerRadius) ∧
      MapsTo (diskMap e) (ball 0 2) U ∧
      ∀z:complexTwoSpace, ‖z.1‖=2 → z.2=0→ ⇑e =ᶠ[𝓝 z] id:=by
 obtain ⟨C, h⟩ := exists_compactExterior w
 obtain ⟨o, l⟩ := root_in_open_exterior h
 obtain ⟨A, _, b, u⟩ := fits_near_skeleton v ⟨[], g⟩ m
    (show x.interiorSupport ⊆ exteriorRegion C from fun _ j => ⟨disjoint_left.mp h.disjoint (x.nostrict j), disjoint_left.mp w.disjoint j⟩)
    o l isOpen_univ (subset_univ _)
 obtain ⟨X, i, j⟩ := h.meetsBoundary
 have ash : Disjoint (interior b.attachingRegion.carrier) outerAnnulus := by
   rw[b.interior_region]
   exact disjoint_left.mpr (by
     rintro _ ⟨x, d, rfl⟩ t
     exact (u d).2 (annulus_subset_protected (mem_annulus_iff.mp t)))
 have d : Disjoint C (interior b.attachingRegion.carrier) := by
   rw[b.interior_region]
   exact disjoint_right.mpr (by
     rintro _ ⟨_, w, rfl⟩; exact (u w).1)
 have a : ProtectedRegion b.attachingRegion (compactify '' U) := ⟨⟨matches_root b, subset_image_ball b, ash⟩, isOpenEmbedding_compactify.isOpenMap _ w.openSet,
      fun y k => (h.exteriorModel _ k).elim (fun e =>.inr ⟨_, _, h.preconnected, e, i, j, h.boundarySubset ⟨i, j⟩, d, h.boundarySubset⟩) (.inl)⟩

 obtain ⟨e, s, t⟩ := exists_chart_fixing_reserved_set a ⟨_, _, b, rfl⟩
      (GeometricTopology.TorusEmbedding.InvariantCondition.refinable (GeometricTopology.TorusCompression.attachingRegion_condition (arbitraryDepth_of_compressionCriterion SurfaceSpine.compress_tower)))
 have F : EqOn e id (closedAnnularBlock (5/4) (5/2) GeometricTopology.TorusSubdivision.innerRadius) := by
   refine s.mono (fun z h => show compactify z ∈ ProtectedRegion.protectedSubset from ?_)
   rw[ProtectedRegion.protectedSubset, compactify, InitialBand.mem_strip, norm_fst_coordinates, norm_snd_coordinates]
   rw[closedAnnularBlock_iff] at h; tauto
 refine ⟨e, F,?_,?_⟩
 · intro x h
   rw[mem_ball_zero_iff] at h
   by_cases b :‖x‖ ≤ 3/2
   · exact t (show compactify (x, 0) ∈ Rect.closed _ _ by rw[compactify, Rect.mem_closed, norm_fst_coordinates, norm_snd_coordinates]; norm_num[b])
   push Not at b
   rw[diskMap, F (show (x, 0) ∈ _ from closedAnnularBlock_iff.mpr
      ⟨by simpa using show (5 : ℝ)/4 ≤‖x‖ by linarith,
       by simpa using show ‖x‖ ≤ (5 : ℝ)/2 by linarith,
       by norm_num[GeometricTopology.TorusSubdivision.innerRadius]⟩)]
   exact (w.modelOnAnnulus (x, 0) (closedAnnularBlock_iff.mpr
        ⟨by simpa using show 1 ≤‖x‖ by linarith, by simpa using show ‖x‖ ≤ 4 by linarith,
          by simp⟩)).mpr h
 intro z g o
 exact ((isOpen_region _ _ _).eventually_mem (show z ∈ openAnnularBlock (5/4) (5/2) GeometricTopology.TorusSubdivision.innerRadius by
      norm_num[g, o, GeometricTopology.TorusSubdivision.innerRadius])).mono fun _ d => F ((openAnnularBlock_sub ..) d)

end DifferentialTopology.Handles.CommonExterior

end

end

end OAI
