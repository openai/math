module

public import OAI.NumberTheory.Langlands.AG.SpacePatch
public import OAI.NumberTheory.Langlands.AG.QcqsScheme.Qcqs
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.T0

/-!
# Spectral topology on schemes
-/

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space Topology _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k}

variable (X)

public lemma pt_quasiSober [IsScheme X] : QuasiSober X.Pt := by
  let S := {U : Set X.Pt | IsOpen U ∧ QuasiSober U}
  have : ∀ U : S, QuasiSober U := fun U => U.property.2
  refine quasiSober_of_open_cover S (fun U => U.property.1)
    (top_unique fun x _ => ?_)
  obtain ⟨A, p, hp, hx, -⟩ :=
    IsScheme.exists_chart_subset isOpen_univ (Set.mem_univ x)
  have he := hp.point_isOpenEmbedding
  exact ⟨_, ⟨he.isOpen_range,
    he.isEmbedding.toHomeomorph.symm.isOpenEmbedding.quasiSober⟩, hx⟩

public lemma pt_prespectral [IsScheme X] : PrespectralSpace X.Pt where
  isTopologicalBasis := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.1) ?_
    intro x U hx ho
    obtain ⟨_, p, hp, hx, hU⟩ := IsScheme.exists_chart_subset ho hx
    have he := hp.point_isOpenEmbedding
    exact ⟨_, ⟨he.isOpen_range, isCompact_range he.continuous⟩, hx, hU⟩

variable {X}

lemma qc_open [IsScheme X] {U : Set X.Pt} (ho : IsOpen U) (hc : IsCompact U) :
    IsQuasiCompact (X.onSet U).space := by
  have := (openImm_onSet ho).scheme
  have : CompactSpace (X.onSet U).space.Pt := by
    constructor
    rwa [(openImm_onSet ho).pt.isEmbedding.isCompact_iff, Set.image_univ, range_ptMap_onSet]
  exact isQuasiCompact _

public lemma QuasiCompact.pt_preimage [IsScheme Y] {f : X ⟶ Y} (h : QuasiCompact f)
    (s : Set Y.Pt) (ho : IsOpen s) (hc : IsCompact s) :
    IsCompact (ptMap f ⁻¹' s) := by
  let g := (Y.onSet s).ι
  have := ((h.pb_snd g).isQuasiCompact (qc_open ho hc)).compact
  have he : Set.range (ptMap (pb.fst f g)) = ptMap f ⁻¹' s := by
    rw [(pb.isPullback f g).range_ptMap, range_ptMap_onSet]
  exact he ▸ isCompact_range (continuous_ptMap _)

public lemma QuasiSeparated.source_qc (h : QuasiSeparated (toPt Y)) (f : X ⟶ Y)
    (hx : IsQuasiCompact X) : QuasiCompact f :=
  QuasiCompact.of_comp (by
    rw [show f ≫ toPt Y = toPt X from Subsingleton.elim ..]
    exact (quasiCompact_toPt _).mpr hx) h

public lemma QuasiSeparated.pt_qs [IsScheme X] (h : QuasiSeparated (toPt X)) :
    QuasiSeparatedSpace X.Pt where
  inter_isCompact U V ho hc hv hk := by
    have hu := (h.source_qc (X.onSet U).ι (qc_open ho hc)).pt_preimage V hv hk
    simpa [Set.image_preimage_eq_inter_range, Set.inter_comm] using
      hu.image (continuous_ptMap (X.onSet U).ι)

public lemma pt_spectral (X : Space k) [QcqsScheme X] : SpectralSpace X.Pt where
  toQuasiSober := pt_quasiSober X
  toPrespectralSpace := pt_prespectral X
  toQuasiSeparatedSpace := QcqsScheme.quasiSeparated.pt_qs

public lemma PatchClosed.pt_image [QcqsScheme X] [QcqsScheme Y] {s : Set X.Pt}
    (hs : PatchClosed s) (f : X ⟶ Y) : PatchClosed (ptMap f '' s) := by
  have := pt_spectral X
  have := pt_spectral Y
  exact hs.image (continuous_ptMap f)
    (QcqsScheme.quasiSeparated.source_qc f (isQuasiCompact X)).pt_preimage

end OAI.NumberTheory.Langlands.AG
