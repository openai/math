module

public import OAI.DifferentialTopology.Handles.CommonExterior.Decompactify
public import OAI.DifferentialTopology.AvoidancePaths
public import OAI.DifferentialTopology.Handles.TowerModel.AttachingData

/-!
An exterior region disjoint from the tower with connected complement after compactification.
-/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.CommonExterior
open GeometricTopology.InvarianceOfDomain Point GeometricTopology.TorusSubdivision GeometricTopology.TorusSubdivision.InitialBand
open GeometricTopology.TorusEmbedding (TorusParametrization compactify isOpenEmbedding_compactify squareCoordinates ComplexPlanePair)
open scoped GeometricTopology.TorusSubdivision GeometricTopology.InvarianceOfDomain.Point OnePoint

lemma exists_compact_connected_enlargement {K U : Set CompactifiedSpace}
    (c : IsCompact K) (o : IsOpen U) (p : IsConnected U) (u : K ⊆ U) :
    ∃ M, IsCompact M ∧ IsPreconnected M ∧ K ⊆ M ∧ M ⊆ U := by
 obtain ⟨m, w⟩ := p.1
 obtain ⟨V, v, s, t, l⟩ := exists_open_between_and_isCompact_closure c o u
 have claim (x : K) :∃ S : Set CompactifiedSpace, IsCompact S ∧ IsPreconnected S ∧
     m ∈ S ∧ (x : CompactifiedSpace) ∈ interior S ∧ S ⊆ U := by
    obtain ⟨f, j⟩ := (o.isConnected_iff_isPathConnected.mp p).joinedIn m w _ (u x.prop)
    let C := connectedComponentIn V x.val
    have y : x.val ∈ C := mem_connectedComponentIn (s x.prop)
    refine ⟨range f ∪ closure C,
      (isCompact_range f.continuous).union isClosed_closure.isCompact,
      (isPreconnected_range f.continuous).union x.val ⟨1, f.target⟩
       (subset_closure y) isPreconnected_connectedComponentIn.closure,
      Or.inl ⟨0, f.source⟩,
      interior_maximal (subset_closure.trans subset_union_right) v.connectedComponentIn y,
      union_subset (range_subset_iff.mpr j)
       ((closure_mono (connectedComponentIn_subset ..)).trans t)⟩
 choose S b g h w' a using claim
 obtain ⟨l, z⟩ := c.elim_finite_subcover (interior ∘ S)
     (fun _ => isOpen_interior) (fun _ q => mem_iUnion.mpr ⟨⟨_, q⟩, w' _⟩)

 refine ⟨_, isCompact_iUnion (fun x : (l : Set K) => b x.val),
    isPreconnected_iUnion ⟨m, mem_iInter.mpr fun x => h x.val⟩ (fun x => g x.val),
    ?_, iUnion_subset fun x => a x.val⟩
 intro x v
 obtain ⟨y, j, k⟩ := mem_iUnion₂.mp (z v)
 exact mem_iUnion.mpr ⟨⟨y, j⟩, interior_subset k⟩

variable {L : Set ComplexPlanePair}
lemma connected_complement_of_dim_two (c : IsCompact L) (p : CountablyParametrized 2 L) :
   IsConnected (compactify '' L)ᶜ := by
 have u : DenseRange compactify := OnePoint.denseRange_coe.comp
    squareCoordinates.surjective.denseRange OnePoint.continuous_coe
 refine ⟨⟨∞, fun h => mem_range_iff.mp (image_subset_range _ _ h) rfl⟩,?_⟩
 have q := p.isPathConnected_complement (m := 4) (by intro x; rw[localDim_split, localDim_eq_finrank, localDim_eq_finrank]; simp) (by norm_num)
     isOpen_univ isConnected_univ
 replace q := (q.isConnected.image _ isOpenEmbedding_compactify.continuous.continuousOn).2
 rw [image_sdiff isOpenEmbedding_compactify.injective, image_univ] at q
 exact q.subset_closure (sdiff_subset_compl _ _)
    (by rw[sdiff_eq, inter_comm]; exact
       fun x m => (c.image isOpenEmbedding_compactify.continuous).isClosed.isOpen_compl.inter_closure ⟨m, u x⟩)

end DifferentialTopology.Handles.CommonExterior
end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.CommonExterior
open GeometricTopology.InvarianceOfDomain Point GeometricTopology.TorusSubdivision GeometricTopology.TorusSubdivision.InitialBand
open GeometricTopology.TorusEmbedding (TorusParametrization compactify isOpenEmbedding_compactify squareCoordinates)
open scoped GeometricTopology.TorusSubdivision GeometricTopology.InvarianceOfDomain.Point OnePoint

lemma parametrizable_support (x : Tower) : CountablyParametrized 2 x.support := by
 induction x with
 | terminal g => exact g.parametrizedDimension.mono (by decide)
 | @attach m r h i =>
   have b : CountablyParametrized 2 r.support := by
     by_cases w : m =.partiallyCapped
     · rw[r.support_eq_caps_union w]; exact r.surface.parametrizable_image.union
        (countablyParametrized_biUnion r.surface.sites.finite.countable fun p _ => (r.cap p).parametrizable_image)
     rw[r.support_of_single_sheet w]; exact r.surface.parametrizable_image
   exact b.union (countablyParametrized_iUnion i)

/-- Closed bands in the normalized coordinates, truncated at radius one. -/
def closedAnnularBlock (a b c : ℝ) : Set complexTwoSpace :=
   (closedBall (0 : ℂ) b \ ball 0 a) ×ˢ closedBall 0 c
lemma compact_region (a b c) : IsCompact (closedAnnularBlock a b c) :=
 ((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl).prod (isCompact_closedBall ..)
def openAnnularBlock (a b c : ℝ) : Set complexTwoSpace :=
   (ball (0 : ℂ) b\closedBall 0 a) ×ˢ ball 0 c
lemma isOpen_region (a b c) : IsOpen (openAnnularBlock a b c) :=
 (isOpen_ball.sdiff isClosed_closedBall).prod isOpen_ball

variable {z : complexTwoSpace}
@[simp] lemma closedAnnularBlock_iff {a b c} : z ∈ closedAnnularBlock a b c ↔
 a ≤‖z.1‖ ∧ ‖z.1‖ ≤ b ∧ ‖z.2‖ ≤ c := by
 simp only[closedAnnularBlock, mem_prod, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]; tauto
@[simp] lemma openAnnularBlock_iff {a b c} : z ∈ openAnnularBlock a b c ↔
 a<‖z.1‖ ∧ ‖z.1‖<b ∧ ‖z.2‖<c := by

 simp only[openAnnularBlock, mem_prod, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_le]; tauto
lemma openAnnularBlock_sub (a b c) : openAnnularBlock a b c ⊆ closedAnnularBlock a b c := fun _ i => by
 rw [closedAnnularBlock_iff]; exact ⟨(openAnnularBlock_iff.mp i).1.le, (openAnnularBlock_iff.mp i).2.1.le, (openAnnularBlock_iff.mp i).2.2.le⟩

@[simp] lemma norm_fst_coordinates :‖(squareCoordinates z).1‖= ‖z.1‖ := GeometricTopology.TorusEmbedding.norm_meter _
@[simp] lemma norm_snd_coordinates :‖(squareCoordinates z).2‖= ‖z.2‖ := GeometricTopology.TorusEmbedding.norm_meter _

lemma mem_annulus_iff : compactify z ∈ outerAnnulus ↔ z ∈ closedAnnularBlock 1 3 outerRadius := by
 rw [compactify, outerAnnulus, GeometricTopology.TorusSubdivision.InitialBand.mem_strip, closedAnnularBlock_iff, norm_fst_coordinates, norm_snd_coordinates]
 tauto
lemma mem_exterior_iff : compactify z ∈ exteriorSet ↔ 3 ≤‖z.1‖ ∨ outerRadius ≤‖z.2‖ := by
 rw [compactify, exteriorSet, mem_compl_iff, Rect.mem_openBox, norm_fst_coordinates, norm_snd_coordinates]
 grind

abbrev innerRegion := closedAnnularBlock 1 3 2
abbrev outerRegion := closedAnnularBlock 1 4 3
def exteriorShell := closedAnnularBlock 2 4 3 ∩ compactify ⁻¹' exteriorSet
lemma case_exteriorShell : IsCompact exteriorShell := (compact_region _ _ _).inter_right
    ((Rect.isOpen_box ..).isClosed_compl.preimage isOpenEmbedding_compactify.continuous)

def closedAnnulus (a b : ℝ) := {z : ℂ | a ≤‖z‖ ∧ ‖z‖ ≤ b}
lemma preconnected_wedge (a b) : IsPreconnected (closedAnnulus a b) :=
    preconnected_radial isPreconnected_Icc

lemma preconnected_shell : IsPreconnected exteriorShell := by
 rw [show exteriorShell = closedAnnulus 2 4 ×ˢ closedAnnulus outerRadius 3 ∪ closedAnnulus 3 4 ×ˢ closedAnnulus 0 3 by
     ext z
     simp only [exteriorShell, mem_inter_iff, mem_preimage, mem_exterior_iff, mem_union, closedAnnulus, mem_prod, mem_ofPred_eq, closedAnnularBlock_iff, norm_nonneg, true_and]
     grind]
 have h :‖(4 : ℂ)‖= 4 := by norm_num
 exact .union (4, 1) ⟨show _ ∧ _ from h ▸ ⟨by norm_num, le_rfl⟩, by norm_num[closedAnnulus, outerRadius]⟩
    ⟨show _ ∧ _ from h ▸ ⟨by norm_num, le_rfl⟩, by norm_num[closedAnnulus]⟩
    ((preconnected_wedge _ _).prod (preconnected_wedge _ _)) ((preconnected_wedge _ _).prod (preconnected_wedge _ _))
lemma outerPoint_mem_shell : (4, 0) ∈ exteriorShell := by norm_num [exteriorShell, mem_exterior_iff]
lemma boundaryPoint_mem_shell :
    (3, 0) ∈ exteriorShell := by norm_num [exteriorShell, mem_exterior_iff]

def outsideDisk (a : ℝ) := {z : ℂ | ‖z‖>a}
lemma connected_complement : IsConnected (innerRegionᶜ) := by
 refine ⟨⟨0, by norm_num[innerRegion]⟩,?_⟩

 rw[show innerRegionᶜ = (ball (0 : ℂ) 1 ×ˢ univ ∪ univ ×ˢ outsideDisk 2) ∪ outsideDisk 3 ×ˢ univ by
    ext p
    simp only[innerRegion, mem_compl_iff, closedAnnularBlock_iff, mem_union, mem_prod, mem_ball_zero_iff, outsideDisk, mem_ofPred,
       mem_univ, true_and, and_true]; grind]
 have u (a) : IsPreconnected (outsideDisk a) := preconnected_radial isPreconnected_Ioi
 have z :‖(4 : ℂ)‖= 4 := by norm_num
 exact .union (4, 4) (Or.inr ⟨trivial, by norm_num [outsideDisk, z]⟩) ⟨by norm_num [outsideDisk, z], trivial⟩
   (.union (0, 4) ⟨mem_ball_self zero_lt_one, trivial⟩
           ⟨trivial, by norm_num[outsideDisk, z]⟩
      (Metric.isPreconnected_ball.prod isPreconnected_univ)
      (isPreconnected_univ.prod (u _)))
   ((u _).prod isPreconnected_univ)

lemma connected_complement_union (x : Tower) :
   IsConnected (compactify '' (innerRegion ∪ x.support))ᶜ := by
 have u : DenseRange compactify := OnePoint.denseRange_coe.comp
    squareCoordinates.surjective.denseRange OnePoint.continuous_coe
 refine ⟨⟨∞, fun h => mem_range_iff.mp (image_subset_range _ _ h) rfl⟩,?_⟩
 have q := (parametrizable_support x).isPathConnected_complement (m := 4) localDim_complexTwoSpace (by norm_num)
     (compact_region 1 3 2).isClosed.isOpen_compl connected_complement
 rw[show innerRegionᶜ\x.support = (univ\(innerRegion ∪ x.support)) by simp [compl_union, sdiff_eq]] at q
 replace q := (q.isConnected.image _ isOpenEmbedding_compactify.continuous.continuousOn).2
 rw [image_sdiff isOpenEmbedding_compactify.injective, image_univ] at q
 exact q.subset_closure (sdiff_subset_compl _ _)
    (by rw[sdiff_eq, inter_comm]; exact
       fun z m => (((compact_region 1 3 2).union x.compact_support).image isOpenEmbedding_compactify.continuous).isClosed.isOpen_compl.inter_closure ⟨m, u z⟩)

variable {U : Set complexTwoSpace}
structure AdmissibleNeighborhood (x : Tower) (U : Set complexTwoSpace) : Prop where
 openSet : IsOpen U
 modelOnAnnulus :∀ z ∈ outerRegion, z ∈ U ↔ ‖z.1‖<2
 containsTower : x.support ⊆ U
 disjoint : Disjoint x.interiorSupport innerRegion
structure CompactExterior (x : Tower) (U : Set complexTwoSpace) (C : Set CompactifiedSpace) :
    Prop where
 compact : IsCompact C
 preconnected : IsPreconnected C
 boundarySubset : C ∩ outerAnnulus ⊆ exteriorSet
 meetsBoundary :∃ z ∈ C, z ∈ outerAnnulus
 exteriorModel :∀ z ∈ (compactify '' U)ᶜ,
   z ∈ C ∨ ∃ p, point p = z ∧ point p ∈ outerAnnulus ∧ 3/2<‖p.1‖
 disjoint : Disjoint x.support (compactify ⁻¹' C)

 exteriorControl : Disjoint TowerModel.collarFootprint (compactify ⁻¹' C)

lemma protected_subset : innerRegion ⊆ outerRegion := by intro x w; rw[closedAnnularBlock_iff] at w⊢; grind
lemma annulus_subset_protected :
    closedAnnularBlock 1 3 outerRadius ⊆ innerRegion := by intro x w; rw[closedAnnularBlock_iff] at w⊢; unfold outerRadius at w; grind
lemma collar_norms {z : complexTwoSpace} (m : z ∈ TowerModel.collarFootprint) :
    ‖z.1‖= 1 ∧ ‖z.2‖ ≤ 1 := ⟨mem_unitCircleSet.mp m.1, mem_closedBall_zero_iff.mp m.2⟩
lemma collar_subset_protected : TowerModel.collarFootprint ⊆ innerRegion := by
 intro x d; have := collar_norms d; rw[closedAnnularBlock_iff]; grind

lemma annulus_subset_range : outerAnnulus ⊆ range compactify := by
    rintro q h
    exact mem_range_iff.mpr (fun e => far_free (e ▸ h))

variable {x : Tower}
lemma exists_compactExterior (w : AdmissibleNeighborhood x U) :∃ C, CompactExterior x U C := by
 let Q := compactify '' (U ∪ openAnnularBlock 1 4 3)
 have o : IsOpen Q := isOpenEmbedding_compactify.isOpenMap _ (w.openSet.union (isOpen_region ..))
 have i : compactify (4, 0) ∉ Q := by
    rw[isOpenEmbedding_compactify.injective.mem_set_image, mem_union, w.modelOnAnnulus _ (show (4, 0) ∈ outerRegion by norm_num[outerRegion])]
    norm_num
 let T := compactify '' (innerRegion ∪ x.support)
 have t : IsOpen Tᶜ := (((compact_region 1 3 2).union x.compact_support).image isOpenEmbedding_compactify.continuous).isClosed.isOpen_compl
 have s : T ⊆ Q := by
   apply image_mono
   refine union_subset ?_ (w.containsTower.trans subset_union_left)
   intro z q

   rw[mem_union, w.modelOnAnnulus z (protected_subset q), openAnnularBlock_iff]
   rw[closedAnnularBlock_iff] at q; grind
 obtain ⟨M, k, p, r, b⟩ := exists_compact_connected_enlargement o.isClosed_compl.isCompact t (connected_complement_union x) (compl_subset_compl.mpr s)
 have h {y} : (compactify y ∈ M) → y ∉ innerRegion ∧ y ∉ x.support := fun a =>
   ⟨fun d => b a (mem_image_of_mem _ (Or.inl d)), fun d => b a (mem_image_of_mem _ (Or.inr d))⟩
 have j {z} (u : z ∈ exteriorShell) : 2 ≤‖z.1‖ := (closedAnnularBlock_iff.mp u.1).1

 refine ⟨_, ⟨k.union (case_exteriorShell.image isOpenEmbedding_compactify.continuous),
    .union (compactify (4, 0)) (r i) (mem_image_of_mem _ outerPoint_mem_shell) p
          (preconnected_shell.image _ isOpenEmbedding_compactify.continuous.continuousOn),
    ?_,
    ⟨_, Or.inr (mem_image_of_mem _ boundaryPoint_mem_shell), mem_annulus_iff.mpr (by norm_num[outerRadius] : (3, 0) ∈ closedAnnularBlock _ _ _)⟩,
    ?_,?_,?_⟩⟩

 · rintro q ⟨(u|⟨y, v, rfl⟩), n⟩
   · obtain ⟨_, rfl⟩ := annulus_subset_range n
     exact ((h u).1 (annulus_subset_protected (mem_annulus_iff.mp n))).elim
   exact v.2
 · intro z q
   by_cases l : z ∈ Q
   swap
   · exact Or.inl <| Or.inl <| r l
   obtain ⟨y, v, rfl⟩ := l
   rcases v with m|v
   · exact (q (mem_image_of_mem _ m)).elim
   have e : 2 ≤‖y.1‖ := le_of_not_gt <| fun a =>
     q (mem_image_of_mem _ ((w.modelOnAnnulus _ ((openAnnularBlock_sub _ _ _) v)).mpr a))

   by_cases f : compactify y ∈ exteriorSet
   · exact Or.inl (Or.inr (mem_image_of_mem _ ⟨closedAnnularBlock_iff.mpr ⟨e,
        (closedAnnularBlock_iff.mp ((openAnnularBlock_sub ..) v)).2⟩, f⟩))
   exact Or.inr ⟨_, rfl, mem_annulus_iff.mpr (by rw[closedAnnularBlock_iff]; rw[mem_exterior_iff] at f; grind),
         by rw[norm_fst_coordinates]; linarith⟩

 · refine disjoint_left.mpr ?_
   rintro y v (g|⟨y', e, r'⟩)
   · exact (h g).2 v
   obtain rfl := isOpenEmbedding_compactify.injective r'
   exact (j e).not_gt ((w.modelOnAnnulus _ (closedAnnularBlock_iff.mpr
     ⟨le_trans (by norm_num) (j e), (closedAnnularBlock_iff.mp e.1).2⟩)).mp (w.containsTower v))

 refine disjoint_left.mpr ?_
 rintro y v (g|⟨y', e, r'⟩)
 · exact (h g).1 (collar_subset_protected v)
 obtain rfl := isOpenEmbedding_compactify.injective r'
 linarith [(collar_norms v).1, j e]

end DifferentialTopology.Handles.CommonExterior

end

end

end OAI
