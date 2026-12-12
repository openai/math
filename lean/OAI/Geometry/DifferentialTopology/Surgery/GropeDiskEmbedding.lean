import OAI.Geometry.DifferentialTopology.Surgery.RadialSpines

/-!
Straighten and rescale the root collar of an embedded grope. An ambient homeomorphism agreeing with
the prescribed framing carries the open disk into the chosen neighborhood.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.InvarianceOfDomain OAI.Topology.InvarianceOfDomain.OnePointInversion
  DiskEmbedding.Replication DiskEmbedding.Replication.InitialCollar
open DiskEmbedding.HandleStages (AttachingChart sphereChart sphereChart_openEmbedding squareCoords Ambient)
open scoped DiskEmbedding.Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

lemma preconnected_annulus{D : Set ℝ} (d : IsPreconnected D) :
 IsPreconnected {x:ℂ|‖x‖∈D}:=by
 have q:{x:ℂ|‖x‖∈D}=(fun p:ℝ × ℂ=>p.1 • p.2) ''
   ((D∩Ici 0)×ˢsphere 0 1) := by
    refine Subset.antisymm ?_ ?_
    · intro x h
      by_cases e : x = 0
      · exact ⟨(‖x‖, 1), ⟨⟨h, norm_nonneg _⟩, by simp⟩, by simp[e]⟩
      exact ⟨(‖x‖,‖x‖⁻¹•x), ⟨⟨h, norm_nonneg _⟩, by
        simp[e]⟩,
        smul_inv_smul₀ (by positivity) _⟩
    rintro _ ⟨⟨u, v⟩, ⟨h, j⟩, rfl⟩
    rw [mem_ofPred_eq, norm_smul_of_nonneg h.2, mem_sphere_zero_iff_norm.mp j, mul_one]
    exact h.1
 rw[q]
 have : OrdConnected (D∩Ici 0) := d.ordConnected.inter inferInstance
 exact (this.isPreconnected.prod (isPreconnected_sphere (by simp) 0 1)).image _
     continuous_smul.continuousOn

def freeRegion := (Bidisk.closed (3/2) (1/2) ∪ AdmissibleOpen.fixedBand)ᶜ

lemma isOpen_exterior : IsOpen freeRegion :=
  ((Bidisk.compact _ _).union (compact_band ..)).isClosed.isOpen_compl

lemma preconnected_preimage : IsPreconnected (sphereChart ⁻¹' freeRegion) := by
 let W(r:ℝ):= {x:ℂ | ‖x‖>r}
 have v (r) : IsPreconnected (W r) := preconnected_annulus isPreconnected_Ioi
 have q : sphereChart ⁻¹' freeRegion =
      (W (5/2) ×ˢ univ ∪ univ ×ˢ W innerRadius) ∪ ball 0 (5/4) ×ˢ W (1/2) := by
   ext ⟨x, y⟩
   simp only [freeRegion, mem_preimage, mem_compl_iff, mem_union, sphereChart, Bidisk.mem_closed,
       AdmissibleOpen.fixedBand, mem_band,
      show (⇑squareCoords) = Prod.map ⇑DiskEmbedding.HandleStages.complexToSquare ⇑DiskEmbedding.HandleStages.complexToSquare from rfl, Prod.map_fst,
        Prod.map_snd,
      DiskEmbedding.HandleStages.norm_complexToSquare, mem_prod, mem_univ, true_and, and_true, W, mem_ofPred_eq,
      mem_ball_zero_iff]
   unfold innerRadius
   push Not
   grind -verbose [show (5 : ℝ)/4 ≤ 3/2 by norm_num]
 rw[q]

 have h:‖(3:ℂ)‖=3:=by norm_num
 have a:3∈W innerRadius:= show ‖(3:ℂ)‖>innerRadius by rw[h];norm_num[innerRadius]
 have b:3∈ W (5/2):=show ‖(3:ℂ)‖>5/2 by rw[h];norm_num
 have c:3∈ W (1/2):=show ‖(3:ℂ)‖>1/2 by rw[h];norm_num
 exact .union (0, 3) (Or.inr ⟨trivial, a⟩) ⟨mem_ball_self (by norm_num), c⟩
    (.union (3, 3) ⟨b, trivial⟩ ⟨trivial, a⟩
      ((v _).prod isPreconnected_univ) (isPreconnected_univ.prod (v _)))
    (Metric.isPreconnected_ball.prod (v _))

lemma join_freeRegion : IsPreconnected freeRegion := by
 have d : DenseRange sphereChart := OnePoint.denseRange_coe.comp
    squareCoords.surjective.denseRange OnePoint.continuous_coe
 have k := preconnected_preimage.image _ sphereChart_openEmbedding.continuous.continuousOn
 rw [image_preimage_eq_inter_range] at k
 exact k.subset_closure inter_subset_left
    ((subset_inter Subset.rfl (fun _ _ => d _)).trans isOpen_exterior.inter_closure)

lemma beltInclusion_freeRegion : (∞:ModelSphere) ∈ freeRegion := by
 rintro (h|h) <;> exact infty_notMem_image h

lemma exists_move_infinity (x : ModelSphere) (n : x ∈ freeRegion) :
    ∃f : ModelSphere≃ₜModelSphere, f ∞=x ∧
 EqOn ⇑f id freeRegionᶜ := by

 have r : freeRegion ⊆ range ((inversionHomeo ProductPlane) ∘point) := by
    intro y h
    have d:y≠point 0:= by rintro rfl; apply h;left;norm_num[Bidisk.mem_closed]
    have n : inversionHomeo ProductPlane y≠∞:= fun g => d ((map_map _).symm.trans
       ((congr_arg _ g).trans (map_infty ..)))
    obtain ⟨z, e⟩ := OnePoint.ne_infty_iff_exists.mp n
    exact ⟨_, (congr_arg _ e).trans (map_map _)⟩

 let g := inversionHomeo ProductPlane ∘point
 have i : IsOpenEmbedding g := (inversionHomeo _).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
 have w := isOpen_exterior.preimage i.continuous
 have c : IsPreconnected (g ⁻¹' freeRegion) :=
   i.toIsEmbedding.toIsInducing.isPreconnected_image.mp (by
     rw[image_preimage_eq_of_subset r]; exact join_freeRegion)

 obtain ⟨y, y'⟩ := r n
 obtain ⟨d, l, h⟩ := ambientIsotopic_point c (w.mem_nhdsSet.mpr Subset.rfl)
   (show 0 ∈ g ⁻¹' freeRegion from show inversionHomeo ProductPlane (point 0) ∈ freeRegion from map_zero (E := ProductPlane) ▸ beltInclusion_freeRegion)
   (show y ∈ g ⁻¹' freeRegion from show (inversionHomeo ProductPlane∘point) y ∈ freeRegion from y' ▸ n)
 let f := (inversionHomeo ProductPlane).trans (d.onePointCongr.trans (inversionHomeo ProductPlane))

 have s (z) : f (g z) = g (d z) := by
    unfold f g
    simp only[comp_apply, Homeomorph.trans_apply, OAI.Topology.InvarianceOfDomain.OnePointInversion.map_map]
    rfl
 refine ⟨f, ?_, ?_⟩
 · rw [←show g 0=∞ from map_zero, s, h];exact y'
 intro z m
 by_cases d' : inversionHomeo ProductPlane z=∞
 · change inversionHomeo _ (d.onePointCongr (inversionHomeo ProductPlane z)) = z
   exact (congr_arg _ (show d.onePointCongr _ = inversionHomeo ProductPlane z from by rw[d'];rfl)).trans (map_map z)

 obtain ⟨p, j⟩ := OnePoint.ne_infty_iff_exists.mp d'
 have e : g p = z := (congr_arg _ j).trans (map_map _)
 rw [←e, s, l.fixed_off p (show p ∉ g ⁻¹' freeRegion from show g p ∉ freeRegion from e ▸ m)]
 rfl

lemma range_iff{z : ModelSphere} : z ∈ range sphereChart ↔ z≠∞:=
 ⟨by rintro ⟨_,rfl⟩; exact OnePoint.coe_ne_infty _,
  fun m => let ⟨x, d⟩ := OnePoint.ne_infty_iff_exists.mp m
         ⟨squareCoords.symm x, (congr_arg point (squareCoords.apply_symm_apply x)).trans d⟩⟩

lemma exists_smooth_tube
    {f : FramedRegion→Prop}{H : FramedRegion}{U : Set DiskEmbedding.HandleStages.Ambient}
    (a : AdmissibleOpen H (sphereChart '' U))(c : f H)(q : AdmitsRefinement f) :
    ∃e : DiskEmbedding.HandleStages.Ambient≃ₜDiskEmbedding.HandleStages.Ambient, EqOn e id (sphereChart ⁻¹' AdmissibleOpen.fixedBand) ∧
       MapsTo e (sphereChart ⁻¹' Bidisk.closed (3/2) (1/2)) U := by
 obtain ⟨g, i, v⟩ := a.move_bidisk_into_open c q
 have w : g.symm ∞ ∈ freeRegion := by
    rintro (h|h)
    · have := v h
      rw[g.apply_symm_apply] at this
      exact range_iff.mp (image_subset_range _ _ this) rfl
    rw [show g.symm ∞=∞ from (i h).symm.trans (g.apply_symm_apply _)] at h
    exact infty_notMem_image h

 obtain ⟨d, u, F⟩ := exists_move_infinity _ w
 let j := d.trans g
 have n:j ∞=∞:=by simp [j,u]
 have E : j '' range sphereChart = range sphereChart := by
   simp only [show range sphereChart = {∞}ᶜ from Set.ext fun _ => range_iff, Homeomorph.image_compl,
       image_singleton, n]

 let t := sphereChart_openEmbedding.toIsEmbedding.toHomeomorph
 let e := t.trans (((j.image (range sphereChart)).trans (Homeomorph.setCongr E)).trans t.symm)
 have s (x) : sphereChart (e x) = j (sphereChart x) := congr_arg Subtype.val (t.apply_symm_apply _)

 refine ⟨e, fun x k => sphereChart_openEmbedding.injective ((s _).trans
    ((congr_arg g (F (show sphereChart x∈freeRegionᶜ by rw[freeRegion,compl_compl];exact Or.inr k))).trans (i k))),fun x k=>?_⟩
 have z := v k
 apply (sphereChart_openEmbedding.injective.mem_set_image (s := U)).mp
 rw[s, show ∀x, j x = g (d x) from fun _ => rfl, F
    (show sphereChart x∈freeRegionᶜ by rw [freeRegion,compl_compl];exact Or.inl k)]
 exact z

end

end OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

/-! Exterior of a compact neighborhood. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.InvarianceOfDomain OAI.Topology.InvarianceOfDomain.OnePointInversion
  DiskEmbedding.Replication DiskEmbedding.Replication.InitialCollar
open DiskEmbedding.HandleStages (AttachingChart sphereChart sphereChart_openEmbedding squareCoords Ambient)
open scoped DiskEmbedding.Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

lemma exists_compact_preconnected{K U : Set ModelSphere}
    (c : IsCompact K)(o : IsOpen U)(p : IsConnected U)(u : K ⊆ U) :
    ∃M, IsCompact M ∧ IsPreconnected M ∧ K ⊆ M ∧ M ⊆ U := by
 obtain ⟨m, w⟩ := p.1
 obtain ⟨V, v, s, t, l⟩ := exists_open_between_and_isCompact_closure c o u
 have claim(x : K) : ∃ S : Set ModelSphere, IsCompact S ∧ IsPreconnected S ∧
     m ∈ S ∧ (x : ModelSphere) ∈ interior S ∧ S ⊆ U := by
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

end

end OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

namespace OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.InvarianceOfDomain OAI.Topology.InvarianceOfDomain.OnePointInversion
  DiskEmbedding.Replication DiskEmbedding.Replication.InitialCollar
open DiskEmbedding.HandleStages (AttachingChart sphereChart sphereChart_openEmbedding squareCoords)
open scoped DiskEmbedding.Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

lemma dim_grope_le_two (x : Grope) : SmoothDimLE 2 x.support := by
 induction x with
 | leaf g=> exact g.dim_le.mono (by decide)
 | @attach m r h i=>
   have b : SmoothDimLE 2 r.support := by
     by_cases w : m=.capped
     · rw[r.support_of_capped w];exact r.surface.dim_le.union
        (smoothDimLE_biUnion r.surface.base.finite.countable fun p _ => (r.cap p).dim_le)
     rw[r.support_of_plain w];exact r.surface.dim_le
   exact b.union (smoothDimLE_iUnion i)

def closedBlock(a b c : ℝ) : Set ComplexPlanePair :=
   (closedBall (0 : ℂ) b \ ball 0 a) ×ˢ closedBall 0 c

lemma isCompact_annulus(a b c) : IsCompact (closedBlock a b c) :=
 ((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl).prod (isCompact_closedBall ..)

def openBlock(a b c : ℝ) : Set ComplexPlanePair :=
   (ball (0 : ℂ) b\closedBall 0 a) ×ˢ ball 0 c

lemma isOpen_gap(a b c) : IsOpen (openBlock a b c) :=
 (isOpen_ball.sdiff isClosed_closedBall).prod isOpen_ball

variable {z : ComplexPlanePair}

@[simp] lemma closedBlock_iff{a b c} : z ∈ closedBlock a b c ↔
 a ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ b ∧ ‖z.2‖ ≤ c := by
 simp only[closedBlock, mem_prod, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt];tauto

@[simp] lemma openBlock_iff{a b c} : z ∈ openBlock a b c ↔
 a < ‖z.1‖ ∧ ‖z.1‖ < b ∧ ‖z.2‖ < c := by

 simp only[openBlock, mem_prod, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_le];tauto

lemma openBlock_sub(a b c) : openBlock a b c ⊆ closedBlock a b c := fun _ i => by
 rw [closedBlock_iff];exact ⟨(openBlock_iff.mp i).1.le, (openBlock_iff.mp i).2.1.le, (openBlock_iff.mp i).2.2.le⟩

@[simp] lemma norm_fst : ‖(squareCoords z).1‖ = ‖z.1‖ := DiskEmbedding.HandleStages.norm_complexToSquare _

@[simp] lemma norm_snd : ‖(squareCoords z).2‖ = ‖z.2‖ := DiskEmbedding.HandleStages.norm_complexToSquare _

lemma mem_collar_iff :
    sphereChart z ∈ InitialCollar.attachingCollar ↔ z ∈ closedBlock 1 3 outerRadius := by
 rw [sphereChart, InitialCollar.attachingCollar, mem_band, closedBlock_iff, norm_fst, norm_snd]
 tauto

lemma mem_outerRegion_iff : sphereChart z ∈ exterior ↔ 3 ≤ ‖z.1‖ ∨ outerRadius ≤ ‖z.2‖ := by
 rw [sphereChart, exterior, mem_compl_iff, Bidisk.mem_open, norm_fst, norm_snd]
 grind

abbrev innerBlock := closedBlock 1 3 2

abbrev outerBlock := closedBlock 1 4 3

def shell := closedBlock 2 4 3 ∩ sphereChart ⁻¹' exterior

lemma case_coreExterior : IsCompact shell := (isCompact_annulus _ _ _).inter_right
    ((Bidisk.isOpen_openSet ..).isClosed_compl.preimage sphereChart_openEmbedding.continuous)

def annulus(a b:ℝ):= {z:ℂ | a≤‖z‖ ∧ ‖z‖≤b}

lemma preconnected_radialRegion(a b) : IsPreconnected (annulus a b) :=
  preconnected_annulus isPreconnected_Icc

lemma preconnected_shell : IsPreconnected shell := by
 rw [show shell = annulus 2 4 ×ˢ annulus outerRadius 3 ∪ annulus 3 4 ×ˢ annulus 0 3 by
     ext z
     simp only [shell, mem_inter_iff, mem_preimage, mem_outerRegion_iff, mem_union, annulus,
         mem_prod, mem_ofPred_eq, closedBlock_iff, norm_nonneg, true_and]
     grind]
 have h:‖(4:ℂ)‖=4:=by norm_num
 exact .union (4, 1) ⟨show _ ∧ _ from h ▸ ⟨by norm_num, le_rfl⟩, by norm_num[annulus, outerRadius]⟩
    ⟨show _ ∧ _ from h ▸ ⟨by norm_num, le_rfl⟩, by norm_num[annulus]⟩
    ((preconnected_radialRegion _ _).prod (preconnected_radialRegion _ _)) ((preconnected_radialRegion _ _).prod (preconnected_radialRegion _ _))

lemma four_mem : (4, 0) ∈ shell := by norm_num [shell, mem_outerRegion_iff]

lemma three_mem : (3, 0) ∈ shell := by norm_num [shell, mem_outerRegion_iff]

def upper(a:ℝ):={z:ℂ | ‖z‖>a}

lemma connected_compl : IsConnected (innerBlockᶜ) := by
 refine ⟨⟨0, by norm_num[innerBlock]⟩, ?_⟩

 rw[show innerBlockᶜ = (ball (0 : ℂ) 1 ×ˢ univ ∪ univ ×ˢ upper 2) ∪ upper 3 ×ˢ univ by
    ext p
    simp only[innerBlock, mem_compl_iff, closedBlock_iff, mem_union, mem_prod, mem_ball_zero_iff,
        upper, mem_ofPred,
       mem_univ, true_and, and_true];grind]
 have u(a) : IsPreconnected (upper a) := preconnected_annulus isPreconnected_Ioi
 have z:‖(4:ℂ)‖=4:=by norm_num
 exact .union (4, 4) (Or.inr ⟨trivial, by norm_num [upper, z]⟩) ⟨by norm_num [upper, z], trivial⟩
   (.union (0, 4) ⟨mem_ball_self zero_lt_one, trivial⟩
           ⟨trivial, by norm_num[upper, z]⟩
      (Metric.isPreconnected_ball.prod isPreconnected_univ)
      (isPreconnected_univ.prod (u _)))
   ((u _).prod isPreconnected_univ)

lemma connected_compl_grope(x : Grope) :
   IsConnected (sphereChart '' (innerBlock∪x.support))ᶜ := by
 have u : DenseRange sphereChart := OnePoint.denseRange_coe.comp
    squareCoords.surjective.denseRange OnePoint.continuous_coe
 refine ⟨⟨∞, fun h => range_iff.mp (image_subset_range _ _ h) rfl⟩, ?_⟩
 have q :=
   (dim_grope_le_two x).isPathConnected_diff (m := 4) complexPlanePair_localDim (by norm_num)
     (isCompact_annulus 1 3 2).isClosed.isOpen_compl connected_compl
 rw[show innerBlockᶜ\x.support = (univ\(innerBlock∪x.support)) by simp [compl_union, sdiff_eq]] at q
 replace q := (q.isConnected.image _ sphereChart_openEmbedding.continuous.continuousOn).2
 rw [image_sdiff sphereChart_openEmbedding.injective, image_univ] at q
 exact q.subset_closure (sdiff_subset_compl _ _)
    (by rw[sdiff_eq,inter_comm];exact
       fun z m => (((isCompact_annulus 1 3 2).union x.isCompact_support).image sphereChart_openEmbedding.continuous).isClosed.isOpen_compl.inter_closure ⟨m, u z⟩)

variable {U : Set ComplexPlanePair}

structure RootNeighborhood(x : Grope) (U : Set ComplexPlanePair) : Prop where
 isOpen : IsOpen U
 mem_iff : ∀z ∈ outerBlock, z ∈ U ↔ ‖z.1‖ < 2
 contains : x.support ⊆ U
 avoids : Disjoint x.offRoot innerBlock

structure ExteriorBarrier(x : Grope) (U : Set ComplexPlanePair) (C : Set ModelSphere) : Prop where
 compact : IsCompact C
 preconnected : IsPreconnected C
 meets_outer : C∩InitialCollar.attachingCollar ⊆ exterior
 meets_collar : ∃z ∈ C, z ∈ InitialCollar.attachingCollar
 covers_complement : ∀z ∈ (sphereChart '' U)ᶜ,
   z ∈ C ∨ ∃p, point p = z ∧ point p ∈ InitialCollar.attachingCollar ∧ 3/2 < ‖p.1‖
 avoids_grope : Disjoint x.support (sphereChart ⁻¹' C)

 admissible : Disjoint GropeThickening.fullCollar (sphereChart ⁻¹' C)

lemma subset_tube : innerBlock ⊆ outerBlock := by intro x w; rw[closedBlock_iff] at w⊢;grind

lemma annulus_subset_block : closedBlock 1 3 outerRadius ⊆ innerBlock := by
  intro x w; rw[closedBlock_iff] at w⊢;unfold outerRadius at w;grind

lemma norm_bounds_torus {z : ComplexPlanePair} (m : z ∈ GropeThickening.fullCollar) :
    ‖z.1‖ = 1 ∧ ‖z.2‖ ≤ 1 := ⟨mem_unitCircleSet.mp m.1, mem_closedBall_zero_iff.mp m.2⟩

lemma rootCircle_P : GropeThickening.fullCollar ⊆ innerBlock := by
 intro x d;have := norm_bounds_torus d;rw[closedBlock_iff];grind

lemma subset_range_chart : InitialCollar.attachingCollar ⊆ range sphereChart := by
    rintro q h
    exact range_iff.mpr (fun e => infty_notMem_image (e ▸ h))

variable {x : Grope}

lemma exists_compactExterior (w : RootNeighborhood x U) : ∃C, ExteriorBarrier x U C := by
 let Q := sphereChart '' (U∪openBlock 1 4 3)
 have o : IsOpen Q := sphereChart_openEmbedding.isOpenMap _ (w.isOpen.union (isOpen_gap ..))
 have i : sphereChart (4, 0) ∉ Q := by
    rw[sphereChart_openEmbedding.injective.mem_set_image, mem_union,
        w.mem_iff _ (show (4, 0) ∈ outerBlock by norm_num[outerBlock])]
    norm_num
 let T := sphereChart '' (innerBlock∪x.support)
 have t : IsOpen Tᶜ :=
   (((isCompact_annulus 1 3 2).union x.isCompact_support).image
       sphereChart_openEmbedding.continuous).isClosed.isOpen_compl
 have s : T ⊆ Q := by
   apply image_mono
   refine union_subset ?_ (w.contains.trans subset_union_left)
   intro z q

   rw[mem_union, w.mem_iff z (subset_tube q), openBlock_iff]
   rw[closedBlock_iff] at q;grind
 obtain ⟨M, k, p, r, b⟩ :=
   exists_compact_preconnected o.isClosed_compl.isCompact t (connected_compl_grope x)
     (compl_subset_compl.mpr s)
 have h{y} : (sphereChart y ∈ M) → y ∉ innerBlock ∧ y ∉ x.support := fun a =>
   ⟨fun d => b a (mem_image_of_mem _ (Or.inl d)), fun d => b a (mem_image_of_mem _ (Or.inr d))⟩
 have j{z}(u : z ∈ shell) : 2 ≤ ‖z.1‖ := (closedBlock_iff.mp u.1).1

 refine ⟨_, ⟨k.union (case_coreExterior.image sphereChart_openEmbedding.continuous),
    .union (sphereChart (4, 0)) (r i) (mem_image_of_mem _ four_mem) p
          (preconnected_shell.image _ sphereChart_openEmbedding.continuous.continuousOn),
    ?_,
    ⟨_, Or.inr (mem_image_of_mem _ three_mem), mem_collar_iff.mpr (by norm_num[outerRadius] : (3, 0) ∈ closedBlock _ _ _)⟩,
    ?_, ?_, ?_⟩⟩

 · rintro q ⟨(u|⟨y,v,rfl⟩),n⟩
   · obtain ⟨_, rfl⟩ := subset_range_chart n
     exact ((h u).1 (annulus_subset_block (mem_collar_iff.mp n))).elim
   exact v.2
 · intro z q
   by_cases l : z ∈ Q
   swap
   · exact Or.inl <| Or.inl <| r l
   obtain ⟨y, v, rfl⟩ := l
   rcases v with m|v
   · exact (q (mem_image_of_mem _ m)).elim
   have e :2≤‖y.1‖:=le_of_not_gt <| fun a=>
     q (mem_image_of_mem _ ((w.mem_iff _ ((openBlock_sub _ _ _) v)).mpr a))

   by_cases f : sphereChart y ∈ exterior
   · exact Or.inl (Or.inr (mem_image_of_mem _ ⟨closedBlock_iff.mpr ⟨e,
        (closedBlock_iff.mp ((openBlock_sub ..) v)).2⟩, f⟩))
   exact Or.inr ⟨_, rfl, mem_collar_iff.mpr (by rw[closedBlock_iff];rw[mem_outerRegion_iff] at f;grind),
         by rw[norm_fst];linarith⟩

 · refine disjoint_left.mpr ?_
   rintro y v (g|⟨y',e,r'⟩)
   · exact (h g).2 v
   obtain rfl := sphereChart_openEmbedding.injective r'
   exact (j e).not_gt ((w.mem_iff _ (closedBlock_iff.mpr
     ⟨le_trans (by norm_num) (j e),(closedBlock_iff.mp e.1).2⟩)).mp (w.contains v))

 refine disjoint_left.mpr ?_
 rintro y v (g|⟨y',e,r'⟩)
 · exact (h g).1 (rootCircle_P v)
 obtain rfl := sphereChart_openEmbedding.injective r'
 linarith [(norm_bounds_torus v).1, j e]

end

end OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

namespace OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.InvarianceOfDomain OAI.Topology.InvarianceOfDomain.OnePointInversion
  DiskEmbedding.Replication DiskEmbedding.Replication.InitialCollar
open DiskEmbedding.HandleStages (AttachingChart sphereChart sphereChart_openEmbedding squareCoords)
open scoped DiskEmbedding.Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint
open GropeThickening
open DiskEmbedding.HandleStages (CompactStage)

def standardCollar : AttachingChart := ⟨id, Manifold.LocalDiffeomorphism.RegularEmbeddingOn.id⟩

lemma chart_eq {A : Set ComplexPlanePair} (b : CompactStage AdmitsGrope standardCollar A) :
    b.framedRegion.attachingMap = InitialCollar.attachingMap := by
    open DiskEmbedding.HandleStages in
    funext x
    apply congrArg point
    exact Prod.ext (complexToSquare.apply_symm_apply _) (complexToSquare.apply_symm_apply _)

lemma exists_local_thickening {A : Set ComplexPlanePair}
    (b : CompactStage AdmitsGrope standardCollar A) :
     ∃ r : ℝ, 0 < r ∧ b.framedRegion.carrier ⊆ point '' ball 0 r := by
 obtain ⟨r, k, e⟩ := (b.compact.image squareCoords.continuous).isBounded.subset_ball_lt 0 0
 exact ⟨_, k, by rw[show b.framedRegion.carrier = (point∘squareCoords) '' A from rfl, image_comp]; exact image_mono e⟩

def exterior(C : Set ModelSphere) := (sphereChart ⁻¹' C)ᶜ \ innerBlock

lemma exists_filledNeighborhood {x : Grope} {U C} (z : ExteriorBarrier x U C) :
    IsOpen (CommonExterior.exterior C) ∧ FillsCollar standardCollar
      (CommonExterior.exterior C) := by
 have o : IsOpen (sphereChart ⁻¹' C)ᶜ :=
   (z.compact.isClosed.preimage sphereChart_openEmbedding.continuous).isOpen_compl
 refine ⟨o.sdiff (isCompact_annulus ..).isClosed, eventually_nhdsSet_iff_forall.mpr fun y d => ?_⟩
 have v:y∈openBlock 0 3 2:=by rw [openBlock_iff];have:=norm_bounds_torus d;grind
 filter_upwards[o.eventually_mem (disjoint_left.mp z.admissible d),
   (isOpen_gap ..).eventually_mem v] with b e f
 change b ∈ (sphereChart ⁻¹' C)ᶜ\ closedBlock 1 3 2 ↔ _
 rw[Set.mem_sdiff, closedBlock_iff]
 rw[openBlock_iff] at f; grind

theorem fixed_near_circle {x : Grope} {U} (v : x.Embedded) (g : x.HasStages Grope.standardStages)
    (m : MatchesScale standardCollar x.root.chart)
    (w : RootNeighborhood x U) :
    ∃e : ComplexPlanePair≃ₜComplexPlanePair,
      EqOn e id (closedBlock (5/4) (5/2) innerRadius) ∧
      MapsTo (coreDisk e) (ball 0 2) U ∧
      ∀z : ComplexPlanePair, ‖z.1‖ = 2 → z.2 = 0→ ⇑e =ᶠ[𝓝 z] id := by
 obtain ⟨C, h⟩ := exists_compactExterior w
 obtain ⟨o, l⟩ := exists_filledNeighborhood h
 obtain ⟨A, _, b, u⟩ := exists_protected_region v ⟨[], g⟩ m
    (show x.offRoot ⊆ CommonExterior.exterior C from fun _ j => ⟨disjoint_left.mp h.avoids_grope (x.offRoot_subset j), disjoint_left.mp w.avoids j⟩)
    o l isOpen_univ (subset_univ _)
 obtain ⟨X, i, j⟩ := h.meets_collar
 have ash : Disjoint (interior b.framedRegion.carrier) InitialCollar.attachingCollar := by
   rw[b.interior_eq]
   exact disjoint_left.mpr (by
     rintro _ ⟨x, d, rfl⟩ t
     exact (u d).2 (annulus_subset_block (mem_collar_iff.mp t)))
 have d : Disjoint C (interior b.framedRegion.carrier) := by
   rw[b.interior_eq]
   exact disjoint_right.mpr (by
     rintro _ ⟨_, w, rfl⟩; exact (u w).1)
 have a : AdmissibleOpen b.framedRegion (sphereChart '' U) :=
   ⟨⟨chart_eq b, exists_local_thickening b, ash⟩, sphereChart_openEmbedding.isOpenMap _ w.isOpen,
      fun y k => (h.covers_complement _ k).elim (fun e => .inr ⟨_, _, h.preconnected, e, i, j, h.meets_outer ⟨i, j⟩, d, h.meets_outer⟩) (.inl)⟩

 obtain ⟨e, s, t⟩ := exists_smooth_tube a ⟨_, _, b, rfl⟩
      (DiskEmbedding.HandleStages.StageCondition.admitsRefinement (DiskEmbedding.TowerReduction.replicates_of_hasArbitraryHeight (ready_of_spineExistence GraphNeighborhood.grope_spine_exists)))
 have F : EqOn e id (closedBlock (5/4) (5/2) innerRadius) := by
   refine s.mono (fun z h => show sphereChart z ∈ AdmissibleOpen.fixedBand from ?_)
   rw[AdmissibleOpen.fixedBand, sphereChart, InitialCollar.mem_band, norm_fst, norm_snd]
   rw[closedBlock_iff] at h;tauto
 refine ⟨e, F, ?_, ?_⟩
 · intro x h
   rw[mem_ball_zero_iff] at h
   by_cases b : ‖x‖ ≤ 3/2
   · exact t (show sphereChart (x, 0) ∈ Bidisk.closed _ _ by rw[sphereChart, Bidisk.mem_closed, norm_fst, norm_snd];norm_num[b])
   push Not at b
   rw[coreDisk, F (show (x, 0) ∈ _ from closedBlock_iff.mpr
      ⟨by simpa using show (5:ℝ)/4≤‖x‖ by linarith,
       by simpa using show ‖x‖≤(5:ℝ)/2 by linarith,
       by norm_num[innerRadius]⟩)]
   exact (w.mem_iff (x, 0) (closedBlock_iff.mpr
        ⟨by simpa using show 1≤‖x‖ by linarith,by simpa using show ‖x‖≤4 by linarith,
          by simp⟩)).mpr h
 intro z g o
 exact ((isOpen_gap _ _ _).eventually_mem (show z ∈ openBlock (5/4) (5/2) innerRadius by
      norm_num[g, o, innerRadius])).mono fun _ d => F ((openBlock_sub ..) d)

end

end OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

namespace OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.InvarianceOfDomain OAI.Topology.InvarianceOfDomain.OnePointInversion
  DiskEmbedding.Replication DiskEmbedding.Replication.InitialCollar
open DiskEmbedding.HandleStages (AttachingChart sphereChart sphereChart_openEmbedding squareCoords)
open scoped DiskEmbedding.Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint
open GropeThickening

variable {r d : ℝ}

structure RadiusChange (r d : ℝ) where
 homeo : ℝ≃ₜℝ
 increasing : ∀p, IncreasingAt homeo p
 near_zero:⇑homeo =ᶠ[𝓝 0] (fun s => r⁻¹*s)
 near_radius : ⇑homeo =ᶠ[𝓝 r] (fun s => r⁻¹*s)
 pos : 0 < r
 map_one : homeo 1 = 2
 map_outer : homeo (1+d) = 4

lemma exists_radial (p : 0 < r) (q : r < 1) (u : 0 < d) :
    Nonempty (RadiusChange r d) := by

 obtain ⟨a, b, e⟩ := ambientIsotopic_point isPreconnected_Ioi
   ((isOpen_Ioi (a := (1 : ℝ))).mem_nhdsSet.mpr Subset.rfl)
   (mem_Ioi.mpr (one_lt_inv₀ p |>.mpr q))
   (mem_Ioi.mpr (show (1 : ℝ) < 2 by norm_num))
 obtain ⟨c, m, h⟩ := ambientIsotopic_point isPreconnected_Ioi
   ((isOpen_Ioi (a := (2 : ℝ))).mem_nhdsSet.mpr Subset.rfl)
   (show a (r⁻¹*(1+d)) ∈ Ioi (2 : ℝ) from mem_Ioi.mpr (by
      rw[←e];apply b.increasing; nlinarith[inv_pos.mpr p]))
   (mem_Ioi.mpr (show (2 : ℝ) < 4 by norm_num))
 let g := a.trans c
 have l : AmbientIsotopic g (Ioi 1) := b.trans (m.weaken (Ioi_subset_Ioi (by norm_num)))

 let k : ℝ≃ₜℝ := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ)
    (Units.mk0 r⁻¹ (inv_ne_zero p.ne'))).toHomeomorph
 have j(x)(v : k x ≤ 1):⇑(k.trans g)=ᶠ[𝓝 x] k :=
    (l.germ.filter_mono <| nhds_le_nhdsSet (show k x∈(Ioi (1:ℝ))ᶜ from not_lt.mpr v)).comp_tendsto
        (k.continuous.tendsto x)

 exact ⟨{
    homeo := k.trans g
    increasing := fun x => (IncreasingAt.scale (inv_pos.mpr p) x).compWith (l.increasingAt _)
    near_zero := j 0 (by exact show r⁻¹*0 ≤ 1 by simp)
    near_radius := j r (by exact show r⁻¹*r ≤ 1 by simp[p.ne'])
    pos := p
    map_one := by
      change c (a (r⁻¹*1)) = 2
      rw[mul_one, e, m.fixed_off _ (by simp)]
    map_outer := h}⟩

def normalScale (d : ℝ) := 3*d⁻¹

lemma lift_pos(u : 0 < d) : 0 < normalScale d := by unfold normalScale; positivity

namespace RadiusChange
variable (f : RadiusChange r d)

lemma radialProfile : RadialProfile f.homeo r⁻¹ :=
  ⟨inv_pos.mpr f.pos, f.near_zero, fun _ _ => f.increasing _⟩

lemma start : f.homeo 0 = 0 := f.radialProfile.zero

lemma map_radius : f.homeo r = 1 := f.near_radius.eq_of_nhds.trans (inv_mul_cancel₀ f.pos.ne')

lemma mono : StrictMono f.homeo := IncreasingAt.increasing f.increasing

lemma nonneg{z} (a : 0 ≤ z) : 0 ≤ f.homeo z := f.start.ge.trans (f.mono.monotone a)

include f in
lemma width_pos : 0 < d := sub_pos.mp (show 0 < d-0 from by
  have:=f.mono.lt_iff_lt.mp (show f.homeo 1<f.homeo (1+d) by norm_num[f.map_one,f.map_outer]);linarith)

lemma smooth :
    IsDiffeomorphism (Prod.map (radialExtension f.homeo) (normalScale d • ·) : ChartMap) := by
 refine IsDiffeomorphism.prodMap (f.radialProfile.isDiffeomorphism fun p u => ⟨_,
       (f.mono.le_iff_le.mp (show f.homeo 0 ≤ f.homeo (f.homeo.symm p) by
        rw[f.start, f.homeo.apply_symm_apply];exact u)),
      (f.homeo.apply_symm_apply p).ge⟩)
      (⟨fun z => show RegularAt ⇑(normalScale d • (1 : ℂ→L[ℝ] ℂ)) z from RegularAt.of_invertible (SmoothAt.lin (normalScale d • (1 : ℂ→L[ℝ] ℂ)) z) (by rw[ambientDeriv_lin]; exact invertible_smul (invertible_one _) (lift_pos f.width_pos).ne'),
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
         (Units.mk0 _ (lift_pos f.width_pos).ne')).bijective⟩)

def homeomorph := f.smooth.homeomorph

lemma isDiffeomorphism : IsDiffeomorphism f.homeomorph := f.smooth

variable {z : ComplexPlanePair}

lemma norm_fst : ‖(f.homeomorph z).1‖ = f.homeo ‖z.1‖ :=
  norm_radialExtension f.start (f.nonneg (norm_nonneg _))

lemma preserves_plane(h : z.2 = 0) : (f.homeomorph z).2 = 0 :=
  (congrArg (normalScale d • ·) h).trans (smul_zero _)

lemma width : ‖(f.homeomorph z).2‖ ≤ 3 ↔ ‖z.2‖ ≤ d := by
 change ‖normalScale d • z.2‖ ≤ _ ↔ _
 rw[norm_smul_of_nonneg (lift_pos f.width_pos).le, normalScale, mul_assoc]
 nth_rw 2 [←mul_one (3 : ℝ)]
 rw [mul_le_mul_iff_right₀ (show 0 < (3 : ℝ) by norm_num), inv_mul_le_iff₀ f.width_pos, mul_one]

lemma top_test : ‖(f.homeomorph z).1‖ < 2 ↔ ‖z.1‖ < 1 := by
  rw[RadiusChange.norm_fst, ←f.map_one, f.mono.lt_iff_lt]

lemma mem_tube_iff : f.homeomorph z ∈ outerBlock ↔ z ∈ closedBlock r (1+d) d := by
 rw[closedBlock_iff, closedBlock_iff, RadiusChange.norm_fst, width]
 constructor
 · rintro ⟨u, w, e⟩;rw [←f.map_radius] at u;rw[←f.map_outer] at w
   exact ⟨f.mono.le_iff_le.mp u, f.mono.le_iff_le.mp w, e⟩
 rintro ⟨u, w, e⟩
 exact ⟨f.map_radius.ge.trans (f.mono.monotone u),
       (f.mono.monotone w).trans f.map_outer.le, e⟩

lemma fit : MatchesScale standardCollar (f.homeomorph ∘ scaleBase r) := by
 have h : ∀ᶠx in 𝓝 r, f.homeo x = r⁻¹*x := f.near_radius
 refine ⟨(normalScale d)⁻¹, inv_pos.mpr (lift_pos f.width_pos),
     eventually_nhdsSet_iff_forall.mpr fun a v => ?_⟩
 have e : ‖(scaleBase r a).1‖ = r := by
     rw[scaleBase_eq, norm_smul_of_nonneg f.pos.le, (rootCircle_iff.mp v).1, mul_one]
 filter_upwards [(continuous_norm.comp
     (continuous_fst.comp (scaleBase r).continuous)).tendsto a
       (show ∀ᶠx in 𝓝 ‖(scaleBase r a).1‖,f.homeo x=r⁻¹*x from by rwa[e])] with z w
 rw[comp_apply, comp_apply]
 change z = (radialExtension _ (r•z.1), normalScale d • (normalScale d)⁻¹ • z.2)
 exact Prod.ext
   ((radialExtension_eq_smul (show f.homeo ‖r • z.1‖ = _ from w)).trans (inv_smul_smul₀ f.pos.ne' _)).symm
   (smul_inv_smul₀ (lift_pos f.width_pos).ne' _).symm

end RadiusChange

end

end OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

namespace OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.InvarianceOfDomain OAI.Topology.InvarianceOfDomain.OnePointInversion
  DiskEmbedding.Replication DiskEmbedding.Replication.InitialCollar
open DiskEmbedding.HandleStages (AttachingChart sphereChart sphereChart_openEmbedding squareCoords)
open scoped DiskEmbedding.Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint
open GropeThickening

lemma exists_uniform_width {Q : ComplexPlanePair→Prop} (h : ∀ᶠx in 𝓝ˢ rootCircle, Q x) :
    ∃d : ℝ, 0 < d ∧ ∀x ∈ closedBlock (1-d) (1+d) d, Q x := by
 obtain ⟨V, o, m, p⟩ := mem_nhdsSet_iff_exists.mp h
 obtain ⟨d, l, e⟩ := isCompact_rootCircle.exists_cthickening_subset_open o m
 refine ⟨_, l, fun x v => p (e (mem_cthickening_of_dist_le _ _ _ _
         (rootParam_rootCircle (direction x.1)) ?_))⟩
 rw[closedBlock_iff] at v
 rw[Prod.dist_eq, rootParam, max_le_iff]
 refine ⟨?_, by simpa using v.2.2⟩
 have t := UnitSphere.unit (direction x.1)
 change dist x.1 ↑(direction x.1) ≤ _
 have y : (‖x.1‖-1) • (direction x.1).val = x.1-(direction x.1).val := by
    rw [sub_smul, one_smul, scale_direction]
 rw[dist_eq_norm_sub, ←y, norm_smul, t, mul_one, Real.norm_eq_abs]
 grind

variable {x y : Grope} {U : Set ComplexPlanePair}

lemma scale_neighborhood
    (s : AgreesNearCircle x.root.chart id)
    (a : x.Embedded)(t : x.HasStages Grope.standardStages)
    (o : IsOpen U)(e : Entrance x.root U)(h : x.offRoot ⊆ U) :
    ∃(r d : ℝ)(f : RadiusChange r d)(Y : Grope), Y.Embedded ∧ Y.HasStages Grope.standardStages ∧
       MatchesScale standardCollar Y.root.chart ∧ RootNeighborhood Y (f.homeomorph '' U) := by
 have i : ∀ᶠz in 𝓝ˢ rootCircle, (z ∈ U ↔ ‖z.1‖ < 1) ∧ (z ∈ x.support→ ‖z.1‖ ≤ 1 ∧ z.2 = 0) := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro z m
    filter_upwards[s.eventuallyEq_at m, e z m, a.root_germ z m] with y f t b
    change x.root.chart y = y at f
    rw[f] at t b
    exact ⟨t,fun v=>⟨mem_closedUnitDisk.mp <| x.rootDomain_sub (b.mp v).1,(b.mp v).2⟩⟩
 obtain ⟨d, j, u⟩ := exists_uniform_width i
 have n:¬x.IsLeaf:=by cases x <;> simp_all only [Grope.IsLeaf,Grope.standardStages,
      List.cons_ne_nil, Grope.hasStages_void, Grope.hasStages_leaf, not_false_eq_true]
 obtain ⟨r, ⟨y, b, c, m⟩, l, q⟩ := ((a.trimsRoot n s).and (Ioo_mem_nhdsLT
      (show max (1-d) 0 < 1 by simp [j]))).exists
 obtain ⟨f⟩ := exists_radial c.pos q j

 have k : closedBlock r (1+d) d ⊆ closedBlock (1-d) (1+d) d := by
    intro z w;rw [closedBlock_iff] at w⊢;grind
 have r' : Disjoint y.offRoot (closedBlock r (1+d) d) := by
    refine disjoint_left.mpr fun z w v => disjoint_left.mp c.disjoint w ?_
    have p := (u z (k v)).2
       (show z ∈ x.support from c.support_eq ▸ (Or.inl w.1))
    exact mem_image_of_mem id (show z ∈ zeroSection (closedAnnulus r) from
        ⟨⟨(closedBlock_iff.mp v).1, p.1⟩, p.2⟩)
 have v : y.support ⊆ U := by
    rw[y.support_eq_union]
    apply union_subset _ ?_
    · rintro z w;apply h
      refine ⟨c.support_eq ▸ (Or.inl w.1), ?_⟩
      rw[FramedLoop.image, s.image_eq, image_id]
      intro i
      have t := rootCircle_iff.mp i
      exact disjoint_left.mp c.disjoint w (mem_image_of_mem id <|
        show z ∈ zeroSection (closedAnnulus r) from ⟨⟨t.1 ▸ c.le_one, t.1.le⟩, t.2⟩)
    rw[FramedLoop.image, c.final_eq.image_eq]
    rintro _ ⟨z, w, rfl⟩
    have p : ‖(scaleBase r z).1‖ = r := by
      rw[scaleBase_eq, norm_smul_of_nonneg c.pos.le, (rootCircle_iff.mp w).1, mul_one]
    have g:scaleBase r z∈closedBlock r (1+d) d:=by rw [closedBlock_iff,p]; simp [scaleBase_eq,(rootCircle_iff.mp w).2];grind
    exact (u _ (k g)).1.mpr (p.trans_lt q)

 refine ⟨_, _, f, _, b.map f.isDiffeomorphism, Grope.hasStages_map (m _ t) _, ?_,
     ⟨f.homeomorph.isOpenMap _ o, ?_, ?_, ?_⟩⟩
 · rw[y.map_root]
   exact f.fit.congr (EventuallyEq.fun_comp c.final_eq f.homeomorph)
 · intro z h
   obtain ⟨p, rfl⟩ := f.homeomorph.surjective z
   rw[f.homeomorph.injective.mem_set_image, f.top_test]
   exact (u p (k (f.mem_tube_iff.mp h))).1
 · rw[y.map_W];exact image_mono v
 rw[y.map_offRoot]
 exact disjoint_left.mpr (by
    rintro _ ⟨z, w, rfl⟩ p
    exact disjoint_left.mp r' w (f.mem_tube_iff.mp (subset_tube p)))

lemma exists_diskMap
    (s : AgreesNearCircle x.root.chart id)
    (a : x.Embedded)(t : x.HasStages Grope.standardStages)
    (o : IsOpen U)(e : Entrance x.root U)(h : x.offRoot ⊆ U) :
    ∃u : ComplexPlanePair≃ₜComplexPlanePair, AgreesNearCircle u id ∧ MapsTo (coreDisk u)
      (ball 0 1) U := by
 obtain ⟨_, _, f, y, b, c, m, w⟩ := scale_neighborhood s a t o e h
 obtain ⟨u, _, l, r⟩ := fixed_near_circle b c m w
 refine ⟨(f.homeomorph.trans u).trans f.homeomorph.symm,
   eventually_nhdsSet_iff_forall.mpr (fun z w => ?_),
   fun z w => ?_⟩
 · have p := rootCircle_iff.mp w
   filter_upwards[f.homeomorph.continuous.continuousAt.eventually
      (r _ (f.norm_fst.trans ((congrArg _ p.1).trans f.map_one)) (f.preserves_plane p.2))]
    with x q
   simp only [Homeomorph.trans_apply, q, id_eq, Homeomorph.symm_apply_apply]

 rw[coreDisk, Homeomorph.trans_apply, Homeomorph.trans_apply]
 change u _ ∈ f.homeomorph.symm ⁻¹' _
 rw [←Homeomorph.image_eq_preimage_symm]
 have v := f.top_test (z := (z, 0))
 rw[show f.homeomorph (z, 0) = ((f.homeomorph (z, 0)).1, 0) from Prod.ext rfl
     (f.preserves_plane rfl)]
 exact l (mem_ball_zero_iff.mpr (v.mpr (mem_ball_zero_iff.mp w)))

end

end OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

namespace OAI.Geometry.DifferentialTopology.Surgery.CommonExterior

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.InvarianceOfDomain OAI.Topology.InvarianceOfDomain.OnePointInversion
  DiskEmbedding.Replication DiskEmbedding.Replication.InitialCollar
open DiskEmbedding.HandleStages (AttachingChart sphereChart sphereChart_openEmbedding squareCoords)
open scoped DiskEmbedding.Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

lemma exists_straightening (g : FramedLoop) :
    ∃ e : ComplexPlanePair≃ₜComplexPlanePair, IsDiffeomorphism ⇑e ∧ AgreesNearCircle
      (e ∘ g.chart) id := by
 have p : InjectiveImmersionOn rootParam univ :=
   ⟨fun _ _ => (thickeningAt_rootCollar _).immersionAt, inj_rootParam.injOn⟩
 have q : InjectiveImmersionOn g.circle univ :=
   p.compWith g.regular.toInjectiveImmersionOn (fun x _ => rootParam_rootCircle x)
 have y : DifferentialTopology.HomotopicOn g.circle rootParam univ univ :=
   ⟨fun z => z.1 • rootParam z.2+(1-z.1) • g.circle z.2,
     Continuous.continuousOn (by fun_prop),mapsTo_univ ..,by simp,by simp,by simp⟩
 obtain ⟨e, a, _, v⟩ := HomotopicOn.isotopicOn q p isCompact_univ complexPlanePair_localDim
    (n := 1) localDim_unitCircle (by norm_num) isOpen_univ y
 let k := g.map a.isDiffeomorphism
 obtain ⟨m, b, d⟩ := exists_invertible_of_sign (detSign (ambientDeriv k.chart (rootParam 1)))
 let M := (1 : ℂ→L[ℝ] ℂ).prodMap m

 have n : M.IsInvertible := (OAI.Analysis.Calculus.isInvertible_prodMap (invertible_one ℂ)) b
 have h : IsDiffeomorphism ⇑M := ⟨fun x => RegularAt.of_invertible (SmoothAt.lin _ _) (by rw[ambientDeriv_lin];exact n), n.bijective⟩
 have l : Untwisted M :=
   (show DiskCap M univ from ⟨fun _ _ => h.regularAt _, fun _ _ => trivial⟩).untwisted
 have j : EqOn k.chart M rootCircle := by
    rintro _ ⟨x, rfl⟩
    exact (v.self_of_nhdsSet (mem_univ x)).trans (by simp [rootParam, M])
 have t :
     detSign (ambientDeriv M (rootParam 1)) = detSign (ambientDeriv k.chart (rootParam 1)) := by
    erw[ambientDeriv_lin M, show M = (ContinuousLinearMap.prodMap 1 m) from rfl,
        detSign_prod (invertible_one _) b, detSign_one, one_mul, d]
 obtain ⟨f, u, -, w⟩ :=
   Untwisted.isotopic (U := univ) k.regular (fun _ _ => h.regularAt _) k.untwisted l univ_mem j
     t.symm
 refine ⟨(e.trans f).trans h.homeomorph.symm,
    (a.isDiffeomorphism.trans u.isDiffeomorphism).trans ((show IsDiffeomorphism h.homeomorph from h).symm),
    w.mono fun x z => (congrArg h.homeomorph.symm z).trans (h.homeomorph.symm_apply_apply _)⟩

theorem gropeDiskEmbedding : GropeDiskEmbedding := by
   intro x o j U k m h
   obtain ⟨e, w, c⟩ := exists_straightening x.root
   rw [←x.map_root w] at c
   have v : Entrance (x.map w).root (e '' U) :=
       fun z a => (m _ a).mono fun y b => by
         rwa[x.map_root, comp_apply, e.injective.mem_set_image]
   obtain ⟨f, d, a⟩ := exists_diskMap c (o.map w) (Grope.hasStages_map j w)
         (e.isOpenMap _ k) v (x.map_offRoot w ▸ image_mono h)
   have t := d.chain c.sym
   rw[x.map_root] at t
   refine ⟨f.trans e.symm, t.mono fun _ v => (congrArg e.symm v).trans (e.symm_apply_apply _),
       fun z i => ?_⟩
   change e.symm (coreDisk f z) ∈ _
   exact (e.image_eq_preimage_symm U ▸ a i : coreDisk f z ∈ e.symm ⁻¹' U)

end

end OAI.Geometry.DifferentialTopology.Surgery.CommonExterior
