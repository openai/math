import OAI.Geometry.ExoticSphere.Disk.CrossingFactors
import OAI.Geometry.Skein.SignedDisk.MovieMap.CrossingSigns
import OAI.Geometry.Skein.SignedDisk.TangleCategory.PlanarProjection

/-!
The crossing data of a braid compute the framing correction to its grading.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Set Function Filter _root_.Topology
open Projection hiding RegularSlice AgreeNearSlab
open Lee.Diagram (OrientedBoundary Word)
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory ExoticSphere.Diagram Skein ExoticSphere.Disk.Barrel
open MovieMap Projection.Braid

variable {p : ExoticSphere.Disk.Barrel.Ends} {w : BarrelFrame}
  (j : ExoticSphere.Disk.Barrel.Tangle p w)
variable {I : Type} {pos : I → ℝ → TransversePlane} {es : List Crossing}
variable (r : Strands w pos es)

private lemma cord_vx {A B : OrientedBoundary} (X : MovieMap.Tangle A B) :
    ContinuousOn (vx ∘ X.field) (MovieMap.support X.field) := by
  have g : ContinuousOn X.field (MovieMap.support X.field) := by
    intro x m
    obtain ⟨f, c, _, h⟩ := (X.regularFamily 0 x).form m
    have d := (c.self_of_nhds.comp x (contDiffAt_const.prodMk contDiffAt_id)).continuousAt_fderiv
      (by simp)
    have t : Tendsto (fun y : Space => ((0 : ℝ), y)) (𝓝 x) (𝓝 (0, x)) :=
      continuousAt_const.prodMk continuousAt_id
    refine d.continuousWithinAt.congr_of_eventuallyEq ?_ (h.self_of_nhds m).symm
    filter_upwards [self_mem_nhdsWithin, (t.eventually h).filter_mono nhdsWithin_le_nhds]
      with y my hy
    exact (hy my).symm
  have c : Continuous vx := by
    unfold vx Projection.det
    fun_prop
  exact c.comp_continuousOn g

private abbrev strandPath (pos : I → ℝ → TransversePlane) (i : I) (x : ℝ) : Space := (x, pos i x)

private abbrev strip := Icc (-1 : ℝ) 1

private lemma west : -1 ∈ strip := left_mem_Icc.mpr (by norm_num)

include j r

lemma mem_support_iff_mem_strandRange {x} (h : x ∈ strip) (v : TransversePlane) :
    (x, v) ∈ MovieMap.support (basedTangle j).field ↔ v ∈ range (strandAt pos x) := by
  refine (and_iff_left h).symm.trans ?_
  exact (support_iff j _).trans (r.track x h v)

lemma strandTracks : HasStrands pos (basedTangle j).leaf.curve :=
  fun _ h => Set.ext (mem_support_iff_mem_strandRange j r (Ioo_subset_Icc_self h))

private lemma on_strandPath (i : I) :
    MapsTo (strandPath pos i) strip (MovieMap.support (basedTangle j).field) :=
  fun _ h => (mem_support_iff_mem_strandRange j r h _).mpr ⟨i, rfl⟩

private lemma starts (v : TransversePlane) :
    v ∈ range (basedTangle j).source.pts ↔ v ∈ range (strandAt pos (-1)) := by
  rw [← Ends.marked, ← mem_support_iff_mem_strandRange j r west]
  exact ((basedTangle j).tangleFamily.productEnds.end_hold false 0).mem.symm

private lemma index : Nonempty (I ≃ Fin p.l.n) :=
  ⟨((Equiv.ofInjective _ (r.separate _ west)).trans
    (Set.equivOfEq (Set.ext (starts j r)).symm)).trans
      (Equiv.ofInjective _ (basedTangle j).source.injective).symm⟩

variable (fw : ∀ i, p.l.plus i = true)
include fw

private lemma west_pos (i : I) : 0 < vx ((basedTangle j).field (strandPath pos i (-1))) := by
  obtain ⟨k, e⟩ := (starts j r (pos i (-1))).mpr ⟨i, rfl⟩
  have h := (basedTangle j).source.char k
  rw [ite_eq_left (show p.l.toOrderedConfig.orderedDiagram.boundary.directions k = true from fw k),
      e, det_plane] at h
  exact h

private lemma vx_pos (i : I) {x} (hx : x ∈ strip) :
    0 < vx ((basedTangle j).field (strandPath pos i x)) := by
  by_contra! n
  obtain ⟨t, ht, zero⟩ := isPreconnected_Icc.intermediate_value hx west
    ((cord_vx _).comp (continuousOn_id.prodMk (r.continuousOn i)) (on_strandPath j r i))
    ⟨n, (west_pos j r fw i).le⟩
  have det : (restrict (basedTangle j).field t (pos i t)).toLinearMap.det ≠ 0 :=
    mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp
      (not_ne_iff.mpr (LinearMap.ker_eq_bot.mpr
        (LinearMap.injective_iff_surjective.mpr
          (crossingList_braid r.toDiagram (strandTracks j r) t _ (on_strandPath j r i ht)))))
  rw [det_plane] at det
  exact det zero

private lemma hasDeriv_strandPath (i : I) {x} (hx : x ∈ strandInterval) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt (strandPath pos i)
      (a • tangent ((basedTangle j).field (strandPath pos i x))) x := by
  have f := (hasDerivAt_id x).prodMk (r.differentiable i x hx).hasDerivAt
  obtain ⟨_, d, h, g⟩ :=
    (basedTangle j).regularFamily.normal (on_strandPath j r i (Ioo_subset_Icc_self hx))
  have k : (basedTangle j).field (strandPath pos i x) (1, deriv (pos i) x) = 0 := by
    rw [← g]
    apply ((d.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x f).unique
    refine (hasDerivAt_const x (0 : TransversePlane)).congr_of_eventuallyEq ?_
    filter_upwards [f.continuousAt.eventually h, isOpen_Ioo.mem_nhds hx] with t e ht
    exact e.mp (on_strandPath j r i (Ioo_subset_Icc_self ht))
  have v := vx_pos j r fw i (Ioo_subset_Icc_self hx)
  have e := ker_vector_parallel k (.fst ℝ ℝ TransversePlane)
  change vx _ • _ = (1 : ℝ) • _ at e
  rw [one_smul] at e
  exact ⟨_, inv_pos_of_pos v, by rw [← e, inv_smul_smul₀ v.ne']; exact f⟩

omit j fw

private abbrev strandImage (pos : I → ℝ → TransversePlane) (i : I) := strandPath pos i '' strip

private lemma apart : Pairwise fun i k => Disjoint (strandImage pos i) (strandImage pos k) := by
  intro i k n
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, h, rfl⟩ ⟨y, _, e⟩
  have z := congrArg Prod.fst e
  change y = x at z
  subst y
  have t := congrArg Prod.snd e
  exact n (r.separate x h t.symm)

private lemma closed (i) : IsClosed (strandImage pos i) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk (r.continuousOn i))).isClosed

include j

private lemma cover : (basedTangle j).diagramLink.support = ⋃ i, strandImage pos i := by
  ext ⟨x, v⟩
  rw [mem_iUnion]
  constructor
  · rintro ⟨m, h⟩
    change x ∈ strip at h
    obtain ⟨i, rfl⟩ := (mem_support_iff_mem_strandRange j r h v).mp m
    exact ⟨i, x, h, rfl⟩
  · rintro ⟨i, t, h, e⟩
    exact e ▸ (show strandPath pos i t ∈ (basedTangle j).diagramLink.support from ⟨on_strandPath j r
          i h, h⟩)

private lemma component (i) :
    ∃ z ∈ (basedTangle j).diagramLink.support,
      strandImage pos i = connectedComponentIn (basedTangle j).diagramLink.support z := by
  rw [cover j r]
  let rest := ⋃ k, ⋃ (_ : i ≠ k), strandImage pos k
  have u : strandImage pos i ∪ rest = ⋃ k, strandImage pos k := by
    ext
    simp only [rest, mem_union, mem_iUnion]
    refine ⟨fun h => h.elim (fun m => ⟨_, m⟩) (fun ⟨_, _, m⟩ => ⟨_, m⟩), ?_⟩
    rintro ⟨k, m⟩
    by_cases e : i = k
    · exact .inl (e.symm ▸ m)
    exact .inr ⟨k, e, m⟩
  rw [← u]
  have d : Disjoint (strandImage pos i) rest :=
    disjoint_iUnion_right.mpr fun _ => disjoint_iUnion_right.mpr fun n => apart r n
  have : Finite I := Finite.of_injective _ (index j r).some.injective
  have c : IsClosed rest :=
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => closed r _
  have m : strandPath pos i (-1) ∈ strandImage pos i := mem_image_of_mem _ west
  refine ⟨_, .inl m, Subset.antisymm ?_ ?_⟩
  · exact (isPreconnected_Icc.image _ (continuousOn_id.prodMk
          (r.continuousOn i))).subset_connectedComponentIn
      m subset_union_left
  · refine (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
      _ _ (closed r i) c (connectedComponentIn_subset ..) (by rw [d.inter_eq,inter_empty])).resolve_right ?_
    exact fun g => disjoint_left.mp d m (g (mem_connectedComponentIn (.inl m)))

omit j r

private lemma polar (u : Skein.Euclidean 2) (b : ℝ) (h : SeparatingCut.Phases.unitDirection u =
      Circle.exp b)
    (n : TangleCategory.planeEquiv u ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ TangleCategory.planeEquiv u = (r*Real.cos b, r*Real.sin b) := by
  have nz : u ≠ 0 := by rintro rfl; exact n (map_zero _)
  have k : SeparatingCut.Phases.inPlane u = ‖u‖ • (↑(Circle.exp b) : ℂ) := by
    rw [← h, SeparatingCut.Phases.unitDirection, dite_eq_right nz]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr nz) _).symm
  unfold SeparatingCut.Phases.inPlane at k
  rw [Complex.orthonormalBasisOneI_repr_symm_apply, Circle.coe_exp] at k
  refine ⟨_, norm_pos_iff.mpr nz, Prod.ext ?_ ?_⟩
  · change u 0 = ‖u‖*Real.cos b
    simpa using congrArg Complex.re k
  · change u 1 = ‖u‖*Real.sin b
    simpa using congrArg Complex.im k

private def toSignedInterval (x : ℝ) := 2*x-1

private abbrev seg := Icc (0 : ℝ) 1

private lemma toSignedInterval_seg : toSignedInterval '' seg = strip := by
  ext
  constructor
  · rintro ⟨_, ⟨h, k⟩, rfl⟩
    constructor <;> unfold toSignedInterval <;> linarith
  · rename_i x
    rintro ⟨h, k⟩
    exact ⟨(x+1)/2, ⟨by linarith, by linarith⟩, by unfold toSignedInterval; ring⟩

include j r fw

private lemma track_strandPath {k : ℤ} (s : WindingTurn w k)
    (d : (basedTangle j).Diagram) (i : I) :
    ∃ t : Framing.Track (basedTangle j).diagramLink,
      t.windingNumber = k ∧ t.path '' seg = strandImage pos i := by
  obtain ⟨b, c, w0, w1, v⟩ := s
  have m : MapsTo toSignedInterval seg strip := toSignedInterval_seg ▸ mapsTo_image ..
  have ct : ContinuousOn toSignedInterval seg := by unfold toSignedInterval; fun_prop
  have inj : Injective (strandPath pos i ∘ toSignedInterval) := by
    intro x y e
    have q := congrArg Prod.fst e
    change 2*x-1 = 2*y-1 at q
    linarith
  have e : (strandPath pos i ∘ toSignedInterval) '' seg = strandImage pos i := by
    rw [image_comp, toSignedInterval_seg]
  refine ⟨{
    path := strandPath pos i ∘ toSignedInterval
    cont := (continuousOn_id.prodMk (r.continuousOn i)).comp ct m
    inj := ⟨inj.injOn, fun _ hx => inj.ne hx.2.ne⟩
    comp := by rw [e]; exact component j r i
    pos := ?_
    angle := fun x => (2*Real.pi)*b (toSignedInterval x)
    liftCont := continuousOn_const.mul (c.comp ct m)
    lift := ?_
    windingNumber := k
    diff := by
      rw [show toSignedInterval 0 = -1 by norm_num [toSignedInterval], show toSignedInterval 1 = 1 by norm_num [toSignedInterval],
        w0, w1]; ring
  }, rfl, e⟩
  · intro x hx
    have z : toSignedInterval x ∈ strandInterval := by
      constructor <;> unfold toSignedInterval <;> linarith [hx.1, hx.2]
    obtain ⟨a, h, g⟩ := hasDeriv_strandPath j r fw i z
    have dt : HasDerivAt toSignedInterval 2 x := by
      simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul 2).sub_const 1
    exact ⟨_, mul_pos (by norm_num : (0 : ℝ) < 2) h,
      by rw [mul_smul]; exact g.scomp x dt⟩
  · intro x hx
    have mx := on_strandPath j r i (m hx)
    have h := (support_iff j _).mp ⟨mx, m hx⟩
    change ∃ r, 0 < r ∧ (basedTangle j).field (strandPath pos i (toSignedInterval x)) _ = _
    have n := d.vertical_ne_zero _ mx
    change (basedTangle j).field _ _ ≠ 0 at n
    rw [frame j _ h.1] at n ⊢
    exact polar _ _ (v _ h) n

private lemma framingIndex_turn [FramingLaws] {u} (n : ReadsWord (basedTangle j).toTangle u)
    {k : ℤ} (s : WindingTurn w k) :
    (basedTangle j).framingIndex = wordWrithe u + p.l.n*k := by
  have d := n.sharp.diagram
  obtain ⟨e⟩ := index j r
  choose t g h using track_strandPath j r fw s d
  let ts : Framing.Tracks (basedTangle j).diagramLink := {
    n := p.l.n
    track := fun a => t (e.symm a)
    range := by
      simp only [h]
      rw [cover j r]
      exact (e.symm.surjective.iUnion_comp _).symm
    disjoint_paths := by
      simp only [h]
      exact fun _ _ m => apart r (e.symm.injective.ne m)
  }
  rw [← ((basedTangle j).hasBlackboardEnds.framingIndex_diagram d).2 ts]
  unfold Framing.spin
  rw [n.writhe_eq]
  simp [ts, g]

omit r fw

lemma exists_crossing_word {cs} (a : CrossingData w cs) :
    ∃ u, ReadsWord (basedTangle j).toTangle u ∧ Realizes u cs :=
  by obtain ⟨_,_,_,r,rfl⟩ := a; exact crossingList_cord r.toDiagram (strandTracks j r)

lemma exists_crossing_word_upright [FramingLaws] {cs} (a : CrossingData w cs)
    (g : PositiveVertical w) :
    ∃ u, ReadsWord (basedTangle j).toTangle u ∧ Realizes u cs ∧ (basedTangle j).framingIndex =
      wordWrithe u :=
  let ⟨_, n, h⟩ := exists_crossing_word j a
  ⟨_, n, h, n.framingIndex_eq (basedTangle j).hasBlackboardEnds (upward j g)⟩

include fw

lemma exists_crossing_word_turn [FramingLaws] {cs k} (a : CrossingData w cs) (s : WindingTurn w k) :
    ∃ u, ReadsWord (basedTangle j).toTangle u ∧ Realizes u cs ∧
      (basedTangle j).framingIndex = wordWrithe u + p.l.n*k := by
  obtain ⟨_, n, h⟩ := exists_crossing_word j a
  obtain ⟨_, _, _, r, _⟩ := a
  exact ⟨_, n, h, framingIndex_turn j r fw n s⟩

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid
