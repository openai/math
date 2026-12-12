import OAI.Geometry.ExoticSphere.Decomposition.CurveBicollar
import OAI.Geometry.Manifold.CircleReparametrization
import OAI.Geometry.Manifold.Collars.SeparatingBicollar

/-!
Cutting the base pair of pants along the dividing curve gives two rounded halves. Each has one inner
boundary circle and one outer boundary circle.
-/

/-! ## Cut on the base -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.PlanarSection
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open Skein.FramedFamily

def endpoints : OpenManifold 0 :=
  letI : ChartedSpace (Fin 0 → ℝ) Bool := ChartedSpace.ofDiscreteTopology ..
  ⟨Bool, {
    E := Fin 0 → ℝ
    dim := by simp
    H := Fin 0 → ℝ
    I := modelWithCornersSelf ℝ (Fin 0 → ℝ)
    smooth := IsManifold.of_discreteTopology _ }⟩

def intervalStrap : Collar Bool ClosedBand where
  map := uncurry intervalCollar
  emb := by
    have n (z) : map (uncurry intervalCollar) (𝓝 z) = 𝓝 (uncurry intervalCollar z) := by
      rcases z with ⟨b, t⟩
      rw [nhds_prod_eq, nhds_discrete, pure_prod, map_map]
      exact (intervalCollar_emb b).map_nhds_eq t
    refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨continuous_iff_continuousAt.mpr (fun z => (n z).le), ?_,
       isOpenMap_iff_nhds_le.mpr fun z => (n z).ge⟩
    rintro ⟨b, x⟩ ⟨c, y⟩ h
    by_cases e : b = c
    · subst c; exact Prod.ext rfl ((intervalCollar_emb b).injective h)
    cases b <;> cases c <;> try contradiction
    · exact (ClosedBand.sep _ _ h).elim
    · exact (ClosedBand.sep _ _ h.symm).elim
  closed := (finite_range _).isClosed

lemma interval_here (b t) :
    LocalDiffeoAt openUnitInterval (endpoints.prod openUnitInterval) (Prod.mk b) t :=
  (ImmersionAt.of_comp (g := Prod.snd) localDiffeoAt_id.immersionAt
    ((smoothAt_const b).pair smoothAt_id) smoothAt_snd).localDiffeoAt rfl

def intervalInterior : Patch ClosedBand 1 :=
  ⟨openBand, ClosedBand.into, ClosedBand.isOpenEmbedding_into⟩

lemma interval_off (v) : v ∈ range intervalInterior.f ↔ v ∉ range intervalStrap.boundary := by
  change v ∈ range ClosedBand.into ↔ ¬∃ b, intervalCollar b 0 = v
  rw [ClosedBand.mem_range_into, Bool.exists_bool, not_or]
  exact and_congr ne_comm ne_comm

def intervalBody : CollaredManifold ClosedBand endpoints := by
  let a : ∀ z, intervalStrap.inside z ∈ range intervalInterior.f :=
    fun z => (interval_off _).mpr (intervalStrap.inside_away z)
  refine ⟨intervalStrap, intervalInterior, interval_off, ?_⟩
  rintro ⟨(b : Bool), t⟩
  apply SmoothStructure.LocalDiffeoAt.cancel_right (interval_here b t)
  cases b
  · have e : intervalInterior.pull _ a ∘ Prod.mk false = ClosedBand.innerLeft :=
      funext fun x => intervalInterior.open_emb.injective (intervalInterior.map_pull a (false, x))
    erw [e]
    exact ClosedBand.innerLeft_local _
  · have e : intervalInterior.pull _ a ∘ Prod.mk true = ClosedBand.innerRight :=
      funext fun x => intervalInterior.open_emb.injective (intervalInterior.map_pull a (true, x))
    erw [e]
    exact ClosedBand.innerRight_local _

abbrev interval : Region 0 := ⟨_, { X := ClosedBand, manifold := intervalBody }⟩

abbrev pantsRegion : Region 1 := ⟨_, Manifold.Orientation.Surface.puncturedSphereBody pants⟩

lemma pantsCoords_pos :
    Manifold.Orientation.PreservesOrientation
      (Manifold.Orientation.Surface.puncturedSphereOrientation pants)
      Manifold.Orientation.complexOrientation (baseCoord ∘ pantsBody.inner.f) := by
  apply Manifold.Orientation.Surface.positive_sphereChart.of_comp_left
    isOpenEmbedding_ofComplex.injective
  rw [show ofComplex ∘ baseCoord ∘ pantsBody.inner.f = Manifold.Orientation.Surface.punch_inner
      pants from
    funext fun x => pants.ofComplex_planeCoord Pants.infinity_notMem (pantsBody.inner.f x)]
  exact Manifold.Orientation.Surface.positive_punch _

def bicollarIn :=
  pantsBody.inner.pull (fun z : Band × Band => bicollar (ClosedBand.into z.1, z.2))
    (fun _ => bicollar_in ..)

lemma bicollarIn_hit (z) : pantsBody.inner.f (bicollarIn z) = bicollar (ClosedBand.into z.1, z.2) :=
  pantsBody.inner.map_pull ..

lemma bicollarIn_pos :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation)
      (Manifold.Orientation.Surface.puncturedSphereOrientation pants) bicollarIn := by
  apply pantsCoords_pos.of_comp_left (baseCoord_closedEmbedding.injective.comp
      pantsBody.inner.open_emb.injective)
  erw [show (baseCoord ∘ pantsBody.inner.f) ∘ bicollarIn =
      (fun z => baseCoord (bicollar (ClosedBand.into z.1, z.2))) from
    funext fun z => congrArg baseCoord (bicollarIn_hit z)]
  exact bicollar_pos

def halfRegion (c : Bool) := {z | 0 ≤ sideSign c * signedOffset (baseCoord z)}

def separatingCut : Manifold.Collars.SeparatingBicollar interval pantsRegion where
  bicollar := bicollar
  cont := bicollar_con
  inj := bicollar_inj
  side := halfRegion
  closed c := isClosed_le continuous_const
    (continuous_const.mul (signedOffset_con.comp baseCoord_closedEmbedding.continuous))
  cover := by
    refine eq_univ_of_forall fun z => ?_
    simp [halfRegion, sideSign]
    exact le_total ..
  meet := by
    ext z
    change _ ↔ ∃ v, bicollar (v, 0) = z
    rw [← signedOffset_zero]
    simp [halfRegion, sideSign, le_antisymm_iff.symm]
  left v x := (bicollar_signedOffset false v x).trans (by simp [sideSign])
  right v x := (bicollar_signedOffset true v x).trans (by simp [sideSign])
  interiorMap := bicollarIn
  interior_local := bicollarIn_pos.regular
  hit v t := bicollarIn_hit (v, t)
  edge z := (A, endAngle z.1 (scaledWidth z.2))
  square := by
    rintro ⟨(b : Bool), x⟩
    have h : ∀ᶠ z in 𝓝 ((0 : Half), b, x), z.2.1 = b :=
      continuous_snd.fst.continuousAt (x := ((0 : Half), b, x))
        (show {b} ∈ 𝓝 b by simp [nhds_discrete])
    have t := (continuous_fst.prodMk continuous_snd.snd).continuousAt
      (x := ((0 : Half), b, x))
    filter_upwards [h, t.eventually (bicollar_tip b x)] with ⟨s, d, y⟩ hd g
    obtain rfl : d = b := hd
    exact g

instance : CompactSpace endpoints.X := inferInstanceAs (CompactSpace Bool)

def normalScale := (CollarRescaling.exists_short 1 one_pos le_rfl).choose

private lemma separatingCut_clean :
    ∃ e, (separatingCut.shorten normalScale e).CompatibleCollars := by
  let : CompactSpace interval.X := inferInstanceAs (CompactSpace ClosedBand)
  let : CompactSpace Circle := inferInstance
  let : CompactSpace (Fin 3) := inferInstance
  let : CompactSpace pantsRegion.boundary.X := inferInstanceAs (CompactSpace (Fin 3 × Circle))
  exact separatingCut.compatible normalScale (CollarRescaling.exists_short 1 one_pos
      le_rfl).choose_spec

def collarScale := separatingCut_clean.choose

abbrev shortenedCut := separatingCut.shorten normalScale collarScale

lemma compatible : shortenedCut.CompatibleCollars := separatingCut_clean.choose_spec

/-- A rounded side, before identifying as annulus. -/
def roundedHalf (c : Bool) : Region 1 := compatible.roundedSide c

instance (c) : CompactSpace (roundedHalf c).X := by
  change CompactSpace (halfRegion c)
  exact isCompact_iff_compactSpace.mp
    (show IsClosed (halfRegion c) from separatingCut.closed c).isCompact

instance (c) : CompactSpace (roundedHalf c).boundary.X :=
  Manifold.Collars.CompactPiece.boundaryCompact (roundedHalf c).overBoundary inferInstance

end Decomposition.Western.PlanarSection

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.PlanarSection
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open Skein.FramedFamily Manifold.Gluing.Rounding

abbrev boundary (c) := (roundedHalf c).boundary

abbrev collar (c) := (roundedHalf c).manifold.collar

abbrev halfCoords (c) (x : (roundedHalf c).X) := baseCoord x.val

lemma halfCoords_emb (c) : IsClosedEmbedding (halfCoords c) :=
  baseCoord_closedEmbedding.comp (shortenedCut.closed c).isClosedEmbedding_subtypeVal

lemma halfCoords_loc (c) :
    (roundedHalf c).manifold.inner.domain.atlas.LocalDiffeo smoothPlane.atlas (halfCoords c ∘
        (roundedHalf c).manifold.inner.f) :=
  SmoothStructure.LocalDiffeo.comp
    (pantsRegion.manifold.inner.domain.atlas.localDiffeoAt_inclusion (shortenedCut.openCut c))
      pantsCoords_pos.regular

abbrev boundaryCoords (c) := halfCoords c ∘ (collar c).boundary

lemma boundaryCoords_emb (c) : IsClosedEmbedding (boundaryCoords c) :=
  (halfCoords_emb c).comp (collar c).isClosedEmbedding_boundary

abbrev seamInclusion (c) : ClosedBand → (PlanarSection.boundary c).X := (compatible.boundaryCut c).i

lemma seamInclusion_loc (c) :
    bandAtlas.LocalDiffeo (PlanarSection.boundary c).atlas (seamInclusion c ∘ ClosedBand.into) :=
  (compatible.boundaryCut c).smooth_gluedAtlas.red

lemma seamCollar_eq (c v t) :
    ((compatible.corner c).red.map (v, t)).val =
      bicollar (v, normalScale.band (Manifold.Collars.Rounding.toward c t)) :=
  compatible.seamCollar_eq c v t

lemma boundaryCoords_seamInclusion (c v) :
    boundaryCoords c (seamInclusion c v) = dividingCurve v.val := by
  have e : (collar c).boundary (seamInclusion c v) = (compatible.corner c).red.map (v, 0) :=
    (compatible.boundaryCut c).rounding_left_zero standard _ v
  rw [boundaryCoords, comp_apply, e, halfCoords, seamCollar_eq,
      Manifold.Collars.Rounding.toward_zero, Manifold.Collars.Rounding.collarReparam_zero,
      bicollar_zero]

lemma mid_free :
    midV ∉ range (Manifold.Collars.Rounding.shortenCollar interval
        collarScale).manifold.collar.map := by
  rintro ⟨⟨b, t⟩, e⟩
  change intervalCollar b (collarScale.half t) = midV at e
  have h := endDepth_intervalCollar b (collarScale.half t)
  rw [e] at h
  exact (collarScale.half t).prop.2.ne' (by simpa [endDepth, midV] using h)

lemma collar_mid (c) :
    ∀ᶠ z in 𝓝 (midV, (0 : Half)),
      ((collar c).map (seamInclusion c z.1, z.2)).val = bicollar (z.1,
          Manifold.Collars.Rounding.toward c z.2) := by
  filter_upwards [(compatible.boundaryCut c).germ_far standard 0 mid_free,
    (continuous_snd.continuousAt (x := (midV, (0 : Half)))).eventually normalScale.half_germ]
    with z e h
  have f : (collar c).map (seamInclusion c z.1, z.2) = (compatible.corner c).red.map z :=
    (congrArg (collar c).map e.symm).trans
      ((compatible.boundaryCut c).rounding_red standard (compatible.corner c) z)
  rw [f, seamCollar_eq, Manifold.Collars.Rounding.reparam_toward, h]

lemma toward_val (c t) : (Manifold.Collars.Rounding.toward c t).val = sideSign c * t.val := by
  cases c <;> rw [sideSign] <;> simp <;> rfl

lemma toward_con (c) : Continuous (Manifold.Collars.Rounding.toward c) :=
  IsInducing.subtypeVal.continuous_iff.mpr (by
    rw [show Subtype.val ∘ Manifold.Collars.Rounding.toward c = fun t => sideSign c * t.val from
      funext fun t => toward_val _ _]
    exact continuous_const.mul continuous_subtype_val)

lemma halfCoords_mid (c) :
    ∀ᶠ z in 𝓝 (midV, (0 : Half)),
      halfCoords c ((collar c).map (seamInclusion c z.1, z.2)) = middleCoords (z.1.val,
          sideSign c * z.2.val) := by
  have t :
      Tendsto (Prod.map id (Manifold.Collars.Rounding.toward c)) (𝓝 (midV, 0)) (𝓝 (midV, 0)) := by
    rw [← Manifold.Collars.Rounding.toward_zero c]
    exact (continuous_id.prodMap (toward_con c)).continuousAt
  filter_upwards [collar_mid c, t.eventually (bicollar_mid 0),
    t.eventually (continuousAt_snd.eventually scaledWidth_germ)] with z e d g
  change scaledWidth (Manifold.Collars.Rounding.toward c z.2) = _ at g
  change baseCoord (bicollar (_, _)) = middleCoords (_, scaledWidth
      (Manifold.Collars.Rounding.toward c z.2)) at d
  dsimp only [Prod.map, id_eq] at d g
  rw [halfCoords, e, d, g, toward_val]

lemma pantsRegion_boundary (y : Fin 3 × Circle) :
    (Manifold.Collars.Rounding.shortenCollar pantsRegion collarScale).manifold.collar.boundary y =
      baseCollar y.1 y.2 0 :=
  congrArg (baseCollar y.1 y.2) collarScale.half_zero

lemma roundedHalf_on (c i x) :
    (i, x) ∈ shortenedCut.boundarySide c ↔ 0 ≤ sideSign c * signedOffset
      (baseCoord (baseCollar i x 0)) := by
  rw [Manifold.Collars.SeparatingBicollar.boundarySide, mem_preimage, pantsRegion_boundary]
  rfl

abbrev outerInclusion (c) : shortenedCut.boundarySide c → (PlanarSection.boundary c).X :=
  (compatible.boundaryCut c).j

lemma outerCollar_eq (c y t) :
    ((compatible.corner c).blue.map (y, t)).val =
      baseCollar y.val.1 y.val.2 (collarScale.half t) :=
  compatible.outerCollar_eq c y t

lemma boundaryCoords_outerInclusion (c y) :
    boundaryCoords c (outerInclusion c y) = baseCoord (baseCollar y.val.1 y.val.2 0) := by
  have e : (collar c).boundary (outerInclusion c y) = (compatible.corner c).blue.map (y, 0) :=
    (compatible.boundaryCut c).rounding_right_zero standard _ y
  rw [boundaryCoords, comp_apply, e, halfCoords, outerCollar_eq, collarScale.half_zero]

def holePort (c) (x : Circle) : shortenedCut.boundarySide c :=
  ⟨(cusp c, x), (roundedHalf_on ..).mpr (signedOffset_cusp ..).le⟩

abbrev holeBoundary (c x) := outerInclusion c (holePort c x)

lemma boundaryCoords_near (c x) :
    boundaryCoords c (holeBoundary c x) = baseCoord (baseCollar (cusp c) x 0) :=
  boundaryCoords_outerInclusion ..

lemma near_free (c x) :
    holePort c x ∉ range (compatible.outerFace c).manifold.collar.map := by
  rintro ⟨⟨b, t⟩, e⟩
  have h := compatible.outerFace_read c b t
  rw [e] at h
  exact cusp_ne_A c (congrArg Prod.fst h)

lemma collar_near (c x t) :
    ((collar c).map (holeBoundary c x, t)).val = baseCollar (cusp c) x (collarScale.half t) := by
  have e := (compatible.boundaryCut c).swap.tile_off standard.flip _ t (near_free c x)
  have f : (collar c).map (holeBoundary c x, t) =
      (compatible.corner c).blue.map (holePort c x, t) :=
    (congrArg (collar c).map e.symm).trans
      ((compatible.boundaryCut c).rounding_blue standard (compatible.corner c) _)
  rw [f]
  exact outerCollar_eq ..

lemma sideSign_same {c d} {t : ℝ} (p : 0 ≤ sideSign c * t) (q : 0 < sideSign d * t) : d = c := by
  cases c <;> cases d <;> first | rfl | simp only [sideSign] at p q; linarith

def outerBoundary (c) := {x | 1/4 < ‖boundaryCoords c x - PlanarSection.holeCenter c‖}

lemma seamInclusion_outerBoundary (c v) : seamInclusion c v ∈ outerBoundary c := by
  change (1/4 : ℝ) < _
  rw [boundaryCoords_seamInclusion]
  exact dividingCurve_clear ..

lemma holeCenter_abs (c) : |holeCenter c| ≤ 1 := by cases c <;> norm_num [PlanarSection.holeCenter]

lemma outerBoundary_outer (c x) (h : ‖boundaryCoords c x‖ = 16) : x ∈ outerBoundary c := by
  have g := norm_sub_norm_le (boundaryCoords c x) (PlanarSection.holeCenter c)
  rw [h, Complex.norm_real, Real.norm_eq_abs] at g
  exact lt_of_lt_of_le (by linarith [holeCenter_abs c]) g

lemma near_not_outerBoundary (c x) : holeBoundary c x ∉ outerBoundary c := by
  intro h
  change (1/4 : ℝ) < _ at h
  rw [boundaryCoords_near, pantsCoords_cusp_norm] at h
  exact h.not_ge ((collarRadius_mono c (0 : Half).prop.2).le.trans
    ((collarRadius_one c).le.trans (by norm_num)))

lemma boundary_cases (c x) :
    x ∈ range (holeBoundary c) ∨ x ∈ range (seamInclusion c) ∨ ‖boundaryCoords c x‖ = 16 := by
  rcases (compatible.boundaryCut c).pushout.onto x with h|⟨⟨⟨i,u⟩,h⟩,rfl⟩
  · exact Or.inr (Or.inl h)
  rcases cusp_or i with rfl|⟨d,rfl⟩
  · right; right
    exact (congrArg norm (boundaryCoords_outerInclusion c ⟨(A, u), h⟩)).trans
      ((pantsCoords_A_norm u 0).trans inverseRadius_zero)
  obtain rfl : d = c := sideSign_same ((roundedHalf_on ..).mp h) (signedOffset_cusp ..)
  exact Or.inl ⟨u, rfl⟩

lemma either (c x) : x ∈ range (holeBoundary c) ∨ x ∈ outerBoundary c :=
  (boundary_cases c x).imp_right (by
    rintro (⟨v,rfl⟩|h)
    · exact seamInclusion_outerBoundary ..
    exact outerBoundary_outer _ _ h)

lemma outerBoundary_cases {c x} (h : x ∈ outerBoundary c) :
    x ∈ range (seamInclusion c) ∨ ‖boundaryCoords c x‖ = 16 :=
  (boundary_cases c x).resolve_left (by rintro ⟨_, rfl⟩; exact near_not_outerBoundary _ _ h)

lemma outerBoundary_open (c) : IsOpen (outerBoundary c) :=
  isOpen_lt continuous_const ((boundaryCoords_emb c).continuous.sub continuous_const).norm

lemma outerBoundary_compact (c) : IsCompact (outerBoundary c) := by
  rw [show outerBoundary c = range (seamInclusion c) ∪ {x | ‖boundaryCoords c x‖ = 16} from
    Subset.antisymm (fun _ => outerBoundary_cases)
      (union_subset (range_subset_iff.mpr (seamInclusion_outerBoundary c)) (fun x => outerBoundary_outer _ _))]
  exact (isCompact_range (compatible.boundaryCut c).pushout.closed_left.continuous).union
    (isClosed_eq (boundaryCoords_emb c).continuous.norm continuous_const).isCompact

end Decomposition.Western.PlanarSection

end

end OAI.Geometry.ExoticSphere

/-! ## Far circle connected and parametrized -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.PlanarSection
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open Skein.FramedFamily

private lemma norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

def outerSemicircle (c : Bool) := {z : ℂ | ‖z‖ = 16 ∧ 0 ≤ sideSign c * z.re}

lemma outerSemicircle_conn (c) : IsPreconnected (outerSemicircle c) := by
  let f (y : ℝ) := Complex.equivRealProdCLM.symm
    (sideSign c * Real.sqrt (16^2-y^2), y)
  have re (y) : (f y).re = sideSign c * Real.sqrt (16^2-y^2) := by
    simp [f, Complex.equivRealProdCLM_symm_apply]
  have im (y) : (f y).im = y := by simp [f,Complex.equivRealProdCLM_symm_apply]
  have con : Continuous f := by unfold f; fun_prop
  have pc : sideSign c ^ 2 = 1 := by rw [sq,sideSign_sq]
  suffices outerSemicircle c = f '' Icc (-16) 16 from
    this.symm ▸ isPreconnected_Icc.image f con.continuousOn
  apply Subset.antisymm
  · rintro z ⟨hz, h⟩
    refine ⟨z.im, abs_le.mp ((Complex.abs_im_le_norm z).trans_eq hz),
      Complex.ext ?_ (im _)⟩
    rw [re, show 16^2-z.im^2 = (sideSign c * z.re)^2 from by
      rw [← hz, norm_sq, mul_pow, pc]; ring,
      Real.sqrt_sq h, ← mul_assoc, sideSign_sq, one_mul]
  · rintro _ ⟨y, hy, rfl⟩
    have d : ‖f y‖ ^ 2 = 16^2 := by
      rw [norm_sq, re, im, mul_pow, pc, Real.sq_sqrt (by nlinarith [hy.1, hy.2])]
      ring
    exact ⟨by nlinarith [norm_nonneg (f y)],
      by rw [re,← mul_assoc,sideSign_sq,one_mul]; positivity⟩

lemma boundaryCoords_outerSemicircle (c) :
    boundaryCoords c '' outerBoundary c = range (boundaryCoords c ∘ seamInclusion c) ∪
      outerSemicircle c := by
  apply Subset.antisymm
  · rintro _ ⟨x, h, rfl⟩
    rcases outerBoundary_cases h with ⟨v,rfl⟩|hn
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨hn, (signedOffset_outerBoundary _ _ hn).mp ((collar c).boundary x).prop⟩
  · rintro _ (⟨v,rfl⟩|⟨hn,h⟩)
    · exact ⟨seamInclusion c v, seamInclusion_outerBoundary .., rfl⟩
    obtain ⟨x, rfl⟩ := pantsCoords_outer _ hn
    let y : shortenedCut.boundarySide c :=
      ⟨(A, x), (roundedHalf_on ..).mpr ((signedOffset_outerBoundary _ _ hn).mpr h)⟩
    have e : boundaryCoords c (outerInclusion c y) = baseCoord (baseCollar A x 0) :=
      boundaryCoords_outerInclusion ..
    exact ⟨_, outerBoundary_outer _ _ (e.symm ▸ hn), e⟩

lemma outerBoundary_conn (c) : IsPreconnected (outerBoundary c) := by
  rw [← (boundaryCoords_emb c).isInducing.isPreconnected_image, boundaryCoords_outerSemicircle]
  have l : IsPreconnected (range (boundaryCoords c ∘ seamInclusion c)) :=
    isPreconnected_range
      ((boundaryCoords_emb c).continuous.comp (compatible.boundaryCut c).pushout.closed_left.continuous)
  refine l.union _ (mem_range_self (ClosedBand.right 0)) ?_ (outerSemicircle_conn _)
  rw [comp_apply, boundaryCoords_seamInclusion, ClosedBand.right_val, dividingCurve,
      heightProfile_top, horizontalShift_zero (by norm_num)]
  refine ⟨?_, by simp⟩
  rw [show (⟨0, 16⟩ : ℂ) = 16 * Complex.I by exact Complex.ext (by simp) (by simp)]
  norm_num

abbrev angleChart (c) (v : Band) := baseAngle c v.val

lemma angleChart_here (c v) : LocalDiffeoAt openBand smoothCircle (angleChart c) v := by
  cases c
  · exact (Manifold.Orientation.positive_band_val.comp unitTurn_positive).regular v
  · exact (Manifold.Orientation.positive_band_val.comp negative_baseAngle).regular v

private lemma exists_outerParametrization (c) :
    ∃ g : Circle → (PlanarSection.boundary c).X, Injective g ∧ range g = outerBoundary c ∧
      (∀ x, LocalDiffeoAt smoothCircle (PlanarSection.boundary c) g x) ∧
      ∀ᶠ v in 𝓝 (0 : Band), g (angleChart c v) = seamInclusion c (ClosedBand.into v) := by
  let h := angleChart_here c 0
  have m (x) :
      LocalDiffeoAt openBand (roundedHalf c).boundary (seamInclusion c ∘ ClosedBand.into) x :=
    seamInclusion_loc c x
  have s := (m _).comp h.localDiffeoAt_inv
  obtain ⟨g, b, k, l, e⟩ :=
    AnnulusParametrization.exists_circleParam_with_germ (outerBoundary_compact c)
      (outerBoundary_open c) (outerBoundary_conn c)
    _ _ s (seamInclusion_outerBoundary c (ClosedBand.into _))
  refine ⟨g, b, k, l, ?_⟩
  filter_upwards [h.continuous.eventually e, h.left] with v hv ev
  exact hv.trans (congrArg (seamInclusion c ∘ ClosedBand.into) ev)

def outerParam (c) := (exists_outerParametrization c).choose

lemma outerParam_inj (c) : Injective (outerParam c) := (exists_outerParametrization c).choose_spec.1

lemma outerParam_range (c) : range (outerParam c) = outerBoundary c :=
  (exists_outerParametrization c).choose_spec.2.1

lemma outerParam_loc (c x) :
    LocalDiffeoAt smoothCircle (PlanarSection.boundary c) (outerParam c) x :=
  (exists_outerParametrization c).choose_spec.2.2.1 x

lemma outerParam_mid (c) :
    ∀ᶠ v in 𝓝 (0 : Band), outerParam c (angleChart c v) = seamInclusion c (ClosedBand.into v) :=
  (exists_outerParametrization c).choose_spec.2.2.2

end Decomposition.Western.PlanarSection

end

end OAI.Geometry.ExoticSphere
