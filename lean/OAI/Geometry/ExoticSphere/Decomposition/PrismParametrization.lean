import OAI.Geometry.ExoticSphere.Decomposition.WesternBicollar

/-!
Annular coordinates and page transport identify each side of the western cut with a prism while
retaining the prescribed collar germs.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.PrismCut
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

open Lattice.HorizontalFace Transport Manifold.Collars.CollarCoordinate
open PlanarSection hiding axisPoint
open Filling (lattice)
open Manifold.Surface.AnnulusParametrization (ClosedCylinder)

/-! ## `Manifold.Collars.PrismParametrization` points -/
section
variable (c : Bool)

abbrev sidePrism := Manifold.Collars.RoundedPrism.prism (unfilledPage c)

def sliceAt (y : (unfilledPage c).X) (r : ClosedBand) : (sidePrism c).X := (y, orientHeight c r)

def angle (y : (unfilledPage c).X) := y.val.1

def pageCoord (y : (unfilledPage c).X) := y.val.2

lemma page_inFiber (x) : inFiber (baseCuff c (angle c x)) (pageCoord c x) :=
  diskFamily.collar_mem_iff.mpr x.prop

lemma angle_con : Continuous (angle c) := continuous_subtype_val.fst

lemma pageCoord_con : Continuous (pageCoord c) := continuous_subtype_val.snd

def annulusCoords (x : (sidePrism c).X) : ClosedCylinder := (angle c x.1, orientHeight c x.2)

lemma annulusCoords_con : Continuous (annulusCoords c) :=
  (angle_con c).prodMap (orientHeight c).continuous

def transportedCoord (x) := transportFromCuff c (annulusCoords c x) (pageCoord c x.1)

def sideMap (x : (sidePrism c).X) : Exterior :=
  ⟨(annulusMap c (annulusCoords c x), ofComplex (transportedCoord c x)),
    ((transportFromCuff_transportsPage c (annulusCoords c x)).carries _).mpr (page_inFiber c _)⟩

lemma basePoint_sideMap (x) : basePoint (sideMap c x) = annulusMap c (annulusCoords c x) := rfl

lemma fiberCoord_sideMap (x) : fiberCoord (sideMap c x) = transportedCoord c x :=
  affineCoord_ofComplex _

lemma sideMap_con : Continuous (sideMap c) :=
  (((annulusMap_emb c).continuous.comp (annulusCoords_con c)).prodMk
    (isOpenEmbedding_ofComplex.continuous.comp (transportFromCuff_con c (annulusCoords_con c)
      ((pageCoord_con c).comp continuous_fst)))).subtype_mk _

lemma annulusCoords_at (y r) : annulusCoords c (sliceAt c y r) = (angle c y, r) :=
  Prod.ext rfl (orientHeight_involutive ..)

lemma basePoint_at (y r) :
    basePoint (sideMap c (sliceAt c y r)) = annulusMap c (angle c y,r) := by rw [basePoint_sideMap,annulusCoords_at]

lemma fiberCoord_at (y r) :
    fiberCoord (sideMap c (sliceAt c y r)) = transportFromCuff c (angle c y, r)
      (pageCoord c y) := by
  rw [fiberCoord_sideMap, transportedCoord, annulusCoords_at]; rfl

lemma sideMap_inj : Injective (sideMap c) := by
  intro x y e
  have d := (annulusMap_emb c).injective (congrArg basePoint e)
  have j := congrArg fiberCoord e
  rw [fiberCoord_sideMap, fiberCoord_sideMap, transportedCoord, transportedCoord, d] at j
  exact Prod.ext (Subtype.ext (Prod.ext ((Prod.mk.inj d).1)
    ((transportFromCuff_transportsPage c _).bij.1 j))) ((orientHeight c).injective (congrArg Prod.snd d))

lemma theta_surj : Surjective (Western.baseAngle c) := by
  intro x
  obtain ⟨r, rfl⟩ := Circle.exp_surjective x
  have h : unitTurn (r/(2*Real.pi)) = Circle.exp r := by
    rw [unitTurn, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  cases c
  · exact ⟨_, h⟩
  exact ⟨1/2-r/(2*Real.pi), by simpa only [Western.baseAngle, sub_sub_cancel] using h⟩

def sideFiber (v r x) := sideMap c (sliceAt c (pagePoint c v x) r)

lemma sideFiber_fiberEmbedding (v r) :
    FiberEmbedding (liftedParameter c v) (annulusMap c (Western.baseAngle c v, r))
      (transportFromCuff c (Western.baseAngle c v, r)) (sideFiber c v r) :=
  ⟨by rw [liftedParameter_base]; exact transportFromCuff_transportsPage c (Western.baseAngle c v, r), fun _ => basePoint_at .., fun _ => fiberCoord_at ..⟩

lemma sideMap_range : range (sideMap c) = halfLattice c := by
  rw [halfLattice, ← annulusMap_onto]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_range_self _
  rintro ⟨⟨θ, r⟩, e⟩
  obtain ⟨v, rfl⟩ := theta_surj c θ
  obtain ⟨x, h⟩ := (sideFiber_fiberEmbedding c v r).cover e.symm
  exact ⟨_, h⟩

def sideHomeo : (sidePrism c).X ≃ₜ halfLattice c :=
  have k := fun x => (sideMap_range c).le (mem_range_self x)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x => (⟨sideMap c x, k x⟩ : halfLattice c))
      ⟨fun _ _ e => sideMap_inj c (congrArg Subtype.val e),
        fun y => let ⟨_, e⟩ := (sideMap_range c).ge y.prop; ⟨_, Subtype.ext e⟩⟩)
    ((sideMap_con c).subtype_mk _)

lemma sideMap_through (y) :
    ∃ m, ∀ t, sideMap c ((Manifold.Collars.RoundedPrism.prismCorner (unfilledPage c)).red.map
        (y, t)) = verticalCollar.map (m, t) := by
  rcases y with ⟨⟨j, α, u⟩, s⟩
  obtain ⟨r, rfl⟩ := (orientHeight c).surjective s
  obtain ⟨v, h⟩ := theta_surj c (angle c ((unfilledPage c).body.collar.boundary (j, (α, u))))
  obtain ⟨i, rfl, rfl⟩ := (holeAngle_iff c v j u α 0).mp h.symm
  obtain ⟨m, e⟩ := (sideFiber_fiberEmbedding c v r).through (i, α)
  exact ⟨m, fun t =>
    (congrArg (fun x => sideMap c (sliceAt c x r)) (liftedParameter_cuff c v i α t).symm).trans (e t)⟩

lemma zero_pageDepth_of_zero_verticalDepth (x) (h : verticalDepth.IsZero (sideMap c x)) :
    (Manifold.Collars.RoundedPrism.pageDepth (unfilledPage c)).IsZero x := by
  rcases x with ⟨y, s⟩
  obtain ⟨r, rfl⟩ := (orientHeight c).surjective s
  obtain ⟨v, e⟩ := theta_surj c (angle c y)
  obtain ⟨z, rfl⟩ := (liftedParameterImage ..).mpr e.symm
  obtain ⟨⟨i, α⟩, rfl⟩ := (sideFiber_fiberEmbedding c v r).mem_boundary_of_zero_verticalDepth h
  exact (page_edge _).mpr ⟨_, (liftedParameter_cuff c v i α 0).symm⟩

lemma sideMap_page {w} (x) :
    PreservesCollar w (Manifold.Collars.RoundedPrism.pageDepth (unfilledPage c)) verticalDepth
      (sideMap c) x := by
  by_cases h : (Manifold.Collars.RoundedPrism.pageDepth (unfilledPage c)).IsZero x
  · obtain ⟨y, rfl⟩ := (Manifold.Collars.Rounding.collarCoord_hit ..).mp h
    apply Manifold.Collars.Rounding.collarCoord_preservesCollar _ _ (sideMap_con c).continuousAt
    exact Eventually.of_forall fun _ =>
      let ⟨m, e⟩ := sideMap_through c _
      ⟨m, e 0, e _⟩
  exact .away (sideMap_con c).continuousAt h (mt (zero_pageDepth_of_zero_verticalDepth c x) h)

end

section
variable (c : Bool)

abbrev seamDepth := shortening.seamCoord c

abbrev baseSeamDepth := Manifold.Collars.Rounding.collarCoord (compatible.corner c).red

abbrev baseOuterDepth := Manifold.Collars.Rounding.collarCoord (compatible.corner c).blue

lemma roundsPair_half :
    RoundsPair (baseSeamDepth c) (baseOuterDepth c) (Manifold.Collars.Rounding.collarOf
        (roundedHalf c)) :=
  (Manifold.Collars.Rounding.round_roundsPair (compatible.boundaryCut c) (compatible.corner c)).swap

lemma baseOuterDepth_preservesCollar (x) :
    PreservesCollar False (baseOuterDepth c) (Manifold.Collars.Rounding.collarOf pantsRegion)
      Subtype.val x := by
  suffices PreservesCollar False (baseOuterDepth c) (Manifold.Collars.Rounding.collarOf
        (Manifold.Collars.Rounding.shortenCollar pantsRegion collarScale)) Subtype.val x from
    this.trans (Manifold.Collars.Rounding.collarCoord_collarChange _ _ _)
  by_cases h : (baseOuterDepth c).IsZero x
  · obtain ⟨y, rfl⟩ := (Manifold.Collars.Rounding.collarCoord_hit ..).mp h
    exact Manifold.Collars.Rounding.collarCoord_preservesCollar _ _
      continuous_subtype_val.continuousAt (Eventually.of_forall fun _ =>
      ⟨_, compatible.outerCollar_eq c _ 0, compatible.outerCollar_eq c _ _⟩)
  refine .away continuous_subtype_val.continuousAt h (fun a => h ?_)
  obtain ⟨y, e⟩ := (Manifold.Collars.Rounding.collarCoord_hit ..).mp a
  let z : shortenedCut.boundarySide c :=
    ⟨y, show (Manifold.Collars.Rounding.shortenCollar pantsRegion
          collarScale).manifold.collar.boundary y ∈ halfRegion c
    from e.symm ▸ x.prop⟩
  exact (Manifold.Collars.Rounding.collarCoord_hit ..).mpr ⟨z,
      Subtype.ext ((compatible.outerCollar_eq c z 0).trans e)⟩

lemma seamDepth_hit (x) : (seamDepth c).IsZero x ↔ basePoint x.val ∈ range centralCurve := by
  rw [seamDepth, Manifold.Collars.PrismBicollar.Shortening.seamCoord,
      Manifold.Collars.Rounding.collarCoord_hit, ← cut_range]
  exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y,(shortening.foot c y).symm⟩,
    fun ⟨y, e⟩ => ⟨y, Subtype.ext ((shortening.foot c y).trans e)⟩⟩

lemma baseSeamDepth_foot (v) : ((compatible.corner c).red.boundary v).val = centralCurve v :=
  (seamCollar_eq c v 0).trans (by rw [Manifold.Collars.Rounding.toward_zero, Manifold.Collars.Rounding.collarReparam_zero]; rfl)

lemma baseSeamDepth_hit (y) : (baseSeamDepth c).IsZero y ↔ y.val ∈ range centralCurve := by
  rw [baseSeamDepth, Manifold.Collars.Rounding.collarCoord_hit]
  exact ⟨by rintro ⟨v,rfl⟩; exact ⟨v,(baseSeamDepth_foot c v).symm⟩,
    fun ⟨v, e⟩ => ⟨v, Subtype.ext ((baseSeamDepth_foot c v).trans e)⟩⟩

def baseProjection (x : halfLattice c) : (roundedHalf c).X := ⟨basePoint x.val, x.prop⟩

lemma baseProjection_con : Continuous (baseProjection c) :=
  (basePoint_con.comp continuous_subtype_val).subtype_mk _

def normalCoord (t) := scaledNormal (shortening.scaledHeight c t)

lemma normalCoord_germ :
    ∀ᶠ t in 𝓝 (0 : Half), normalCoord c t = Manifold.Collars.Rounding.toward c t := by
  filter_upwards [shortening.normalScale.half_germ, PrismCut.normalScale.half_germ] with t a b
  change PrismCut.normalScale.band (Manifold.Collars.Rounding.toward _ _) = _
  rw [a, Manifold.Collars.Rounding.reparam_toward, b]

lemma basePoint_seamDepth (y t) :
    basePoint ((shortening.seamCollar c).map (y, t)).val = bicollar (ClosedBand.neg y.2,
        normalCoord c t) :=
  congrArg basePoint (shortening.via c y t)

lemma baseProjection_germ :
    ∀ᶠ t in 𝓝 (0 : Half), ∀ y, baseProjection c ((shortening.seamCollar c).map (y, t)) =
      (compatible.corner c).red.map (ClosedBand.neg y.2, t) := by
  filter_upwards [normalCoord_germ c, PlanarSection.normalScale.half_germ] with t a b y
  refine Subtype.ext ((basePoint_seamDepth c y t).trans ?_)
  rw [seamCollar_eq, a, Manifold.Collars.Rounding.reparam_toward, b]

lemma baseProjection_preservesCollar (x) :
    PreservesCollar False (seamDepth c) (baseSeamDepth c) (baseProjection c) x := by
  by_cases h : (seamDepth c).IsZero x
  · obtain ⟨y, rfl⟩ := (Manifold.Collars.Rounding.collarCoord_hit ..).mp h
    apply Manifold.Collars.Rounding.collarCoord_preservesCollar _ _
      (baseProjection_con c).continuousAt
    filter_upwards [continuousAt_snd.eventually (baseProjection_germ c)]
      with z a using ⟨_, (baseProjection_germ c).self_of_nhds _, a _⟩
  exact .away (baseProjection_con c).continuousAt h (mt ((baseSeamDepth_hit c _).trans
    (seamDepth_hit c x).symm).mp h)

abbrev radialDepth := Manifold.Collars.RoundedPrism.radialDepth (unfilledPage c)

lemma annulusCoords_preservesCollar (x) :
    PreservesCollar False (radialDepth c) (Manifold.Collars.Rounding.collarCoord
        (Cylinder.collar smoothCircle)) (annulusCoords c) x := by
  obtain ⟨y, s⟩ := x
  rcases endCollar_ends s with ⟨b,rfl⟩|⟨r,rfl⟩
  · refine (at_endCollar (unfilledPage c) b).preservesCollar _ y (annulusCoords_con c).continuousAt
      (Eventually.of_forall ?_)
    rintro ⟨x, t⟩
    change ∃ _, (angle c x, orientHeight c (intervalCollar b 0)) = _ ∧
      (angle c x, orientHeight c (intervalCollar b t)) = _
    rw [orientHeight_tip, orientHeight_tip]
    cases orientEnd c b
    · exact ⟨inl (angle c x), rfl, rfl⟩
    exact ⟨inr (angle c x), rfl, rfl⟩
  refine .away (annulusCoords_con c).continuousAt (radialDepth_free _ _ _) ?_
  rw [Manifold.Collars.Rounding.collarCoord_hit, annulusCoords, Cylinder.mem_boundary_iff,
      orientHeight_into]
  exact not_or.mpr ((ClosedBand.mem_range_into _).mp (mem_range_self _))

abbrev prismProjection := baseProjection c ∘ sideHomeo c

lemma prismProjection_preservesCollar (x) :
    PreservesCollar False (radialDepth c) (Manifold.Collars.Rounding.collarOf (roundedHalf c))
      (prismProjection c) x :=
  (annulusCoords_preservesCollar c x).trans ((annulusData c).homeo_lock _)

lemma baseSeamDepth_sideHomeo (x) :
    (baseSeamDepth c).IsZero (prismProjection c x) ↔ (seamDepth c).IsZero (sideHomeo c x) :=
  (baseProjection_preservesCollar ..).zero_iff

lemma baseOuterDepth_sideHomeo (x) :
    (baseOuterDepth c).IsZero (prismProjection c x) ↔ horizontalDepth.IsZero (sideMap c x) :=
  (baseOuterDepth_preservesCollar ..).zero_iff.symm.trans (basePoint_preservesCollar
      (w := False) _).zero_iff

lemma radialDepth_hits (x) :
    (radialDepth c).IsZero x ↔ (seamDepth c).IsZero (sideHomeo c x) ∨ horizontalDepth.IsZero
      (sideMap c x) := by
  rw [← (prismProjection_preservesCollar c x).zero_iff, (roundsPair_half c).zero_iff,
      baseSeamDepth_sideHomeo, baseOuterDepth_sideHomeo]

lemma forget {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : Manifold.Collars.CollarCoordinate X} {q : Manifold.Collars.CollarCoordinate Y}
      {r : Manifold.Collars.CollarCoordinate Z} {f : X → Y} {g : Y → Z} {x : X}
    (k : PreservesCollar False q r g (f x)) (a : ContinuousAt f x)
    (h : PreservesCollar False p r (g ∘ f) x) : PreservesCollar False p q f x := by
  have e := k.zero_iff.symm.trans h.zero_iff
  refine ⟨a, e, fun b => ?_, False.elim⟩
  filter_upwards [h.time b, a.eventually (k.time (e.mpr b))]
    with z d t using t.symm.trans d

lemma seamDepth_sideHomeo (x) (h : ¬ horizontalDepth.IsZero (sideMap c x)) :
    PreservesCollar False (radialDepth c) (seamDepth c) (sideHomeo c) x :=
  forget (baseProjection_preservesCollar ..) (sideHomeo c).continuous.continuousAt
    ((prismProjection_preservesCollar c x).trans ((roundsPair_half c).left_only
          (mt (baseOuterDepth_sideHomeo c x).mp h)).flip)

lemma horizontal_sideMap (x) (a : ¬ (seamDepth c).IsZero (sideHomeo c x)) :
    PreservesCollar False (radialDepth c) horizontalDepth (sideMap c) x :=
  forget (basePoint_preservesCollar _) (sideMap_con c).continuousAt
    (((prismProjection_preservesCollar c x).trans ((roundsPair_half c).right_only
            (mt (baseSeamDepth_sideHomeo c x).mp a)).flip).trans
      (baseOuterDepth_preservesCollar ..))

lemma tip_times (x) (a : (seamDepth c).IsZero (sideHomeo c x))
    (h : horizontalDepth.IsZero (sideMap c x)) :
    ∀ᶠ z in 𝓝 x, (radialDepth c).depth z =
      height ((seamDepth c).depth (sideHomeo c z)) (horizontalDepth.depth (sideMap c z)) := by
  have w := (baseOuterDepth_sideHomeo c x).mpr h
  have k := ((prismProjection_preservesCollar c x).trans
    ((roundsPair_half c).pair ((baseSeamDepth_sideHomeo c x).mpr a) w).flip).time
      ((radialDepth_hits c x).mpr (Or.inl a))
  filter_upwards [k, (sideHomeo c).continuous.continuousAt.eventually
    ((baseProjection_preservesCollar ..).time a), (prismProjection_preservesCollar c x).cont.eventually
      ((baseOuterDepth_preservesCollar ..).time w), (sideMap_con c).continuousAt.eventually
        ((basePoint_preservesCollar (w := False) _).time h)]
    with z j ea ew eh
  exact j.symm.trans (congr (congrArg height ea) (ew.symm.trans eh))

end

section
variable (c : Bool)

def prismEndCollar (b) (x : (unfilledPage c).X × Half) := sliceAt c x.1 (intervalCollar b x.2)

lemma isCollarChart_prismEndCollar (b) : IsCollarChart (radialDepth c) (prismEndCollar c b) := by
  rw [show prismEndCollar c b = endCollar (unfilledPage c) (orientEnd c b) from
    funext fun _ => Prod.ext rfl (orientHeight_tip ..)]
  exact at_endCollar ..

lemma basePoint_low (y) (t : Half) (m : t.val ≤ (3/8 : ℝ)) :
    basePoint (sideMap c (sliceAt c y (ClosedBand.left t))) = baseCollar (cusp c) (angle c y) t :=
  (basePoint_at ..).trans (annulusMap_left _ _ t m)

lemma fiberCoord_low (y) (t : Half) (m : t.val ≤ (3/8 : ℝ)) :
    fiberCoord (sideMap c (sliceAt c y (ClosedBand.left t))) = pageCoord c y := by
  rw [fiberCoord_at, transportFromCuff_early, id_eq]
  change t.val - 1 ≤ -5/8
  linarith

lemma low_no_seamDepth (y) :
    ¬ (seamDepth c).IsZero (sideHomeo c (sliceAt c y lowerEnd)) := by
  rw [seamDepth_hit]
  change basePoint (sideMap c _) ∉ _
  rw [basePoint_at, annulusMap_low]
  rintro ⟨_, e⟩
  exact bicollar_not_cusp _ _ _ _ e

lemma low_preservesCollar {w} (y) :
    PreservesCollar w (radialDepth c) horizontalDepth (sideMap c) (sliceAt c y lowerEnd) := by
  have h : (0:Half).val < 3/8 := by norm_num
  refine (isCollarChart_prismEndCollar c false).preservesCollar _ y (sideMap_con c).continuousAt ?_
  filter_upwards [(continuous_snd.subtype_val.continuousAt.eventually (eventually_le_nhds h))]
    with ⟨x, t⟩ e
  exact PrismCut.horizontal (basePoint_low c x 0 h.le) (basePoint_low c x t e)
    ((fiberCoord_low c x t e).trans (fiberCoord_low c x 0 h.le).symm)

def seamFiber (v : Band) (x : middlePage.X) : (Manifold.Collars.RoundedPrism.prism middlePage).X :=
  (x, ClosedBand.neg (ClosedBand.into v))

/-- Match plane readings. -/
def Corresponds (v : Band) (x : middlePage.X) (y : (unfilledPage c).X) :=
  angle c y = angleChart c v ∧ pageCoord c y = comparison c v (pageCoords middle x)

/-- Full match at red collar. -/
def MatchesFibers (v : Band) (t : Half) :=
  (∀ y, angle c y = angleChart c v → ∃ x, Corresponds c v x y) ∧
  ∀ x y, Corresponds c v x y →
    sideHomeo c (sliceAt c y (ClosedBand.right t)) = (shortening.seamCollar c).map (seamFiber v x,
        t)

lemma matchesFibers_near {v₀} (h : TransportAt c v₀) :
    ∀ᶠ z in 𝓝 (v₀, 0), MatchesFibers c z.1 z.2 := by
  filter_upwards [h.radial_collar_germ, continuousAt_snd.eventually (normalCoord_germ c)]
    with ⟨v, t⟩ ch e
  change normalCoord c t = _ at e
  have a := cut_fiberEmbedding (ClosedBand.neg (ClosedBand.into v)) (shortening.scaledHeight c t)
  have sw : ClosedBand.neg (ClosedBand.neg (ClosedBand.into v)) = ClosedBand.into v :=
    ClosedBand.neg.left_inv _
  unfold normalCoord at e
  rw [sw, e] at a
  constructor
  · intro y hy
    have m := basePoint_at c y (ClosedBand.right t)
    rw [hy, ch.1] at m
    obtain ⟨x, k⟩ := a.cover m
    refine ⟨x, hy, (transportFromCuff_transportsPage c (angleChart c v, ClosedBand.right t)).bij.1
        ?_⟩
    have p := (congrArg fiberCoord k.symm).trans (a.page x)
    rw [fiberCoord_at, hy] at p
    exact p.trans (congrFun ch.2 _).symm
  intro x y g
  apply Subtype.ext
  change sideMap c _ = _
  refine Eq.trans ?_ (shortening.via c (seamFiber v x) t).symm
  apply coords_ext
  · rw [basePoint_at, g.1]
    exact ch.1.trans (a.base x).symm
  · rw [fiberCoord_at, g.1, g.2]
    exact (congrFun ch.2 _).trans (a.page x).symm

lemma high_preservesCollar {w v} (h : TransportAt c v) (y) (hy : angle c y = angleChart c v) :
    PreservesCollar w (radialDepth c) (seamDepth c) (sideHomeo c) (sliceAt c y upperEnd) := by
  have l : ∀ᶠ z in 𝓝 (angle c y, (0 : Half)),
      ∃ u, z.1 = angleChart c u ∧ MatchesFibers c u z.2 ∧ MatchesFibers c u 0 := by
    have o : IsOpenMap (angleChart c) := IsLocalDiffeomorph.isOpenMap (angleChart_here c)
    rw [hy]
    apply (o.prodMap IsOpenEmbedding.id.isOpenMap).nhds_le (v, (0 : Half))
    rw [mem_map]
    filter_upwards [matchesFibers_near c h,
      (continuous_fst.prodMk continuous_const).continuousAt.eventually (matchesFibers_near c h)]
      with z a b using ⟨z.1, rfl, a, b⟩
  refine (isCollarChart_prismEndCollar c true).preservesCollar _ y
    (sideHomeo c).continuous.continuousAt ?_
  filter_upwards [((angle_con c).prodMap continuous_id).continuousAt.eventually l]
    with ⟨z, t⟩ k
  obtain ⟨u, e, a, b⟩ := k
  obtain ⟨x, hx⟩ := a.1 z e
  exact ⟨_, b.2 _ _ hx, a.2 _ _ hx⟩

lemma upper_avoids_horizontal {v} (h : TransportAt c v) (y) (hy : angle c y = angleChart c v) :
    ¬ horizontalDepth.IsZero (sideMap c (sliceAt c y upperEnd)) := by
  rw [← (basePoint_preservesCollar (w := False) _).zero_iff, basePoint_at, hy, h.line]
  exact mt (Manifold.Collars.Rounding.collarCoord_hit ..).mp ((pantsBody.mem_inner_iff _).mp
      (bicollar_in v 0))

def fixedSet (R : CorridorWidth) : Set (sidePrism c).X :=
  {x | (annulusCoords c x).2.val ≤ 0} ∪
    {x | (annulusCoords c x).1 ∈ Western.baseAngle c '' Icc (-R.radius) R.radius}

lemma fixedSet_closed (R) : IsClosed (fixedSet c R) := by
  have h : Continuous (Western.baseAngle c) := by
    cases c
    · exact (IsLocalDiffeomorph.contMDiff unitTurn_positive.regular).continuous
    exact (IsLocalDiffeomorph.contMDiff negative_baseAngle.regular).continuous
  exact (isClosed_le (annulusCoords_con c).snd.subtype_val continuous_const).union
    ((isCompact_Icc.image h).isClosed.preimage (annulusCoords_con c).fst)

lemma at_end {x} (a : (radialDepth c).IsZero x) :
    x = sliceAt c x.1 lowerEnd ∨ x = sliceAt c x.1 upperEnd := by
  have h := (annulusCoords_preservesCollar c x).zero_iff.mpr a
  rw [Manifold.Collars.Rounding.collarCoord_hit, annulusCoords, Cylinder.mem_boundary_iff] at h
  rcases h with h|h
  · exact Or.inl (Prod.ext rfl ((orientHeight_involutive c _).symm.trans (congrArg _ h)))
  exact Or.inr (Prod.ext rfl ((orientHeight_involutive c _).symm.trans (congrArg _ h)))

variable {R : CorridorWidth}

lemma on_fixedSet (h : ValidWidth R) {x} (k : x ∈ fixedSet c R) (a : (radialDepth c).IsZero x)
    (w : Prop) :
    (¬ (seamDepth c).IsZero (sideHomeo c x) ∧ PreservesCollar w (radialDepth c) horizontalDepth
        (sideMap c) x) ∨
    (¬ horizontalDepth.IsZero (sideMap c x) ∧ PreservesCollar w (radialDepth c) (seamDepth c)
        (sideHomeo c) x) := by
  rcases at_end c a with e|e
  · left; rw [e]; exact ⟨low_no_seamDepth _ _, low_preservesCollar ..⟩
  right
  rw [e] at k ⊢
  rcases k with d|⟨v,hv,d⟩
  · change (annulusCoords c _).2.val ≤ 0 at d
    rw [annulusCoords_at, upperEnd_val] at d
    exact (not_le_of_gt zero_lt_one d).elim
  have p := abs_le.mpr hv
  let u : Band := ⟨v, abs_lt.mp (lt_of_le_of_lt p
    (lt_of_le_of_lt R.narrow (by norm_num)))⟩
  exact ⟨upper_avoids_horizontal c (h c u p) x.1 d.symm, high_preservesCollar c
      (h c u p) x.1 d.symm⟩

lemma preserves_seamDepth (h : ValidWidth R) (x) (b : ¬ horizontalDepth.IsZero (sideMap c x)) :
    PreservesCollar (x ∈ fixedSet c R) (radialDepth c) (seamDepth c) (sideHomeo c) x := by
  refine { seamDepth_sideHomeo c x b with rescaling := fun k a => ?_ }
  rcases on_fixedSet c h k a True with ⟨l,_⟩|⟨_,l⟩
  · exact ((radialDepth_hits c x).mp a).elim (fun t => (l t).elim) (fun t => (b t).elim)
  · exact l.rescaling trivial a

lemma preserves_horizontal (h : ValidWidth R) (x) (b : ¬ (seamDepth c).IsZero (sideHomeo c x)) :
    PreservesCollar (x ∈ fixedSet c R) (radialDepth c) horizontalDepth (sideMap c) x := by
  refine { horizontal_sideMap c x b with rescaling := fun k a => ?_ }
  rcases on_fixedSet c h k a True with ⟨_,l⟩|⟨l,_⟩
  · exact l.rescaling trivial a
  · exact ((radialDepth_hits c x).mp a).elim (fun t => (b t).elim) (fun t => (l t).elim)

lemma tripleCorner (h : ValidWidth R) (x) (a : (seamDepth c).IsZero (sideHomeo c x))
    (b : horizontalDepth.IsZero (sideMap c x)) : x ∉ fixedSet c R := by
  intro k
  rcases on_fixedSet c h k ((radialDepth_hits c x).mpr (Or.inl a)) True with ⟨l,_⟩|⟨l,_⟩
  · exact l a
  · exact l b

end

section
variable (c : Bool)

lemma sideMap_inner (x) :
    sideMap c ((sidePrism c).manifold.inner.f x) ∈ range lattice.manifold.inner.f :=
  clear
    (fun a => radialDepth_free _ _ _ ((radialDepth_hits ..).mpr (Or.inr a)))
    (mt (sideMap_page (w := True) c _).zero_iff.mp (mt (page_edge _).mp
          ((unfilledPage c).body.inner_not_boundary _)))

def sideMapIn := lattice.manifold.inner.pull _ (sideMap_inner c)

lemma sideMapIn_hit (x) :
    lattice.manifold.inner.f (sideMapIn c x) = sideMap c ((sidePrism c).manifold.inner.f x) :=
  lattice.manifold.inner.map_pull ..

lemma sideMap_local :
    (sidePrism c).manifold.inner.domain.atlas.LocalDiffeo lattice.manifold.inner.domain.atlas
      (sideMapIn c) := by
  refine skew_local (D := (sidePrism c).manifold.inner.domain)
    (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
      Manifold.Orientation.bandOrientation)
    (fun x => (((interiorCoords c x.1).1, orientBand c x.2), (interiorCoords c x.1).2))
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod (interiorCoords_pos c).regular (orientHeight_local c))
      (SmoothStructure.swapLast ..).isLocalDiffeomorph)
    _ (annulusMap_loc c)
    (fun z => transportFromCuff c (z.1, ClosedBand.into z.2))
    ?_ (fun z => (transportFromCuff_transportsPage ..).pos) ?_
  · intro x
    have d :=
      (Skein.FramedFamily.smoothAt_fst (A := smoothCircle.prod openBand) (B := smoothPlane)
          (z := x)).atPoint
    exact transportFromCuff_smooth (S := (smoothCircle.prod openBand).prod smoothPlane)
      (θ := fun x => x.1.1) (r := fun x => ClosedBand.into x.1.2) (z := Prod.snd)
      c (extendsSmoothly_open c _ x.1.2.prop.2) (Skein.FramedFamily.smoothAt_fst.atPoint.comp x d)
      ((IsLocalDiffeomorphAt.contMDiffAt (Manifold.Orientation.positive_band_val.regular _)).comp x
        (Skein.FramedFamily.smoothAt_snd.atPoint.comp x d)) Skein.FramedFamily.smoothAt_snd.atPoint
  intro x
  have e :
      annulusCoords c ((sidePrism c).manifold.inner.f x) = ((interiorCoords c x.1).1,
          ClosedBand.into (orientBand c x.2)) :=
    Prod.ext rfl (orientHeight_into ..)
  rw [coordsInside, comp_apply, sideMapIn_hit, coords, basePoint_sideMap, fiberCoord_sideMap,
      transportedCoord, e]
  rfl

def parametrization {R} (h : ValidWidth R) :
    Manifold.Collars.PrismParametrization shortening c (unfilledPage c) where
  point := sideHomeo c
  core := sideMapIn c
  read := sideMapIn_hit c
  loc := sideMap_local c
  fixedSet := fixedSet c R
  closed := fixedSet_closed c R
  page x := sideMap_page c x
  horizontal := preserves_horizontal c h
  preserves_seam_depth := preserves_seamDepth c h
  triple x a b := ⟨tripleCorner c h x a b, tip_times c x a b⟩

end
variable {R : CorridorWidth} (h : ValidWidth R)

def splitting : PrismSplitting shortening := ⟨fun c => PrismCut.parametrization c h⟩

abbrev unfilledCut := (splitting h).unfilledCut

lemma unfilledCut_range (c) : range (unfilledSide (unfilledCut h) c).inclusion = halfLattice c :=
  (splitting h).range_inclusion c

lemma unfilledCut_seamCollar (c x t) :
    (unfilledSide (unfilledCut h) c).seamCollar x t = ((shortening.seamCollar c).map (x, t)).val :=
  ((splitting h).seamCollar_eq c x t).trans (shortening.via c x t).symm

lemma unfilledCut_preserves (c y r) (k : sliceAt c y r ∈ fixedSet c R)
    (m : sliceAt c y r ∈ range (sidePrism c).manifold.collar.boundary) :
    (unfilledSide (unfilledCut h) c).inclusion (sliceAt c y r) = sideMap c (sliceAt c y r) :=
  (splitting h).seam_read c _ k m

end Decomposition.Western.PrismCut

end

end OAI.Geometry.ExoticSphere
