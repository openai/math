import OAI.Geometry.ExoticSphere.Annulus.Additivity
import OAI.Geometry.ExoticSphere.Annulus.FrameRotation
import OAI.Geometry.ExoticSphere.Annulus.TwoSidedDuality
import OAI.Geometry.ExoticSphere.PageResolution.GeometricStacking
import OAI.Geometry.ExoticSphere.PageResolution.InnermostCircles

/-!
Reflection and surface reparametrization act on level generators. Disjoint drawings can be moved
into a single slab.
-/

/-! ## Mirror and surface actions on level generators -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Skein.EnhancedSewing Skein.FramedCurve Pages.PlanarCurves
  Manifold.PlanarMulticurve Annulus.BandDuality AnnularWords
open Annulus.MixedDiagrams

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R} (p : DiagramData F)
  {n : ℕ} {h : PhaseMode} {γ : Set ℂ}

section General

variable {Y : Manifold.Collars.OrientedManifold 2}
open Skein.Cylinder

lemma carry_back (b : CylinderOps) (x : BandLabel h Y) :
    PushesFrame (unflipPlacement Y) x.tangle.w (dualLabel b x).tangle.w :=
  ⟨congrArg Skein.PhasedTangle.Field.frame (look_dualLabel b x),
    fun y h => (h ⟨_, flipBand_involutive y⟩).elim⟩

include p

open Manifold.Gluing

lemma weight_back (b : CylinderOps) (x : BandLabel h Y) :
    weight (dualLabel b x) = -weight x := by
  let : LocallyCompactSpace Y.X := Skein.FramedFamily.locallyCompact _
  have a := VertexCharge.orientedBandEmbedding_neg (p := reverseBand)
    (continuous_subtype_val.neg.subtype_mk _) (fun u v h => neg_lt_neg (show u.val < v.val from h))
  exact ((carry_back b x).cohomologyClass_eq (p.bareEvaluation.regular
        (Skein.PhasedTangle.decoratedTangle x) rfl)).trans
    ((VertexCharge.band_push (X := Y.X) a _).trans (neg_one_smul ℤ _))

lemma dip_wire (x : BandLabel h Y) :
    ∃ y : BandLabel h Y, (SurfaceCategory R h Y).Isomorphic x y ∧ weight y = weight x ∧ y.tangle.w =
      -x.tangle.w := by
  have t := p.bareEvaluation.regular (Skein.PhasedTangle.decoratedTangle x) rfl
  have c :=
    p.bareEvaluation.coloredValues_actual (.empty _ _) (Skein.PhasedTangle.decoratedTangle x) rfl
  erw [p.bareEvaluation.coloredValues_move _ (NegatedFrame.move_neg t)] at c
  obtain ⟨-, y, w, l⟩ := p.bareEvaluation.coloredValues_blueOnly.mp c
  refine ⟨Skein.PhasedTangle.basedTangle _ y, reflects_equivalence F l.symm, ?_, w⟩
  change cohomologyClass _ y.tangle.w = _
  rw [w]
  let : LocallyCompactSpace Y.cylinder.inside.X := Skein.FramedFamily.locallyCompact _
  exact NegatedFrame.charge_neg t

end General

section Bounce
open Manifold.Gluing Manifold.Cutting Skein.FramedFamily
open scoped ContDiff

lemma smoothAtBounce (z) : SmoothAt openBand openBand reverseBand z := by
  have b :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation.neg reverseBand :=
    Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
      (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.negative_real (f := Neg.neg) contDiff_id.neg
        (by intro x; simpa only [deriv_neg, deriv_id'', neg_lt_zero]
          using (zero_lt_one' ℝ))))
  exact LocalDiffeoAt.smoothAt (b.regular z)

lemma d_bounce (z) (v : ℝ) : (derivAt openBand openBand reverseBand z v : ℝ) = -v := by
  have k :=
    (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)).d_comp
      (smoothAtBounce z)
  let g := fun x : ℝ => -x
  have s : SmoothAt R R g z.val :=
    smoothAt_of_global (show ContDiff ℝ ∞ g from contDiff_id.neg).contMDiff _
  have q := s.d_comp (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular z))
  erw [d_band_val] at k q
  refine (DFunLike.congr_fun (k.symm.trans q) v).trans ?_
  change derivAt R R g z.val v = _
  have w : derivAt R R g z.val = fderiv ℝ g z.val := d_self ..
  rw [w]
  change fderiv ℝ g z.val v = _
  have a : HasDerivAt g (-1) z.val := (hasDerivAt_id' z.val).neg
  rw [fderiv_eq_smul_deriv, a.deriv, smul_eq_mul, mul_neg_one]

abbrev up (n) : (smoothSlab n).atlas.E := (0, (1 : ℝ))

open Skein.Cylinder

lemma PositiveVertical.neg_back (b : CylinderOps) {x : BandLabel h (page n)}
    (hx : PositiveVertical n γ x.tangle.w) :
    PositiveVertical n γ (-(dualLabel b x).tangle.w) := by
  have c := carry_back b x
  have m (q : PageCylinder n) :
      flipBand (page n) q ∈ Skein.TangleCategory.support (-(dualLabel b x).tangle.w) ↔ q ∈ Skein.TangleCategory.support x.tangle.w :=
    (show -(dualLabel b x).tangle.w (flipBand (page n) q) ≠ 0 ↔ _ from
      (not_congr neg_eq_zero).trans c.iff_mem.symm)
  refine ⟨?_, ?_⟩
  · intro q
    obtain ⟨q, rfl⟩ := (flipBand_involutive (Y := page n)).surjective q
    erw [m, hx.mem]
    refine and_congr .rfl ?_
    change _ ↔ reverseBand q.2 = _
    simp only [Subtype.ext_iff, reverseBand, Band.zero_val, neg_eq_zero]
  intro q
  obtain ⟨q, rfl⟩ := (flipBand_involutive (Y := page n)).surjective q
  intro hq
  have d : derivAt (smoothSlab n) (smoothSlab n) (flipBand (page n)) q (up n) = -up n := by
    have e :=
      d_prod_apply (p := q) (A := (page n).toOpenManifold) smoothAt_id (smoothAtBounce _) 0 (1 : ℝ)
    erw [map_zero, d_bounce] at e
    exact e.trans (Prod.ext (neg_zero).symm rfl)
  have e :
      (dualLabel b x).tangle.w (flipBand (page n) q)
        (derivAt (smoothSlab n) (smoothSlab n) (flipBand (page n)) q (up n)) =
      x.tangle.w q (up n) :=
    DFunLike.congr_fun (congrFun c.back' q) (up n)
  rw [d, map_neg] at e
  change 0 < (-(dualLabel b x).tangle.w (flipBand (page n) q) (up n)) 0
  rw [e]
  exact hx.pos _ ((m q).mp hq)

end Bounce

abbrev push (R : PhasedCategories) {M N : Manifold.Collars.CollaredPiece 2}
    (f : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (x : PhasedTangle (nil h M)) : PhasedTangle (nil h N) :=
  (R.emptyBoundaryOps.one h M N f).obj x

abbrev pushAlongSurface (R : PhasedCategories) {Y Z : Manifold.Collars.OrientedManifold 2}
    (f : Manifold.Collars.OrientedEmbedding Y Z) (x : BandLabel h Y) :=
  push R (M := Y.cylinder) (N := Z.cylinder) f.onCylinder x

lemma carry_push (R : PhasedCategories) {M N : Manifold.Collars.CollaredPiece 2}
    (f : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (x : PhasedTangle (nil h M)) :
    PushesFrame f x.tangle.w (push R f x).tangle.w := by
  obtain ⟨e, b, -⟩ := R.emptyBoundaryOps.unary_supported h M N f
  nth_rw 1 [← e]
  exact ⟨(R.emptyBoundaryOps.one h M N f).underlying.inner x.tangle,
    fun _ h => not_not.mp (fun k => h (b x.tangle k))⟩

lemma pushAlongSurface_isomorphic {Y Z : Manifold.Collars.OrientedManifold 2}
    (f : Manifold.Collars.OrientedEmbedding Y Z) {x y : BandLabel h Y}
    (e : (SurfaceCategory R h Y).Isomorphic x y) :
    (SurfaceCategory R h Z).Isomorphic (pushAlongSurface R f x) (pushAlongSurface R f y) :=
  let ⟨a⟩ := e
  ⟨a.map (R.unaryPlacementAction h Y.cylinder Z.cylinder f.onCylinder)⟩

open Manifold.Gluing Manifold.Cutting in
lemma PositiveVertical.pushAlongSurface (R : PhasedCategories) {m}
    (f : Manifold.Collars.OrientedEmbedding (page n) (page m)) (s : γ ⊆ puncturedPlane n)
    {x : BandLabel h (page n)} (hx : PositiveVertical n γ x.tangle.w) :
    PositiveVertical m (planeOf f.f '' γ) (pushAlongSurface R f x).tangle.w := by
  have c := carry_push R (M := slab n) (N := slab m) f.onCylinder x

  refine ⟨?_, ?_⟩
  · intro q
    erw [c.supp_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨a, b⟩ := (hx.mem _).mp hp
      exact ⟨⟨_, a, plane_val f.f p.1⟩, b⟩
    rintro ⟨⟨p, hp, e⟩, z⟩
    exact ⟨(⟨p, s hp⟩, 0), (hx.mem _).mpr ⟨hp, rfl⟩,
      Prod.ext (Subtype.ext ((plane_val f.f _).symm.trans e)) z.symm⟩
  intro q hq
  erw [c.supp_eq] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  have e :
      Skein.FramedFamily.derivAt (smoothSlab n) (smoothSlab m) f.onCylinder.f p (up n) = up m := by
    have d := d_prod_apply (p := p) (B := openBand)
      (Skein.FramedFamily.LocalDiffeoAt.smoothAt (A := (page n).toOpenManifold) (B := (page m).toOpenManifold) (f.preservesOrientation.regular _))
      Skein.FramedFamily.smoothAt_id 0 (1 : ℝ)
    erw [map_zero, Skein.FramedFamily.d_id] at d
    exact d
  change 0 < (PageResolution.pushAlongSurface R f x).tangle.w (f.onCylinder.f p) (up m) 0
  rw [← e]
  exact lt_of_lt_of_eq (hx.pos p hp) (congrArg (fun w => w p (up n) 0) c.back'.symm)

lemma pageMap {m} (f : Manifold.Collars.OrientedEmbedding (page n) (page m)) (hf : Surjective f.f) :
    PageMap n m (planeOf f.f) :=
  pageMap_plane f.preservesOrientation.regular ⟨f.inj, hf⟩

variable [BoundaryClassification]

omit [BoundaryClassification] in
lemma multicurveLabel_face (br : OneToThree n) (i : MulticurveLabel n) :
    label n i.supportCurves = i.multiplicities :=
  MulticurveLabel.face_eq (i.genuine.essentialMulticurve br)

include p

lemma PositiveVertical.isomorphic_generatorWire (br : OneToThree n)
    {x : PhasedTangle (phasedPage n)} (hx : PositiveVertical n γ x.tangle.w)
    (c : EssentialMulticurve n γ) (i : MulticurveLabel n) (e : label n γ = i.multiplicities) :
    (SurfaceCategory R .lifted (page n)).Isomorphic x (generatorWire i) :=
  reflects_equivalence F (hx.isomorphic F p.bareEvaluation p.forgetFullyFaithful br c i e)

lemma PositiveVertical.multicurveLabel (br : OneToThree n) {x : PhasedTangle (phasedPage n)}
    (hx : PositiveVertical n γ x.tangle.w)
    (c : EssentialMulticurve n γ) :
    ∃ i : MulticurveLabel n, i.multiplicities = label n γ ∧
      (SurfaceCategory R .lifted (page n)).Isomorphic x (generatorWire i) :=
  let i : MulticurveLabel n :=
    ⟨_, c.toMulticurve.compatibleClasses br, evaluation_admitsPhase F p.bareEvaluation
        c.toMulticurve
    (hx.evaluation F p.bareEvaluation c.toMulticurve)⟩
  ⟨i, rfl, hx.isomorphic_generatorWire p br c i rfl⟩

lemma back_generatorWire (b : CylinderOps) (br : OneToThree n) (i : MulticurveLabel n) :
    (SurfaceCategory R .lifted (page n)).Isomorphic (dualLabel b (generatorWire i))
      (generatorWire i) := by
  obtain ⟨y, l, -, e⟩ := dip_wire p (dualLabel b (generatorWire i))
  have k : PositiveVertical n i.supportCurves y.tangle.w := by
    rw [e]
    exact (generatorWire_positiveVertical i).neg_back b
  exact l.trans (k.isomorphic_generatorWire p br i.face_clean i (multicurveLabel_face br i))

theorem DiagramData.geometricStacking (br : OneToThree n) {b : CylinderOps} (j : DualityLaws R b) :
    GeometricStacking R b n where
  stackingRules := j
  back := back_generatorWire p b br
  place f hf i := by
    have m := pageMap f hf
    obtain ⟨j, e, l⟩ :=
      ((generatorWire_positiveVertical i).pushAlongSurface R f i.face_clean.sub).multicurveLabel p
        br (m.essentialMulticurve i.face_clean)
    rw [m.label_mapMultiplicity i.face_clean.toMulticurve, multicurveLabel_face br i] at e
    exact ⟨j, e, l⟩

end PageResolution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Skein.EnhancedSewing Skein.FramedCurve Pages.PlanarCurves
  Manifold.PlanarMulticurve Annulus.BandDuality AnnularWords
open Annulus.MixedDiagrams

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R} (p : DiagramData F)
  {n : ℕ} {h : PhaseMode} {γ η : Set ℂ}

section Motion

open Skein.Cylinder Skein.PhasedTangle Manifold.Gluing

variable {Y : Manifold.Collars.OrientedManifold 2} {M N : Manifold.Collars.CollaredPiece 2}

lemma azure_move {A : OpenManifold 3} {w : ℝ → Skein.TangleCategory.Frame A}
    (f : Skein.FramedFamily.CompactFamily Skein.FramedFamily.R A seg w) :
    (ColoredLink.blueLink (w 0) (family_compactFraming f seg_zero)).Isotopic
      (ColoredLink.blueLink (w 1) (family_compactFraming f seg_one)) := by
  classical
  let m (t : ℝ) :=
    if h : t ∈ seg then ColoredLink.blueLink (w t) (family_compactFraming f h) else
      ColoredLink.empty A
  refine ⟨m, dite_eq_left seg_zero, dite_eq_left seg_one, f.congr ?_,
      (family_const _ (CompactFraming.zero A)).congr ?_⟩
  all_goals
    intro t ht
    simp only [m, dite_eq_left ht]
    rfl

include p

lemma track_wire (x : BandLabel h Y) (w : ℝ → Skein.TangleCategory.Frame
      (Skein.TangleCategory.cylinder Y))
    (f : Skein.FramedFamily.CompactFamily Skein.FramedFamily.R (Skein.TangleCategory.cylinder Y) seg
        w)
    (e : x.tangle.w = w 0) :
    ∃ y : BandLabel h Y, (SurfaceCategory R h Y).Isomorphic x y ∧ weight y = weight x ∧ y.tangle.w =
      w 1 := by
  have k :=
    ColoredLink.ext (m := ColoredLink.blueLink _ (p.bareEvaluation.regular (decoratedTangle x) rfl))
    (n := ColoredLink.blueLink _ (family_compactFraming f seg_zero)) e rfl
  have c := p.bareEvaluation.coloredValues_actual (.empty _ _) (decoratedTangle x) rfl
  erw [k, p.bareEvaluation.coloredValues_move _ (azure_move f)] at c
  obtain ⟨-, y, r, l⟩ := p.bareEvaluation.coloredValues_blueOnly.mp c
  refine ⟨basedTangle _ y, reflects_equivalence F l.symm, ?_, r⟩
  let : LocallyCompactSpace Y.cylinder.inside.X := Skein.FramedFamily.locallyCompact _
  change cohomologyClass (Inner Y.cylinder) y.tangle.w = cohomologyClass _ x.tangle.w
  erw [e, r]
  exact cohomologyClass_path (M := Inner Y.cylinder) f
    (show Continuous (fun t : unitInterval => t.val) from continuous_subtype_val)
    (fun t => t.prop) 1 0

lemma family_push {a : ℝ → Manifold.Collars.OrientedEmbedding M.inside N.inside}
    (path : PlacementFamily Skein.FramedFamily.R seg a) (x : PhasedTangle (nil h M)) :
    Skein.FramedFamily.CompactFamily Skein.FramedFamily.R (Inner N) seg
      (fun t => (push R (a t) x).tangle.w) := by
  constructor
  · have : T2Space Skein.FramedFamily.R.X := inferInstanceAs (T2Space ℝ)
    have k := DisjointPlacements.wide (B := Skein.FramedFamily.R) (s := seg) (N := N) (h := h)
      (v := fun t => Annulus.BandDuality.DisjointPlacements.single (A := M) (a t)) (fun _ => path)
    simp_rw [DisjointPlacements.single_op R.emptyBoundaryOps] at k

    have z :=
      k.insert_familyOn SmoothChangeOn.refl compact_seg (fun _ _ => decoratedTangle x)
        (fun _ => .const _)
    exact fun q hq => (z.compatible _ hq).regularFrame
  · have c := (p.bareEvaluation.regular (decoratedTangle x) rfl).compact
    have ct : ContinuousOn (fun z : ℝ × M.inside.X => (a z.1).f z.2)
        (Prod.fst ⁻¹' seg) :=
      fun z hz => (path z hz).continuous hz
    refine ⟨_, (compact_seg.prod c).image_of_continuousOn
      (ct.mono fun _ h => h.1), fun t ht => ?_⟩
    rw [(carry_push R _ x).supp_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(t, z), ⟨ht, hz⟩, rfl⟩

lemma family_carry {a : ℝ → Manifold.Collars.OrientedEmbedding M.inside N.inside}
    (path : PlacementFamily Skein.FramedFamily.R seg a) (x : PhasedTangle (nil h M)) :
    Skein.FramedFamily.CompactFamily Skein.FramedFamily.R (Inner N) seg
      (fun t => pushFrame (a t) x.tangle.w) :=
  (family_push p path x).congr (fun _ _ => (carry_push R _ x).eq)

end Motion

open Manifold.Gluing Skein.CylinderReparam

lemma carry_self {m} {M : Manifold.Collars.OrientedManifold m}
    (w : Skein.TangleCategory.Frame M.toOpenManifold) :
    pushFrame (.refl M) w = w := by
  refine (PushesFrame.eq ?_).symm
  exact ⟨Skein.FramedFamily.pullFrame_id w, fun x h => (h ⟨x, rfl⟩).elim⟩

lemma separate {f g} (l : PositiveVertical n γ f) (r : PositiveVertical n η g)
    (d : Disjoint γ η) (a b : Interval) :
    Disjoint (Skein.TangleCategory.support (pushFrame (stripEmbedding (page n) a) f))
      (Skein.TangleCategory.support (pushFrame (stripEmbedding (page n) b) g)) := by
  rw [(PushesFrame.canonical ..).supp_eq, (PushesFrame.canonical ..).supp_eq]
  apply disjoint_left.mpr
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  have v : q.1 = p.1 := by have t := congrArg Prod.fst e; exact t
  exact disjoint_left.mp d ((l.mem _).mp hp).1 (v ▸ ((r.mem _).mp hq).1)

lemma PositiveVertical.union {f g} (l : PositiveVertical n γ f) (r : PositiveVertical n η g)
    (d : Disjoint γ η) :
    PositiveVertical n (γ ∪ η) (f + g) := by
  have k := separate l r d 1 1
  rw [stripEmbedding_one, carry_self, carry_self] at k
  constructor
  · intro q
    erw [supp_join k, mem_union, l.mem, r.mem, ← or_and_right]; rfl
  intro q h
  erw [supp_join k] at h
  rcases h with h | h
  · have z : g q = 0 := not_not.mp (disjoint_left.mp k h)
    rw [Pi.add_apply, z, add_zero]
    exact l.pos _ h
  · have z : f q = 0 := not_not.mp (disjoint_right.mp k h)
    rw [Pi.add_apply, z, zero_add]
    exact r.pos _ h

include p

lemma flatten (b : CylinderOps) {x y : BandLabel h (page n)}
    (hx : PositiveVertical n γ x.tangle.w) (hy : PositiveVertical n η y.tangle.w)
      (d : Disjoint γ η) :
    ∃ z : BandLabel h (page n), PositiveVertical n (γ ∪ η) z.tangle.w ∧
      (SurfaceCategory R h (page n)).Isomorphic (composeLabels b x y) z ∧
      weight z = weight x + weight y := by
  let f (g : Interval) (u : BandLabel h (page n)) (t : ℝ) :=
    pushFrame (stripEmbedding (page n) (g.slide 1 t)) u.tangle.w
  have c (g u) : Skein.FramedFamily.CompactFamily Skein.FramedFamily.R (smoothSlab n) seg (f g u) :=
    family_carry p (M := slab n) (N := slab n)
      (stripEmbedding_wide (Interval.slide_high g 1)) u
  let w := f OrderedPair.half.l x + f OrderedPair.half.r y
  have k : Skein.FramedFamily.CompactFamily Skein.FramedFamily.R (smoothSlab n) seg w :=
    family_add (c _ x) (c _ y) (fun _ _ => separate hx hy d _ _)
  have s : (composeLabels b x y).tangle.w = w 0 := by
    conv_rhs => simp only [w, f, Pi.add_apply, Interval.slide_zero]
    rw [composeLabels_eq R]
    exact DisjointPlacements.binary_frame_eq_add _ _
  obtain ⟨z, l, r, e⟩ := track_wire p (composeLabels b x y) w k s
  refine ⟨z, ?_, l, r.trans (composeLabels_weight R p.bareEvaluation.toFramedDiagrams b x y)⟩
  simp only [w, f, Pi.add_apply, Interval.slide_one, stripEmbedding_one, carry_self] at e
  rw [e]
  exact hx.union hy d

open Manifold.PlanarIsotopy

lemma PositiveVertical.exists_isomorphic_level {x : BandLabel h (page n)} (s : γ ⊆ puncturedPlane n)
    (hx : PositiveVertical n γ x.tangle.w) (d : IsotopicWithin ComplexPlane
        (puncturedPlane n) γ η) :
    ∃ y : BandLabel h (page n), PositiveVertical n η y.tangle.w ∧
      (SurfaceCategory R h (page n)).Isomorphic x y ∧ weight y = weight x := by
  classical
  obtain ⟨r, hr, rfl⟩ := d
  let c (t : ℝ) : unitInterval := if ht : t ∈ seg then ⟨t, ht⟩ else 0
  have hc : Skein.PhasedTangle.Retracts c :=
    fun t => dite_eq_left (show t.val ∈ seg from t.prop)
  let g (t : ℝ) := pageEmbedding hr (c t)
  let w (t : ℝ) := (PageResolution.pushAlongSurface R (g t) x).tangle.w
  have start : x.tangle.w = w 0 := by
    have eq : (g 0).onCylinder = .refl _ := by
      apply Manifold.Collars.OrientedEmbedding.ext_fun
      have z : c 0 = 0 := hc 0
      change Prod.map (pageEmbedding hr (c 0)).f id = id
      rw [z, show (0 : unitInterval).val = 0 from rfl, pageEmbedding_start]
      rfl
    exact ((carry_push R (M := slab n) (N := slab n) (g 0).onCylinder x).eq.trans
      (by rw [eq,carry_self])).symm
  obtain ⟨y, l, h, e⟩ := track_wire p x w
    (family_push p (pageEmbedding_onCylinder_placementFamily hr c hc) x) start
  refine ⟨y, ?_, l, h⟩
  have eq : (r.f 1 : ℂ → ℂ) '' γ = planeOf (g 1).f '' γ := by
    apply image_congr
    intro a ha

    unfold g
    rw [show c 1 = 1 from hc 1]
    exact (plane_val (pageEmbedding hr 1).f ⟨a, s ha⟩).symm
  rw [eq, e]
  exact hx.pushAlongSurface R (g 1) s

lemma pageStack [BoundaryClassification] (b : CylinderOps)
    {x y : BandLabel h (page 2)}
    (c : EssentialMulticurve 2 γ) (k : EssentialMulticurve 2 η)
    (hx : PositiveVertical 2 γ x.tangle.w) (hy : PositiveVertical 2 η y.tangle.w) :
    ∃ z : BandLabel h (page 2), (SurfaceCategory R h (page 2)).Isomorphic (composeLabels b x y) z ∧
      weight z = weight x + weight y ∧
      ∃ δ, EssentialMulticurve 2 δ ∧ label 2 δ = label 2 γ + label 2 η ∧
        PositiveVertical 2 δ z.tangle.w := by
  obtain ⟨δ, t, d⟩ := c.toMulticurve.realizeTogether_avoid oneToThree_two k.compact k.sub
    (fun _ _ h => (no_nonperipheralClass_two h).elim)
  obtain ⟨x', hx', l, w⟩ := hx.exists_isomorphic_level p c.sub t
  obtain ⟨z, hz, m, u⟩ := flatten p b hx' hy d
  have c' := c.isotopicWithin t
  exact ⟨z, (composeLabels_like b l (.refl ..)).trans m, w ▸ u,
    δ ∪ η, c'.union k d, by
      rw [c.toMulticurve.label_isotopicWithin t, c'.toMulticurve.label_union k.toMulticurve d], hz⟩

end PageResolution

end

end OAI.Geometry.ExoticSphere
