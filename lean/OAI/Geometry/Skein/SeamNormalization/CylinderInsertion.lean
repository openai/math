import OAI.Geometry.Skein.BicollarSeam
import OAI.Geometry.Skein.Cylinder.BoundaryLabels
import OAI.Geometry.Skein.SeamNormalization.CylinderFrames
import OAI.Geometry.Skein.SeamNormalization.SweepProfiles
import OAI.Geometry.Skein.SeamRestriction

/-!
A prescribed framing on the seam cylinder extends to the side pieces while keeping the boundary
germs fixed.
-/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open OAI.Geometry.Skein.CupCap
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {w : PhasedSite h} {p q : SurfacePoints h Y}

abbrev CylinderTangle (p q : SurfacePoints h Y) := DecoratedTangle (label p q).signature

/-- Product on the band. -/
abbrev verticalFrame (p : SurfacePoints h Y) := constantParam openBand (boundaryOfBeads p).field

abbrev bandPullback (σ : Seam w Y) (a : Field (Inner w.piece)) :=
  gaugePull (TangleCategory.cylinder Y) σ.band.f 1 a

abbrev bandSample (σ : Seam w Y) (a : Field (Ambient w.piece)) :=
  sample (TangleCategory.cylinder Y) σ.band.f a

def sliceSet (Y : Manifold.Collars.OrientedManifold 2) (r : ℝ) :
    Set (TangleCategory.cylinder Y).X :=
  {z | |z.2.val| < r}

/-- Open slab (spatial). -/
def slab (σ : Seam w Y) (r : ℝ) : Set w.piece.inside.X :=
  σ.band.f '' sliceSet Y r

def ProductNearSeam (σ : Seam w Y) (p : SurfacePoints h Y) (r : ℝ) (x : DecoratedTangle (site w)) :=
  ∀ z, |z.2.val| < r → bandPullback σ x.field z = verticalFrame p z

def HasProfile (σ : Seam w Y) (r : ℝ) (a : SeamNormalization.CylinderTangle p q)
    (b : ℝ × ℝ → ℝ) (P : Field (Ambient w.piece)) :=
  ∀ z, |z.2.val| < r → ∀ t, bandSample σ P (z,t) = render a b (z,t)

variable {x y : DecoratedTangle (site w)}

structure SeamMovie (σ : Seam w Y) (a : SeamNormalization.CylinderTangle p q) (d : Depth)
    (b : ℝ × ℝ → ℝ) (F : Movie K x y) : Prop where
  marks : F.val.labeledGerms = []
  hasProfile : HasProfile σ d.val a b F.val.field
  out (z) : z ∉ slab σ d.val → ∀ t, F.val.field (z, t) = still x (z, t)

lemma band_here' (σ : Seam w Y) (z) :
    LocalDiffeoAt (TangleCategory.cylinder Y) (Inner w.piece) σ.band.f z :=
  place_here σ.band z

lemma slab_mem (σ : Seam w Y) (r z) :
    σ.band.f z ∈ slab σ r ↔ |z.2.val| < r :=
  σ.band.inj.mem_set_image

lemma slab_mono (σ : Seam w Y) : Monotone (slab σ) :=
  fun _ _ h => image_mono (fun _ hz => lt_of_lt_of_le hz h)

lemma slab_open (σ : Seam w Y) (r) : IsOpen (slab σ r) :=
  σ.band.embedding.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs
    continuous_const)

variable {σ : Seam w Y} {r r' : ℝ}

lemma ProductNearSeam.mono (hx : ProductNearSeam σ p r x) (h : r' ≤ r) :
    ProductNearSeam σ p r' x :=
  fun z hz => hx z (hz.trans_le h)

lemma ProductNearSeam.band_still (hx : ProductNearSeam σ p r x)
    {z} (hz : |z.2.val| < r) (t) :
    bandSample σ (still x) (z, t) = pause (verticalFrame p) (z, t) :=
  (sample_pause (band_here' σ z).smoothAt x.field).trans (pause_cancel.mpr (hx z hz))

variable {a : SeamNormalization.CylinderTangle p q} {s : SmoothCutoff} {d : Depth} {b : ℝ × ℝ → ℝ}

lemma HasProfile.start {F : Movie K x y} (hF : HasProfile σ r a b F.val.field) (hb : Flow b)
    (z) (hz : |z.2.val| < r) :
    bandPullback σ x.field z = stripFrame a (fun x => b (x, -1)) z :=
  (Movie.endCondition F).sample_start (band_here' σ z).smoothAt
    ((render_nearStart a hb).mono fun _ ht => (hF z hz _).trans (ht z))

lemma HasProfile.finish {F : Movie K x y} (hF : HasProfile σ r a b F.val.field) (hb : Flow b)
    (z) (hz : |z.2.val| < r) :
    bandPullback σ y.field z = stripFrame a (fun x => b (x, 1)) z :=
  (Movie.endCondition F).sample_finish (band_here' σ z).smoothAt
    ((render_nearEnd a hb).mono fun _ ht => (hF z hz _).trans (ht z))

lemma HasProfile.startLift {F : Movie K x y}
    (hF : HasProfile σ r a b F.val.field) (hb : SweepLift s d b) : ProductNearSeam σ p r x := by
  intro z hz
  rw [hF.start hb.flow z hz, funext hb.low, stripFrame_negative]

lemma HasProfile.finishLift {F : Movie K x y}
    (hF : HasProfile σ r a b F.val.field) (hb : SweepLift s d b)
    (z) (hz : |z.2.val| < r) :
    bandPullback σ y.field z = stripFrame a (d.hillProfile s) z := by
  rw [hF.finish hb.flow z hz, funext hb.high]

lemma HasProfile.outerLift {F : Movie K x y}
    (hF : HasProfile σ r a b F.val.field) (hb : SweepLift s d b)
    (z) (hz : |z.2.val| < r) (hout : 2*d.val/3 ≤ |z.2.val|) (t) :
    F.val.field (σ.band.f z, t) = still x (σ.band.f z, t) := by
  apply (sample_cancel (band_here' σ z)).mp
  rw [← bandSample, hF z hz t, ← bandSample, (hF.startLift hb).band_still hz]
  exact render_low a hb.flow.smooth (hb.out hout _).le

lemma HasProfile.extendLift {F : Movie K x y}
    (hF : HasProfile σ r a b F.val.field) (hb : SweepLift s d b)
    (hr : 2*d.val/3 ≤ r)
    (out : ∀ z, z ∉ slab σ r → ∀ t, F.val.field (z, t) = still x (z, t))
    (hx : ProductNearSeam σ p r' x) :
    HasProfile σ r' a b F.val.field := by
  intro z hz t
  rcases lt_or_ge |z.2.val| r with h|h
  · exact hF z h t

  trans bandSample σ (still x) (z, t)
  · exact sample_mono (out _ (mt (slab_mem ..).mp (not_lt_of_ge h)) _)
  rw [hx.band_still hz]
  exact (render_low a hb.flow.smooth (hb.out (hr.trans h) _).le).symm

namespace SeamMovie

variable {F : Movie K x y} (hF : SeamMovie σ a d b F)
include hF

lemma start (hb : SweepLift s d b) : ProductNearSeam σ p d.val x :=
  hF.hasProfile.startLift hb

lemma finish (hb : SweepLift s d b) (z) (hz : |z.2.val| < d.val) :
    bandPullback σ y.field z = stripFrame a (d.hillProfile s) z :=
  hF.hasProfile.finishLift hb z hz

lemma finish_out {z} (hz : z ∉ slab σ d.val) : y.field z = x.field z :=
  (Movie.endCondition F).stationary (hF.out z hz)

lemma extend (hb : SweepLift s d b) (hx : ProductNearSeam σ p r x) :
    HasProfile σ r a b F.val.field :=
  hF.hasProfile.extendLift hb (by linarith [d.pos]) hF.out hx

lemma unique {y'} {G : Movie K x y'} (hG : SeamMovie σ a d b G) :
    y = y' ∧ F.val = G.val := by
  have pen : F.val.field = G.val.field := by
    funext ⟨z, t⟩
    by_cases h : z ∈ slab σ d.val
    · obtain ⟨z, h, rfl⟩ := h
      exact (sample_cancel (band_here' σ z)).mp
        ((hF.hasProfile z h t).trans (hG.hasProfile z h t).symm)
    exact (hF.out z h t).trans (hG.out z h t).symm
  exact ⟨((Movie.endCondition F).unique (Movie.endCondition G) pen).2,
    GermDiagram.ext pen (hF.marks.trans hG.marks.symm)⟩

end SeamMovie

end

end OAI.Geometry.Skein.SeamNormalization

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open OAI.Geometry.Skein.CupCap
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {p q : SurfacePoints h Y}

/-- Chamber of a cell. -/
abbrev sidePiece (M : Manifold.Collars.OrientedBody Y.toOpenManifold) :
    Manifold.Collars.CollaredPiece 2 := ⟨_, M⟩

abbrev sideBoundary (M : Manifold.Collars.OrientedBody Y.toOpenManifold) (p : SurfacePoints h Y) :=
  site (endAt M p)

abbrev SideTangle (M : Manifold.Collars.OrientedBody Y.toOpenManifold) (p : SurfacePoints h Y) :=
  DecoratedTangle (sideBoundary M p)

abbrev insertedProfile (a : SeamNormalization.CylinderTangle p q) (s : SmoothCutoff) (d : Depth) :
    Field (Y.toOpenManifold.prod openUnitInterval) :=
  gaugePull _ (B := TangleCategory.cylinder Y) (Prod.map id posBand) 1
    (stripFrame a (d.hillProfile s))

structure ShiftedTangle (a : SeamNormalization.CylinderTangle p q) (s : SmoothCutoff) (d : Depth)
    {M : Manifold.Collars.OrientedBody Y.toOpenManifold} (x : SideTangle M p) (y : SideTangle M q) :
      Prop where
  insertedProfile (z) : z.2.val < d.val →
    gaugePull (Y.toOpenManifold.prod openUnitInterval) M.manifold.innerCollar 1 y.field z = insertedProfile a s d z
  out (z) : d.val ≤ (sidePiece M).interiorDepth z → y.field z = x.field z

/-- Movie version. -/
structure ShiftedMovie (a : SeamNormalization.CylinderTangle p q) (s : SmoothCutoff) (d : Depth)
    {M : Manifold.Collars.OrientedBody Y.toOpenManifold} {x x' : SideTangle M p}
      {y y' : SideTangle M q}
    (H : Movie K x x') (G : Movie K y y') : Prop where
  marks : G.val.labeledGerms = H.val.labeledGerms
  insertedProfile (z t) : z.2.val < d.val →
    sample (Y.toOpenManifold.prod openUnitInterval) M.manifold.innerCollar G.val.field (z, t) =
      pause (insertedProfile a s d) (z, t)
  out (z t) : d.val ≤ (sidePiece M).interiorDepth z → G.val.field (z, t) = H.val.field (z, t)

structure FixedNearBoundary (r : ℝ) {M : Manifold.Collars.OrientedBody Y.toOpenManifold}
    {x x' : SideTangle M p}
    (H : Movie K x x') : Prop where
  hasProfile (z t) : z.2.val < r →
    sample (Y.toOpenManifold.prod openUnitInterval) M.manifold.innerCollar H.val.field (z, t) =
      pause (constantParam openUnitInterval (boundaryOfBeads p).field) (z, t)
  avoidsMarks (i) : i ∈ H.val.labeledGerms → r ≤ (sidePiece M).interiorDepth i.center.1

structure CompressesCollar (d : Depth) {M : Manifold.Collars.OrientedBody Y.toOpenManifold}
    (u : Unary (sideBoundary M p) (sideBoundary M q)) : Prop where
  phase : u.gauges () = 1
  fixes (z) : d.val ≤ (sidePiece M).interiorDepth z → (u.placements ()).f z = z

variable {a : SeamNormalization.CylinderTangle p q} {s : SmoothCutoff} {d : Depth}
variable {M : Manifold.Collars.OrientedBody Y.toOpenManifold} {x x' : SideTangle M p}
  {y y' : SideTangle M q}

lemma insertedProfile_pos_localDiffeoAt (Y : Manifold.Collars.OrientedManifold 2) (z) :
    LocalDiffeoAt (Y.toOpenManifold.prod openUnitInterval) (TangleCategory.cylinder Y)
      (Prod.map id posBand) z :=
  localDiffeoAt_id.prod (show LocalDiffeoAt openUnitInterval openBand posBand
      z.2 from localDiffeo_posBand _)

lemma insertedProfile_neg_localDiffeoAt (Y : Manifold.Collars.OrientedManifold 2) (z) :
    LocalDiffeoAt (Y.toOpenManifold.prod openUnitInterval) (TangleCategory.cylinder Y)
      (Prod.map id negBand) z :=
  localDiffeoAt_id.prod (show LocalDiffeoAt openUnitInterval openBand negBand
      z.2 from localDiffeo_negBand _)

lemma insertedProfile_eq (a : SeamNormalization.CylinderTangle p q) (s : SmoothCutoff) (d : Depth) :
    insertedProfile a s d =
      gaugePull (Y.toOpenManifold.prod openUnitInterval) (B := infiniteCylinder Y)
        (fun z => (z.1, d.hillProfile s z.2.val)) 1 a.flat.field := by
  rw [insertedProfile, stripFrame_eq a (d.hillProfile_span s).smooth]
  exact funext fun z =>
    pullField_comp (insertedProfile_pos_localDiffeoAt Y z).smoothAt (foldLine_smoothAt (d.hillProfile_span s).smooth) _

lemma insertedProfile_neg (a : SeamNormalization.CylinderTangle p q) (s : SmoothCutoff)
    (d : Depth) :
    gaugePull (Y.toOpenManifold.prod openUnitInterval) (B := TangleCategory.cylinder Y)
      (Prod.map id negBand) 1
      (stripFrame a (d.hillProfile s)) = insertedProfile a s d := by
  rw [insertedProfile_eq, stripFrame_eq a (d.hillProfile_span s).smooth]
  funext z
  rw [pullField_comp (insertedProfile_neg_localDiffeoAt Y z).smoothAt
      (foldLine_smoothAt (d.hillProfile_span s).smooth)]
  exact gaugePull_germ _ (.of_forall fun t => Prod.ext rfl (d.hillProfile_reflect s t.2.val)) rfl

lemma insertedProfile_out (a : SeamNormalization.CylinderTangle p q) (s : SmoothCutoff) (d : Depth)
    {z : Y.X × OpenUnit} (hz : 2*d.val/3 ≤ z.2.val) :
    insertedProfile a s d z = constantParam openUnitInterval (boundaryOfBeads p).field z := by
  have low :
      stripFrame a (d.hillProfile s) (z.1, posBand z.2) = verticalFrame p (z.1, posBand z.2) :=
    stripFrame_low a (d.hillProfile_span s).smooth
      (d.hillProfile_out s (hz.trans (le_abs_self _))).le
  exact (gaugePull_mono low).trans (pullField_comp (insertedProfile_pos_localDiffeoAt Y z).smoothAt
      smoothAt_fst _)

abbrev collarPullback (M : Manifold.Collars.OrientedBody Y.toOpenManifold)
    (a : Field (Inner (sidePiece M))) :=
  gaugePull (Y.toOpenManifold.prod openUnitInterval) M.manifold.innerCollar 1 a

def ProductNearBoundary (r : ℝ) (x : SideTangle M p) :=
  ∀ z, z.2.val < r → collarPullback M x.field z = constantParam openUnitInterval
    (boundaryOfBeads p).field z

variable {r : ℝ} {H : Movie K x x'} {G : Movie K y y'}

lemma productNearBoundary_some (x : SideTangle M p) : ∃ r > 0, ProductNearBoundary r x :=
  let ⟨r, h⟩ := x.collar
  ⟨r.val, r.property.1, h⟩

lemma FixedNearBoundary.mono (h : FixedNearBoundary r H) {r'} (le : r' ≤ r) :
    FixedNearBoundary r' H :=
  ⟨fun z t hz => h.hasProfile z t (hz.trans_le le), fun i hi => le.trans (h.avoidsMarks i hi)⟩

lemma FixedNearBoundary.finish (h : FixedNearBoundary r H) : ProductNearBoundary r x' :=
  fun z hz => (Movie.endCondition H).sample_finish (strip_here (sidePiece M) z).smoothAt
    (.of_forall fun _ => h.hasProfile z _ hz)

lemma fixedNearBoundary_some (H : Movie K x x') : ∃ r > 0, FixedNearBoundary r H := by
  obtain ⟨r, hr, clear⟩ := productNearBoundary_some x
  obtain ⟨v, off⟩ := (nearBoundary_tends (sidePiece M)).eventually (Movie.endCondition H).off
  have dry :
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ H.val.labeledGerms, t ≤ (sidePiece M).interiorDepth i.center.1 :=
    (eventually_all_finite (I := {i | i ∈ H.val.labeledGerms}) (List.finite_toSet _)).mpr
      (fun i _ => eventually_le_nhds ((sidePiece M).interiorDepth_pos i.center.1))
  obtain ⟨u, ⟨ur, uv, dry⟩, hu⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds
      ((eventually_le_nhds hr).and ((eventually_le_nhds v.property.1).and dry))).and
      (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  refine ⟨u, hu, ?_, dry⟩
  intro z t hz
  exact (sample_mono (off z (hz.trans_le uv) t)).trans
    ((sample_pause (strip_here (sidePiece M) z).smoothAt _).trans
      (pause_cancel.mpr (clear z (hz.trans_le ur))))

lemma ShiftedMovie.extend (ha : ShiftedMovie a s d H G) (buf : FixedNearBoundary r H)
    {z} (hz : z.2.val < r) (t) :
    sample (Y.toOpenManifold.prod openUnitInterval) M.manifold.innerCollar G.val.field (z, t) =
      pause (SeamNormalization.insertedProfile a s d) (z, t) := by
  rcases lt_or_ge z.2.val d.val with h|h
  · exact ha.insertedProfile z t h
  apply Eq.trans (sample_mono
    (ha.out _ t (h.trans_eq ((sidePiece M).interiorDepth_innerCollar ..).symm)))
  rw [buf.hasProfile z t hz, pause_cancel, insertedProfile_out a s d (by linarith [d.pos])]

lemma FixedNearBoundary.idle (buf : FixedNearBoundary r H) {w : SideTangle M p}
    (hw : ProductNearBoundary r w)
    {z} (hz : (sidePiece M).interiorDepth z < r) (hz' : (sidePiece M).interiorDepth z < 1) (t) :
    H.val.field (z, t) = still w (z, t) := by
  obtain ⟨v, t', rfl⟩ := (sidePiece M).interiorDepth_low hz'
  rw [(sidePiece M).interiorDepth_innerCollar] at hz
  exact (sample_cancel (strip_here (sidePiece M) (v, t'))).mp
    ((buf.hasProfile _ _ hz).trans
      ((sample_pause (strip_here (sidePiece M) _).smoothAt _).trans
        (pause_cancel.mpr (hw _ hz))).symm)

namespace CompressesCollar

variable {u : Unary (sideBoundary M p) (sideBoundary M q)}

lemma germ (hu : CompressesCollar d u) {z} (hz : d.val < (sidePiece M).interiorDepth z) :
    (u.placements ()).f =ᶠ[𝓝 z] id :=
  ((sidePiece M).interiorDepth_continuous.continuousAt.eventually
    (eventually_ge_nhds hz)).mono fun _ hv => hu.fixes _ hv

private lemma pin_fixed (i : LabeledGerm K (CylinderMovie.cylinder (sidePiece M)))
    (hi : LabeledGerm.Fits i H.val.w)
    (f : (CylinderMovie.cylinder (sidePiece M)).X → (CylinderMovie.cylinder (sidePiece M)).X)
    (hf : f =ᶠ[𝓝 i.center] id) :
    LabeledGerm.map (CylinderMovie.cylinder (sidePiece M)) f i = i := by
  obtain ⟨c, e, hc, _⟩ := hi
  refine LabeledGerm.ext ?_ rfl
  change ChartGerm.map f i.chartGerm = i.chartGerm
  rw [← e]
  have k : i.center = c 0 := congrArg ChartGerm.center e.symm
  rw [k] at hf
  exact ChartGerm.mk_eq.mpr (hf.comp_tendsto (show LocalDiffeoAt (TangleCategory.Euclidean 4)
        (Ambient (sidePiece M)) c 0 from hc.regular).smoothAt.continuous)

variable [HasMovieOperations]

lemma marks (hu : CompressesCollar d u) (hr : d.val < r) (buf : FixedNearBoundary r H) :
    (placeUnary u H).val.labeledGerms = H.val.labeledGerms := by
  rw [(placeUnary_spec u H).pins]
  apply Eq.trans _ (List.map_id _)
  apply List.map_congr_left
  intro i hi
  refine pin_fixed (H := H) i ((Movie.admissible H).fits i hi) _ ?_
  have e := hu.germ (hr.trans_le (buf.avoidsMarks i hi))
  exact (e.comp_tendsto (continuous_fst.continuousAt (x := i.center))).mono
    (fun _ h => Prod.ext h rfl)

lemma sample_plant (hu : CompressesCollar d u) (H : Movie K x x') :
    sample (Inner (sidePiece M)) (u.placements ()).f (placeUnary u H).val.field = H.val.field := by
  have h := (placeUnary_spec u H).field
  rw [hu.phase] at h
  exact h

omit [HasMovieOperations] in
lemma read_act (hu : CompressesCollar d u) (w : SideTangle M p) :
    gaugePull (Inner (sidePiece M)) (u.placements ()).f 1 (applyUnary u w).field = w.field := by
  have h := u.pull_insert (fun _ => w) ()
  rw [hu.phase] at h
  exact h

omit [HasMovieOperations] in
lemma sample_act (hu : CompressesCollar d u) (w : SideTangle M p) :
    sample (Inner (sidePiece M)) (u.placements ()).f (still (applyUnary u w)) = still w := by
  funext ⟨z, t⟩
  rw [still, ← pause, sample_pause (place_here (u.placements ()) z).smoothAt, hu.read_act]

variable {w : SideTangle M p}

lemma outer (hu : CompressesCollar d u) (H : Movie K x x')
    {z} (hz : d.val < (sidePiece M).interiorDepth z) (t) :
    (placeUnary u H).val.field (z, t) = H.val.field (z, t) := by
  have e := sample_germ (t := t) (A := Inner (sidePiece M)) (B := Inner (sidePiece M))
    (hu.germ hz) (placeUnary u H).val.field
  rw [hu.sample_plant, sample_id] at e
  exact e.symm

lemma inner (hu : CompressesCollar d u) (hr : d.val < r) (buf : FixedNearBoundary r H)
    (hw : ProductNearBoundary r w) {z} (hz : (sidePiece M).interiorDepth z ≤ d.val) (t) :
    (placeUnary u H).val.field (z, t) = still (applyUnary u w) (z, t) := by
  by_cases h : z ∈ range (u.placements ()).f
  · obtain ⟨z, rfl⟩ := h
    have hz' : (sidePiece M).interiorDepth z ≤ d.val := by
      by_contra! k
      rw [hu.fixes z k.le] at hz
      exact k.not_ge hz
    apply (sample_cancel (place_here (u.placements ()) z)).mp
    rw [hu.sample_plant, hu.sample_act]
    exact buf.idle hw (hz'.trans_lt hr) (hz'.trans_lt d.lt_one) _
  exact (placeUnary_spec u H).out w h

/-- Applying the step at width d to **any** buffered movie. -/
lemma extends_shift (hu : CompressesCollar d u) (hr : d.val < r) (buf : FixedNearBoundary r H)
    (hw : ProductNearBoundary r w) (hs : ShiftedTangle a s d w (applyUnary u w)) :
    ShiftedMovie a s d H (placeUnary u H) where
  marks := hu.marks hr buf
  insertedProfile := by
    intro z t hz
    have k : (sidePiece M).interiorDepth (M.manifold.innerCollar z) ≤ d.val :=
      ((sidePiece M).interiorDepth_innerCollar ..).trans_le hz.le
    exact (sample_mono (hu.inner hr buf hw k t)).trans
      ((sample_pause (strip_here (sidePiece M) z).smoothAt _).trans
        (pause_cancel.mpr (hs.insertedProfile z hz)))
  out := by
    intro z t hz
    rcases hz.eq_or_lt with e|k
    · rw [hu.inner hr buf hw e.ge, buf.idle hw (e ▸ hr) (e ▸ d.lt_one)]
      exact pause_cancel.mpr (hs.out _ hz)
    exact hu.outer H k t

lemma advance_finish (hu : CompressesCollar d u) (hr : d.val < r) (buf : FixedNearBoundary r H)
    (hs : ShiftedTangle a s d x' (applyUnary u x')) :
    ShiftedMovie a s d H (placeUnary u H) :=
  hu.extends_shift hr buf buf.finish hs

end CompressesCollar

end

end OAI.Geometry.Skein.SeamNormalization

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open OAI.Geometry.Skein.CupCap
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
open SeamAction
variable {P Q : BoundaryPiece Y} {p q : SurfacePoints h Y}
  {a : SeamNormalization.CylinderTangle p q}

variable {s : SmoothCutoff} {d : Depth} {b : ℝ × ℝ → ℝ} {S : Cutting P Q}

abbrev sidePullback (S : Cutting P Q) (i : Bool)
    (x : DecoratedTangle (site (closedSite h S.whole))) :=
  gaugePull (Inner ((S.boundaryPiece i).sideChamber i)) (S.insert i).f 1 x.field

lemma sideLocalDiffeoAt (Y : Manifold.Collars.OrientedManifold 2) (i : Bool) (z) :
    LocalDiffeoAt (Y.toOpenManifold.prod openUnitInterval) (TangleCategory.cylinder Y)
      (Prod.map id (signed i)) z := by
  cases i
  · exact insertedProfile_neg_localDiffeoAt Y z
  exact insertedProfile_pos_localDiffeoAt Y z

lemma sideSlab (S : Cutting P Q) (h : PhaseMode) (i : Bool)
    {r} (hr : r ≤ 1) (z) :
    (S.insert i).f z ∈ slab (S.seam h) r ↔
      ((S.boundaryPiece i).sideChamber i).interiorDepth z < r := by
  constructor
  · rintro ⟨⟨v, t⟩, ht, e⟩
    change |t.val| < r at ht
    obtain ⟨u, rfl, rfl⟩ := S.insert_run e.symm
    rw [abs_signed] at ht
    exact lt_of_eq_of_lt (((S.boundaryPiece i).sideChamber i).interiorDepth_innerCollar _ _) ht
  · intro hz
    obtain ⟨v, u, rfl⟩ := ((S.boundaryPiece i).sideChamber i).interiorDepth_low (hz.trans_le hr)
    rw [Manifold.Collars.CollaredPiece.interiorDepth_innerCollar] at hz
    exact ⟨(v, signed i u), (abs_signed ..).trans_lt hz, (S.insert_collarMap ..).symm⟩

lemma signed_insertedProfile (a : SeamNormalization.CylinderTangle p q) (s : SmoothCutoff)
    (d : Depth) (i : Bool) :
    gaugePull (Y.toOpenManifold.prod openUnitInterval) (B := TangleCategory.cylinder Y)
      (Prod.map id (signed i)) 1
      (stripFrame a (d.hillProfile s)) = insertedProfile a s d := by
  cases i
  · exact insertedProfile_neg ..
  rfl

lemma sideTangle_sidePullback (S : Cutting P Q) (i : Bool)
    (x : DecoratedTangle (site (closedSite h S.whole))) :
    collarPullback ((S.boundaryPiece i).sideCell i) (sidePullback S i x) =
      gaugePull (Y.toOpenManifold.prod openUnitInterval) (B := TangleCategory.cylinder Y)
        (Prod.map id (signed i)) 1
        (bandPullback (S.seam h) x.field) := by
  funext z

  exact ((pullField_comp (strip_here ((S.boundaryPiece i).sideChamber i) z).smoothAt
      (place_here (S.insert i) _).smoothAt x.field).trans
    (gaugePull_germ x.field (.of_forall fun _ => S.insert_collarMap _ _ _) rfl)).trans
      (pullField_comp (sideLocalDiffeoAt Y i z).smoothAt (band_here' (S.seam h) _).smoothAt x.field).symm

namespace SeamMovie

lemma shiftedTangle {x y : DecoratedTangle (site (closedSite h S.whole))} {F : Movie K x y}
    (hF : SeamMovie (S.seam h) a d b F) (hb : SweepLift s d b)
    (i : Bool)
    {u : SideTangle ((S.boundaryPiece i).sideCell i) p}
    {v : SideTangle ((S.boundaryPiece i).sideCell i) q}
    (hx : sidePullback S i x = u.field) (hy : sidePullback S i y = v.field) :
    ShiftedTangle a s d u v := by
  constructor
  · intro z hz
    rw [← hy, ← collarPullback, sideTangle_sidePullback, ← signed_insertedProfile a s d i]
    exact gaugePull_mono (hF.finish hb _ ((abs_signed ..).trans_lt hz))
  · intro z hz
    rw [← hx, ← hy]
    exact gaugePull_mono (hF.finish_out (mt (sideSlab S h i d.lt_one.le z).mp (not_lt_of_ge hz)))

variable {c : Gluing}
variable {w : EnhancedSewing.PhasedTangle (endAt P.neg p)}
  {e : EnhancedSewing.PhasedTangle (endAt Q.cell p)}
variable {w' : EnhancedSewing.PhasedTangle (endAt P.neg q)}
  {e' : EnhancedSewing.PhasedTangle (endAt Q.cell q)}
variable {F : Movie K (decoratedTangle (c.join S.split p w e))
    (decoratedTangle (c.join S.split q w' e'))}

lemma east (hF : SeamMovie (S.seam h) a d b F) (hb : SweepLift s d b) :
    ShiftedTangle a s d (decoratedTangle e) (decoratedTangle e') :=
  hF.shiftedTangle hb true (c.restrict_right ..) (c.restrict_right ..)

end SeamMovie

end

end OAI.Geometry.Skein.SeamNormalization
