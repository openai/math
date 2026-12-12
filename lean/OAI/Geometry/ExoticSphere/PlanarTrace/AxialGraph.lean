import OAI.Geometry.ExoticSphere.PlanarTrace.RibbonExpansion

/-!
Oriented axial graphs specify the framing and coloring of a local replacement.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

lemma zero_span : (0 : ℝ) ∈ axialInterval := ⟨by norm_num, by norm_num⟩

def axisOrientation (p : Bool) :=
  if p then Manifold.Orientation.realOrientation else Manifold.Orientation.realOrientation.neg

lemma backward_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation.neg (fun t : ℝ => -t) :=
  Manifold.Orientation.negative_real contDiff_id.neg fun _ => by simp

structure Graph where
  y : ℝ → ℝ
  z : ℝ → ℝ
  smoothY : ∀ t ∈ axialInterval, SmoothAt R R y t
  smoothZ : ∀ t ∈ axialInterval, SmoothAt R R z t
  narrow : ∀ t ∈ axialInterval, Narrow (y t, z t)

namespace Graph
variable (g : Graph)

def center (t : ℝ) := (g.y t, g.z t)

def axis (t) := axisPoint t (g.center t)

def onGraph (x : Solid) := lateralOf x = g.center (axisCoord x)

lemma axis_onGraph (t) : g.onGraph (g.axis t) := rfl

lemma onGraph_eq {x} (m : g.onGraph x) : x = g.axis (axisCoord x) :=
  congrArg (axisPoint _) m

lemma axis_mem {t} (i : t ∈ axialInterval) : g.axis t ∈ barrel :=
  (g.narrow _ i).mem_cylinder i

lemma smooth {t} (i : t ∈ axialInterval) : SmoothAt R ambientSpace g.axis t :=
  (smoothAt_id.pair (g.smoothY _ i)).pair (g.smoothZ _ i)

lemma imm {t} (i : t ∈ axialInterval) : ImmersionAt R ambientSpace g.axis t :=
  ⟨g.smooth i, (CompatibleOrientation.leftInverse_linear (smoothAt_axisCoord _)
        (g.smooth i) .rfl).injective⟩

def normalCoords (x : Solid) := radial x - radial (g.axis (axisCoord x))

def orientedNormal (p : Bool) : Solid → Skein.Euclidean 2 :=
  if p then g.normalCoords else flipUnit ∘ g.normalCoords

lemma normalCoords_zero (t) : g.normalCoords (g.axis t) = 0 := sub_self _

lemma orientedNormal_zero (p t) : g.orientedNormal p (g.axis t) = 0 := by
  cases p
  · change flipUnit _ = _
    rw [g.normalCoords_zero, map_zero]
  exact g.normalCoords_zero _

def velocity (t) := axisPoint 1 (deriv g.y t, deriv g.z t)

lemma velocity_eq {t} (i : t ∈ axialInterval) :
    derivAt R ambientSpace g.axis t (1 : ℝ) = g.velocity t := by
  erw [(smoothAt_id.pair (g.smoothY _ i)).d_pair (g.smoothZ _ i), smoothAt_id.d_pair
      (g.smoothY _ i),
    d_id, d_self, d_self]
  rfl

variable {g} {t : ℝ}

lemma smooth_normalCoords (s : SmoothAt R ambientSpace g.axis t) :
    SmoothAt ambientSpace (TangleCategory.Euclidean 2) g.normalCoords (g.axis t) :=
  (smoothAt_radial _).sub (((smoothAt_axisCoord (g.axis t)).comp_smoothMap s).comp_smoothMap
      (smoothAt_radial _))

lemma d_normalCoords (s : SmoothAt R ambientSpace g.axis t) (v : Solid) :
    derivAt ambientSpace (TangleCategory.Euclidean 2) g.normalCoords (g.axis t) v =
      radial v - axisCoord v • radial (derivAt R ambientSpace g.axis t (1 : ℝ)) := by
  let x := g.axis t
  have k := s.comp_smoothMap (smoothAt_radial _)
  erw [(smoothAt_radial x).d_sub ((smoothAt_axisCoord x).comp_smoothMap k),
    sub_apply, d_radial, k.d_comp (smoothAt_axisCoord x),
    ContinuousLinearMap.comp_apply, d_axisCoord]
  nth_rw 1 [← smul_eq_mul _ (1 : ℝ) |>.trans (mul_one (axisCoord v))]
  erw [map_smul, (smoothAt_radial _).d_comp s, ContinuousLinearMap.comp_apply, d_radial]

lemma positive_chart (s : SmoothAt R ambientSpace g.axis t) :
    Manifold.Orientation.PreservesOrientationAt spaceOrientation pairWind
      (fun x => (axisCoord x, g.normalCoords x)) (g.axis t) := by
  let x := g.axis t
  erw [((smoothAt_axisCoord x).pair (smooth_normalCoords s)).positive_iff,
    (smoothAt_axisCoord x).d_pair (smooth_normalCoords s), PositiveNormalForm.tubular_val]
  have h :=
    ((smoothAt_axisCoord x).pair (smoothAt_radial x)).positive_iff.mp (Disk.CouponChart.axisCoordRadial_pos.pointwise x)
  rw [(smoothAt_axisCoord x).d_pair (smoothAt_radial x), PositiveNormalForm.tubular_val] at h
  obtain ⟨u, e⟩ := h.bij.2 ((0 : ℝ), -radial (derivAt R ambientSpace g.axis t (1 : ℝ)))
  refine (h.pivot ambientSpace.atlas.dim (derivAt ambientSpace R axisCoord x) u ?_).1.mpr ?_
  · intro v
    rw [e]
    let a : ℝ := derivAt ambientSpace R axisCoord x v
    let b : Skein.Euclidean 2 := derivAt ambientSpace (TangleCategory.Euclidean 2) radial x v
    refine Prod.ext ?_ ?_
    · change a = a + a • (0 : ℝ)
      simp
    change derivAt ambientSpace (TangleCategory.Euclidean 2) g.normalCoords x v = b +
      a • (-radial _)
    unfold b a
    erw [d_radial, d_axisCoord, Graph.d_normalCoords s, smul_neg, ← sub_eq_add_neg]
  erw [show derivAt ambientSpace R axisCoord x u = 0 from congrArg Prod.fst e, add_zero]; exact one_pos

lemma headed_normalCoords (s : SmoothAt R ambientSpace g.axis t) :
    CompatibleOrientation Manifold.Orientation.realOrientation spaceOrientation
      (derivAt ambientSpace (TangleCategory.Euclidean 2) g.normalCoords) g.axis t := by
  refine (CompatibleOrientation.leftInverse_iff (smoothAt_axisCoord _) s .rfl
      (smooth_normalCoords s) rfl ?_).mpr (positive_chart s)
  have e := (smooth_normalCoords s).d_comp s
  erw [show g.normalCoords ∘ g.axis = _ from funext (g.normalCoords_zero), d_const] at e
  exact DFunLike.congr_fun e.symm

lemma smooth_oriented (p) (s : SmoothAt R ambientSpace g.axis t) :
    SmoothAt ambientSpace (TangleCategory.Euclidean 2) (g.orientedNormal p) (g.axis t) ∧
      CompatibleOrientation (axisOrientation p) spaceOrientation (derivAt ambientSpace
          (TangleCategory.Euclidean 2) (g.orientedNormal p)) g.axis t := by
  cases p
  · refine ⟨(smooth_normalCoords s).post _ flipUnit.contDiff _, ?_⟩
    erw [CompatibleOrientation, (smooth_normalCoords s).d_post flipUnit.toContinuousLinearMap]
    exact (headed_normalCoords s).ribbonFamily.adjust_neg (by rw [flip_det]; norm_num)
  exact ⟨smooth_normalCoords s, headed_normalCoords s⟩

end Graph

/-- A supported banding in this shape. -/
structure SupportedOnGraph (g : Graph) (w : BarrelFrame) : Prop where
  regular : ∀ x ∈ barrel, RegularFrameAt ambientSpace w x
  germ : ∀ᶠ x in 𝓝ˢ barrel, x ∈ TangleCategory.support w ↔ g.onGraph x

namespace SupportedOnGraph
variable {g : Graph} {w : BarrelFrame} (h : SupportedOnGraph g w)
  {t : ℝ} {x : Solid} {p : Bool}
include h

lemma at_point (i : x ∈ barrel) : x ∈ TangleCategory.support w ↔ g.onGraph x :=
  (h.germ.filter_mono (nhds_le_nhdsSet i)).self_of_nhds

lemma mem (i : t ∈ axialInterval) : g.axis t ∈ trimmedSupport w :=
  ⟨g.axis_mem i, (h.at_point (g.axis_mem i)).mpr (g.axis_onGraph _)⟩

lemma near (i : t ∈ axialInterval) : ∀ᶠ u in 𝓝 t, g.axis u ∈ TangleCategory.support w :=
  ((g.smooth i).continuous.eventually
    (h.germ.filter_mono (nhds_le_nhdsSet (g.axis_mem i)))).mono
    fun _ k => k.mpr (g.axis_onGraph _)

lemma coords_on_boundary (i : x ∈ rim) (s : x ∈ TangleCategory.support w) :
    Narrow (lateralOf x) ∧ ∃ r, axisCoord x = PlanarTrace.sign r :=
  have n : Narrow (lateralOf x) := by
    rw [show lateralOf x = _ from (h.at_point i.1).mp s]
    exact g.narrow _ (axle_mem i.1)
  ⟨n, axialCoord_at_boundary n i⟩

lemma straightAtEnds (ends : ∀ r, ∀ᶠ t in 𝓝 (PlanarTrace.sign r), g.center t =
      g.center (PlanarTrace.sign r)) :
    TransverseBoundary w := by
  intro x i s
  obtain ⟨n, r, e⟩ := h.coords_on_boundary i s
  have a := (h.at_point i.1).mp s
  have z := ends r
  rw [← e] at z
  refine ⟨n, ?_⟩
  filter_upwards [continuous_axisCoord.continuousAt.eventually z,
    h.germ.filter_mono (nhds_le_nhdsSet i.1)] with y z u
  change g.center (axisCoord y) = _ at z
  change y ∈ TangleCategory.support w ↔ _ at u
  refine u.trans ?_
  erw [Graph.onGraph, z, ← (show lateralOf x = _ from a)]
  exact ⟨Prod.mk.inj, fun a => Prod.ext a.1 a.2⟩

lemma heading (i : t ∈ axialInterval) :
    ∃ p, CompatibleOrientation (axisOrientation p) spaceOrientation w g.axis t :=
  (CompatibleOrientation.cases Manifold.Orientation.realOrientation spaceOrientation
      (h.regular _ (g.axis_mem i)) (g.imm i) (h.near i)).elim
    (fun a => ⟨true, a⟩) (fun a => ⟨false, a⟩)

lemma all (i : t ∈ axialInterval) (a : CompatibleOrientation (axisOrientation p) spaceOrientation w
      g.axis t) :
    ∀ u ∈ axialInterval, CompatibleOrientation (axisOrientation p) spaceOrientation w g.axis u :=
  a.extend isPreconnected_Icc i (fun _ j => h.regular _ (g.axis_mem j))
    (fun _ => g.imm) (fun _ => h.near)

lemma definesFrameNearCylinder (i : t ∈ axialInterval)
    (a : CompatibleOrientation (axisOrientation p) spaceOrientation w g.axis t) :
    DefinesFrameNearCylinder w (g.orientedNormal p) := by
  intro x j
  have k := axle_mem j
  have b := (h.all i a _ k).near (h.regular _ (g.axis_mem k)) (g.smooth k) (h.near k)
  filter_upwards [h.germ.filter_mono (nhds_le_nhdsSet j),
    continuous_axisCoord.continuousAt.eventually (b.and (g.smooth k).near)]
    with y e ⟨c, s⟩ m
  rw [g.onGraph_eq (e.mp m)]
  exact ⟨(Graph.smooth_oriented p s).1, g.orientedNormal_zero p _, c.sameNormalOrientation
      (Graph.smooth_oriented p s).2⟩

end SupportedOnGraph

variable {g : Graph} {M : OpenManifold 3} {o : Orientation.Field M} {c : Chart o} {v w : Frame M}
  {q : M.X → Skein.Euclidean 2}

lemma SupportedOnGraph.read (t : CompactFraming M w)
    (s : ∀ᶠ x in 𝓝ˢ barrel, c.f x ∈ TangleCategory.support w ↔ g.onGraph x) :
    SupportedOnGraph g (c.read w) :=
  ⟨fun _ i => (c.regular i).pull (t.frameRegularity _),
    eventually_nhdsSet_iff_forall.mpr fun _ i =>
      ((c.regular i).near.and (s.filter_mono (nhds_le_nhdsSet i))).mono
        fun _ h => h.1.supp_iff.trans h.2⟩

lemma SupportedOnGraph.congr (s : SupportedOnGraph g (c.read v)) (t : CompactFraming M w)
    (e : TangleCategory.support v = TangleCategory.support w) :
    SupportedOnGraph g (c.read w) :=
  ⟨fun _ i => (c.regular i).pull (t.frameRegularity _),
   ((support_read_congr (c := c) e).symm.and s.germ).mono
    fun _ h => (Iff.of_eq h.1).trans h.2⟩

lemma read_frameFunction {x} (i : LocalDiffeoAt ambientSpace M c.f x) (m : x ∈ TangleCategory.support (c.read w))
    (h : DefiningMap M w q) {k} (e : q ∘ c.f =ᶠ[𝓝 x] k) :
    c.read w x = derivAt ambientSpace (TangleCategory.Euclidean 2) k x := by
  have p := h _ (i.supp_iff.mp m)
  rw [← d_congr e, p.smoothAt.d_comp i.smoothAt, p.jet]
  rfl

structure CanonicalFraming (g : Graph) (p : Bool) (w : BarrelFrame) :
    Prop extends SupportedOnGraph g w where
  frame : ∀ᶠ t in 𝓝ˢ axialInterval,
    w (g.axis t) = derivAt ambientSpace (TangleCategory.Euclidean 2) (g.orientedNormal p) (g.axis t)

lemma SupportedOnGraph.canonicalFraming (s : SupportedOnGraph g (c.read w)) (h : DefiningMap M w q)
    {p}
    (e : ∀ t ∈ axialInterval, q ∘ c.f =ᶠ[𝓝 (g.axis t)] g.orientedNormal p) :
    CanonicalFraming g p (c.read w) := by
  refine ⟨s, eventually_nhdsSet_iff_forall.mpr fun t i => ?_⟩
  filter_upwards [s.near i, (g.smooth i).continuous.eventually
      ((c.regular (g.axis_mem i)).near.and (e t i).eventually_nhds)] with x m l
  exact read_frameFunction l.1 m h l.2

lemma tangent_rises {w : BarrelFrame} {t : ℝ} {f : ℝ → Solid}
    (h : CompatibleOrientation Manifold.Orientation.realOrientation spaceOrientation w f t)
      {v : Solid}
    (e : derivAt R ambientSpace f t (1 : ℝ) = v) :
    Rises spaceOrientation w (f t) v := by
  have l : ContinuousLinearMap.toSpanSingleton ℝ v = derivAt R ambientSpace f t := by
    refine ContinuousLinearMap.ext fun x => ?_
    change x • v = _
    erw [← e, ← map_smul, smul_eq_mul, mul_one]
    rfl
  rw [Rises, l]
  obtain ⟨k, b, j, z⟩ := h.ribbonFamily
  rw [PositiveNormalForm.tubular_val] at z
  refine ⟨k, b, j, ?_⟩
  rw [PositiveNormalForm.tubular_val]
  exact z

lemma CanonicalFraming.at_tip {w p} (h : CanonicalFraming g p w) {t} (i : t ∈ axialInterval) :
    w (g.axis t) = derivAt ambientSpace (TangleCategory.Euclidean 2) (g.orientedNormal p)
      (g.axis t) :=
  (h.frame.filter_mono (nhds_le_nhdsSet i)).self_of_nhds

lemma CanonicalFraming.head {w p} (h : CanonicalFraming g p w) {t} (i : t ∈ axialInterval) :
    CompatibleOrientation (axisOrientation p) spaceOrientation w g.axis t :=
  (Graph.smooth_oriented p (g.smooth i)).2.frame (h.at_tip i).symm

def axisGraph : Graph :=
  ⟨fun _ => 0, fun _ => 0, fun _ _ => smoothAt_const _, fun _ _ => smoothAt_const _,
      fun _ _ => narrow_zero⟩

lemma normalCoords_axisGraph : axisGraph.normalCoords = radial := by
  funext x; simp [Graph.normalCoords, Graph.axis, Graph.center, axisPoint, axisGraph, radial, zip2_zero]

lemma derivative_spine (t) : derivAt R ambientSpace spine t (1 : ℝ) = spine 1 := by
  erw [(smoothAt_id.pair (smoothAt_const (B := R) 0)).d_pair (smoothAt_const (B := R) 0),
    smoothAt_id.d_pair (smoothAt_const (B := R) 0), d_const, d_id]
  rfl

lemma flip_zip (a b) : flipUnit (zip2 (a, b)) = zip2 (a, -b) := by simp [flipUnit]

lemma axisGraph_d (p x v) :
    derivAt ambientSpace (TangleCategory.Euclidean 2) (axisGraph.orientedNormal p) x v =
      Boundary.signedFrame p (normalCoords v) := by
  cases p
  · change derivAt ambientSpace (TangleCategory.Euclidean 2) (flipUnit ∘ axisGraph.normalCoords) x
      v = _
    erw [normalCoords_axisGraph, (smoothAt_radial x).d_post flipUnit.toContinuousLinearMap,
      ContinuousLinearMap.comp_apply, d_radial]
    change flipUnit _ = _
    simp [radial, flip_zip, Boundary.signedFrame_apply, normalCoords, zip2_fst, zip2_snd]
  change derivAt ambientSpace (TangleCategory.Euclidean 2) axisGraph.normalCoords x v = _
  rw [normalCoords_axisGraph, d_radial, radial_baton]

lemma axisGraph_rises {w : BarrelFrame} {p}
    (h : CompatibleOrientation (axisOrientation p) spaceOrientation w spine 0) :
    Rises spaceOrientation w (spine 0) (spine (PlanarTrace.sign p)) := by
  cases p
  · have n := backward_pos.pointwise 0
    have z : -(0 : ℝ) = 0 := neg_zero
    have s : SmoothAt R ambientSpace spine (-(0 : ℝ)) := axisGraph.smooth (z.symm ▸ zero_span)
    have a := CompatibleOrientation.pre (f := spine) (o := spaceOrientation) (w := w) (by erw [z]; exact h) s n
    have eq : derivAt R R (fun t : ℝ => -t) 0 (1 : ℝ) = (-1 : ℝ) := by
      erw [d_self]
      change deriv (fun t : ℝ => -t) 0 = _
      simp
    have d' : derivAt R ambientSpace (spine ∘ fun t : ℝ => -t) 0 (1 : ℝ) = spine (-1) := by
      erw [s.d_comp (LocalDiffeoAt.smoothAt n.regular), ContinuousLinearMap.comp_apply, eq, map_neg,
          derivative_spine]
      exact Prod.ext (Prod.ext rfl neg_zero) neg_zero
    have k := tangent_rises a d'
    erw [Function.comp_apply, z] at k
    exact k
  exact tangent_rises h (derivative_spine 0)

lemma CanonicalFraming.spectate {p w} (h : CanonicalFraming axisGraph p w) :
    AxialStrand (some p) w := by
  refine ⟨fun _ i => (h.at_point i).trans ⟨fun h => ⟨p, rfl, h⟩, fun ⟨_, _, e⟩ => e⟩, ?_⟩
  rintro _ e
  cases e
  filter_upwards [h.frame] with x a v
  exact (DFunLike.congr_fun a v).trans (axisGraph_d ..)

variable [T2Space M.X] [SecondCountableTopology M.X]

lemma SupportedOnGraph.exists_canonicalFraming (s : SupportedOnGraph g (c.read w))
    (t : CompactFraming M w) :
    ∃ p v, CompactFraming M v ∧ SameOrientation w v ∧ CanonicalFraming g p (c.read v) := by
  obtain ⟨p, h⟩ := s.heading zero_span
  obtain ⟨q, d', e⟩ := (s.definesFrameNearCylinder zero_span h).single t
  obtain ⟨j, b, u⟩ := d'.frameOfFunction_compatible t
  exact ⟨p, _, j, b, (s.congr j b.supp).canonicalFraming u
    (fun _ i => e.filter_mono (nhds_le_nhdsSet (g.axis_mem i)))⟩

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
