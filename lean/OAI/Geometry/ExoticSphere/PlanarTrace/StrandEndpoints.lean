import OAI.Geometry.ExoticSphere.Disk.BarrelBoundary
import OAI.Geometry.Skein.FramedCurve.OrientedLoops

/-!
Trimming a planar strand to a cylinder determines its endpoint order and transverse widths.
-/

/-! ## Tracing headed planar strands trimmed by a barrel -/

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

def sign (p : Bool) : ℝ := if p then 1 else -1

def endParam (e : Bool) : ℝ := if e then 1 else 0

lemma sign_abs (p) : |sign p| = 1 := by cases p <;> simp [sign]

lemma sign_cancel (p : Bool) (x : ℝ) : sign p * (sign p * x) = x := by
  cases p <;> simp [sign]

lemma sign_inj : Injective sign := by rintro (_|_) (_|_) <;> norm_num [sign]

lemma endParam_seg (e : Bool) : endParam e ∈ seg := by cases e; exact seg_zero; exact seg_one

lemma ends_edge {x : ℝ} : x ∈ CurveShape.edge.ends ↔ ∃ e, endParam e = x := by
  simp [CurveShape.ends, endParam, eq_comm]

def strandOrientation (p : Bool) :=
  if p then Manifold.Orientation.realOrientation else Manifold.Orientation.realOrientation.neg

lemma strandOrientation_line (p : Bool) (a t : ℝ) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      (strandOrientation p) (fun x => a + sign p * (x - t)) := by
  cases p
  · exact Manifold.Orientation.negative_real (by fun_prop) (by simp [sign])
  · exact Manifold.Orientation.positive_real (by fun_prop) (by simp [sign])

structure Endpoint where
  side : Bool
  y : ℝ
  bound : |y| < 1

namespace Endpoint

def line (b : PlanarTrace.Endpoint) (x : ℝ) : Solid := ((x, b.y), 0)

def point (b : PlanarTrace.Endpoint) : Solid := b.line (sign b.side)

lemma injective : Injective point := by
  rintro ⟨s, y, _⟩ ⟨t, z, _⟩ e
  obtain rfl := sign_inj (congrArg axisCoord e)
  obtain rfl : y = z := congrArg (fun p : Solid => p.1.2) e
  rfl

variable (b : PlanarTrace.Endpoint)

def aligned (e : Bool) := (e == b.side)

def axialCoord (e : Bool) (x : ℝ) := sign b.side + sign (b.aligned e) * (x - endParam e)

def parametrization (e : Bool) : ℝ → Solid := b.line ∘ b.axialCoord e

lemma endParam_parametrization (e : Bool) : b.parametrization e (endParam e) = b.point := by
  simp [parametrization, axialCoord, point]

lemma flip_parametrization (e : Bool) (x : ℝ) :
    b.parametrization (!e) (1-x) = b.parametrization e x := by
  simp only [parametrization, axialCoord, Function.comp_apply, aligned]
  congr 2
  cases b.side <;> cases e <;> simp [sign, endParam]

lemma barrel_line (x : ℝ) : b.line x ∈ barrel ↔ |x| ≤ 1 :=
  and_iff_left (show ‖zip2 (b.y, 0)‖ ≤ 1 by rw [Boundary.norm_tip]; exact b.bound.le)

lemma point_mem_boundary : b.point ∈ rim :=
  ⟨(b.barrel_line _).mpr (sign_abs _).le,
    fun h => (sign_abs _).not_lt h.1⟩

lemma imm_line (x) : ImmersionAt R ambientSpace b.line x := by
  have s : SmoothAt R ambientSpace b.line x :=
    (smoothAt_id.pair (smoothAt_const (B := R) b.y)).pair (smoothAt_const (B := R) _)
  exact ⟨s, (CompatibleOrientation.leftInverse_linear (smoothAt_axisCoord _) s .rfl).injective⟩

lemma orientation (e) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      (strandOrientation (b.aligned e)) (b.axialCoord e) :=
  strandOrientation_line _ _ _

lemma imm_parametrization (e x) : ImmersionAt R ambientSpace (b.parametrization e) x :=
  (b.imm_line _).comp (LocalDiffeoAt.immersionAt ((b.orientation e).regular x))

lemma axialCoord_near (e) :
    ∀ᶠ x in 𝓝 (endParam e),
      (|b.axialCoord e x| ≤ 1 ↔ x ∈ seg) ∧
      (|b.axialCoord e x| < 1 ↔ x ∈ seg \ CurveShape.edge.ends) := by
  cases e
  · filter_upwards [eventually_lt_nhds (show endParam false < 1 from zero_lt_one)] with x h
    unfold axialCoord aligned
    cases b.side <;> simp [sign, endParam, seg, h.le, CurveShape.ends, abs_lt, abs_le] <;>
      grind
  · filter_upwards [eventually_gt_nhds (show 0 < endParam true from zero_lt_one)] with x h
    unfold axialCoord aligned
    cases b.side <;> simp [sign, endParam, seg, h.le, CurveShape.ends, abs_lt, abs_le] <;>
      grind

end Endpoint

/-- Trimmed trace. -/
abbrev trimmedSupport (w : BarrelFrame) := barrel ∩ TangleCategory.support w

structure StraightAtEndpoint (w : BarrelFrame) (b : PlanarTrace.Endpoint) : Prop where
  local_line : ∀ᶠ x in 𝓝 b.point, x ∈ TangleCategory.support w ↔ b.line (axisCoord x) = x

structure Cuttable (w : BarrelFrame) : Prop where
  regular (x) : x ∈ barrel → RegularFrameAt ambientSpace w x
  ends (x) : x ∈ rim → x ∈ TangleCategory.support w → ∃ b : PlanarTrace.Endpoint, b.point = x ∧ StraightAtEndpoint w b

variable {w : BarrelFrame} {b : PlanarTrace.Endpoint} {x : Solid}

lemma StraightAtEndpoint.near (h : StraightAtEndpoint w b) (e : Bool) :
    ∀ᶠ t in 𝓝 (endParam e), b.parametrization e t ∈ TangleCategory.support w := by
  have c := (b.imm_parametrization e (endParam e)).continuous
  unfold ContinuousAt at c
  rw [b.endParam_parametrization] at c
  exact (c.eventually h.local_line).mono fun _ k => k.mpr rfl

local instance : T2Space ambientSpace.X := inferInstanceAs (T2Space Solid)

namespace Cuttable

lemma straightAtEndpoint (c : Cuttable w) (m : b.point ∈ TangleCategory.support w) : StraightAtEndpoint w b := by
  obtain ⟨d, e, h⟩ := c.ends _ b.point_mem_boundary m
  exact Endpoint.injective e ▸ h

lemma bore_mid (c : Cuttable w) (m : x ∈ bore) (h : x ∈ TangleCategory.support w) :
    InteriorPoint ambientSpace (trimmedSupport w) x :=
  (frameRegularity_interiorPoint (c.regular _ (bore_subset m)) h).congr (by
    filter_upwards [open_bore.mem_nhds m] with y k
    exact propext (and_iff_right (bore_subset k)).symm)

lemma nhds_parametrization (c : Cuttable w) (m : b.point ∈ TangleCategory.support w) (e : Bool) :
    map (b.parametrization e) (𝓝[seg] (endParam e)) = 𝓝[trimmedSupport w] b.point := by
  have a : LocallyEmbedded ambientSpace (TangleCategory.support w) (b.parametrization e (endParam e)) :=
    b.endParam_parametrization e ▸ (.inl (frameRegularity_interiorPoint (c.regular _ b.point_mem_boundary.1) m))
  have k := a.axis (b.imm_parametrization e _) ((c.straightAtEndpoint m).near e)
  have z : 𝓝[seg] (endParam e) = 𝓝[b.parametrization e ⁻¹' barrel] (endParam e) :=
    nhdsWithin_eq_iff_eventuallyEqSet.mpr
      ((b.axialCoord_near e).mono fun _ h => propext ((b.barrel_line _).trans h.1).symm)
  rw [z, nhdsWithin, map_inf_principal_preimage, k, b.endParam_parametrization, nhdsWithin,
      nhdsWithin,
    inf_assoc, inf_principal, inter_comm]

lemma endpoint_of_mem_boundary (c : Cuttable w) (r : x ∈ rim) (m : x ∈ TangleCategory.support w) :
    FramedCurve.Endpoint ambientSpace (trimmedSupport w) x := by
  obtain ⟨b, rfl, _⟩ := c.ends _ r m
  exact ⟨_, _, b.endParam_parametrization false, b.imm_parametrization _ _,
      seg_nhds_zero ▸ c.nhds_parametrization m false⟩

lemma endpoint_mem_boundary (c : Cuttable w) (h : FramedCurve.Endpoint ambientSpace
      (trimmedSupport w) x) :
    x ∈ rim :=
  ⟨h.mem.1, fun m => h.not_interiorPoint (c.bore_mid m h.mem.2)⟩

lemma trimmedSupport_curve (c : Cuttable w) : CompactCurve ambientSpace (trimmedSupport w) := by
  constructor
  · refine compact_barrel.of_isClosed_subset
      (isClosed_iff_frequently.mpr fun x h => ?_) inter_subset_left
    have m := isClosed_iff_frequently.mp compact_barrel.isClosed x (h.mono fun _ k => k.1)
    exact ⟨m, by_contradiction fun n =>
      h ((c.regular x m).off n |>.mono fun _ a k => a k.2)⟩
  · intro x m
    by_cases h : x ∈ bore
    · exact .inl (c.bore_mid h m.2)
    exact .inr (c.endpoint_of_mem_boundary ⟨m.1, h⟩ m.2)

lemma finite_supportedEndpoints (c : Cuttable w) : {b : PlanarTrace.Endpoint | b.point ∈ TangleCategory.support w}.Finite :=
  (c.trimmedSupport_curve.finite_endpoints.preimage Endpoint.injective.injOn).subset
    (fun b m => c.endpoint_of_mem_boundary b.point_mem_boundary m)

end Cuttable

/-- Standard unit speed near ends. -/
def StraightEnds : (j : CurveShape) → (j.dom.X → Solid) → Prop
| .loop, _ => True
| .edge, f => ∀ e, ∃ b : PlanarTrace.Endpoint, f =ᶠ[𝓝 (endParam e)] b.parametrization e

variable {j : CurveShape} {f : j.dom.X → Solid} {a : j.dom.X}

lemma straightEnds_flip (h : StraightEnds j f) : StraightEnds j (f ∘ j.flip) := by
  cases j
  case loop => trivial
  intro e
  obtain ⟨b, k⟩ := h (!e)
  rw [show endParam (!e) = CurveShape.edge.flip (endParam e) by cases e <;> simp [endParam, CurveShape.flip]] at k
  exact ⟨b, (k.comp_tendsto (CurveShape.edge.flip_here _).continuous).trans
    (Eventually.of_forall fun x => b.flip_parametrization e x)⟩

structure StrandGerm (w : BarrelFrame) (j : CurveShape) (f : j.dom.X → Solid) : Prop
    extends EmbeddedArc ambientSpace j f where
  germ : ∀ x ∈ f '' j.span, f '' j.span =ᶠ[𝓝 x] trimmedSupport w

lemma StrandGerm.mem (u : StrandGerm w j f) (m : a ∈ j.span) :
    f a ∈ trimmedSupport w :=
  have i := mem_image_of_mem f m
  (show (f a ∈ f '' j.span) = (f a ∈ trimmedSupport w) from
    (u.germ _ i).eq_of_nhds).mp i

lemma StrandGerm.brace (u : StrandGerm w j f) (c : Cuttable w) :
    ∃ g : j.dom.X → Solid,
      StrandGerm w j g ∧ g '' j.span = f '' j.span ∧ StraightEnds j g := by
  cases j
  case loop => exact ⟨_,u,rfl,trivial⟩
  have ends (e) :
      ∃ b : PlanarTrace.Endpoint, b.parametrization e (endParam e) = f (endParam e) ∧
        map (b.parametrization e) (𝓝[seg] (endParam e)) = map f (𝓝[seg] (endParam e)) := by
    have i := endParam_seg e
    have k := u.germ _ (mem_image_of_mem f i)
    have t := (u.toEmbeddedArc.endpoint (ends_edge.mpr ⟨e, rfl⟩)).congr k
    obtain ⟨b, h, _⟩ := c.ends _ (c.endpoint_mem_boundary t) t.mem.2
    refine ⟨b, (b.endParam_parametrization e).trans h, ?_⟩
    erw [c.nhds_parametrization (h.symm ▸ t.mem.2), u.toEmbeddedArc.map_span i, h]
    exact nhdsWithin_eq_iff_eventuallyEqSet.mpr k.symm
  obtain ⟨b, e, h⟩ := ends false
  obtain ⟨b', e', h'⟩ := ends true
  obtain ⟨g, p, l, r, k, d, w, z⟩ := ImmersedArc.ends u.reg
    (b.imm_parametrization _ _) (b'.imm_parametrization _ _) e e' (seg_nhds_zero ▸ h.le) (seg_nhds_one ▸ h'.le)
  have pe := profile_seg l r
  have eq : g '' seg = f '' seg :=
    k.image_eq.trans ((image_comp ..).trans (by rw [pe.image_eq]))
  refine ⟨g, ⟨⟨d, (u.inj.comp pe.injOn pe.mapsTo).congr k.symm⟩, ?_⟩, eq, ?_⟩
  · erw [eq]
    exact u.germ
  · rintro (_|_)
    · exact ⟨b, w⟩
    exact ⟨b', z⟩

structure OrientedStrand (w : BarrelFrame) (j : CurveShape) (f : j.dom.X → Solid) : Prop
    extends StrandGerm w j f where
  brace' : StraightEnds j f
  head (x : j.dom.X) : x ∈ j.span → CompatibleOrientation j.dir spaceOrientation w f x

lemma StrandGerm.interior (u : StrandGerm w j f) (c : Cuttable w) (m : a ∈ j.span)
    (n : a ∉ j.ends) : f a ∈ bore := by
  by_contra z
  exact (c.endpoint_of_mem_boundary ⟨(u.mem m).1, z⟩ (u.mem m).2).not_interiorPoint
    ((u.toEmbeddedArc.interiorPoint m n).congr (u.germ _ (mem_image_of_mem f m)))

lemma StrandGerm.near (u : StrandGerm w j f) (c : Cuttable w) (b : StraightEnds j f)
    (m : a ∈ j.span) :
    ∀ᶠ t in 𝓝 a, f t ∈ TangleCategory.support w := by
  by_cases n : a ∈ j.ends
  · cases j
    case loop => exact n.elim
    obtain ⟨e, rfl⟩ := ends_edge.mp n
    obtain ⟨d, k⟩ := b e
    have h := k.eq_of_nhds.trans (d.endParam_parametrization e)
    filter_upwards [k, (c.straightAtEndpoint (h ▸ (u.mem m).2)).near e]
      with t e v using e.symm ▸ v
  exact eventually_of_mem (CurveShape.nhds m n) fun _ y => (u.mem y).2

lemma StrandGerm.orientedStrand (u : StrandGerm w j f) (c : Cuttable w) :
    ∃ g : j.dom.X → Solid, OrientedStrand w j g ∧ g '' j.span = f '' j.span := by
  obtain ⟨g, v, h, b⟩ := u.brace c
  have z (a) (m : a ∈ j.span) := c.regular _ (v.mem m).1
  have k (a) (m : a ∈ j.span) := v.near c b m
  obtain ⟨a, m⟩ := j.connected.1
  rcases CompatibleOrientation.cases j.dir spaceOrientation (z a m) (v.reg a m) (k a m) with q|q
  · exact ⟨_, ⟨v, b, q.extend j.connected.2 m z v.reg k⟩, h⟩
  refine ⟨_, ⟨⟨v.toEmbeddedArc.flip, ?_⟩, straightEnds_flip b, ?_⟩,
      (flip_image (M := ambientSpace) g).trans h⟩
  · erw [flip_image (M := ambientSpace) g]; exact v.germ
  intro x n
  have n := j.flip_bij.1 n
  exact (q.extend j.connected.2 m z v.reg k _ n).pre (v.reg _ n).smoothAt
    (j.negative.pointwise x)

lemma Cuttable.exists_strands (c : Cuttable w) :
    ∃ (ι : Type) (_ : Finite ι) (j : ι → CurveShape) (f : ∀ i, (j i).dom.X → Solid),
      Strands ambientSpace j f ∧ route j f = trimmedSupport w ∧ ∀ i, OrientedStrand w (j i)
        (f i) := by
  obtain ⟨ι, fin, j, f, s, r⟩ := c.trimmedSupport_curve.strands
  have u (i) : StrandGerm w (j i) (f i) := by
    refine ⟨s.embeddedArc i, ?_⟩
    rw [← r]
    exact fun _ m => (s.germ m).symm
  choose g v e using fun i => (u i).orientedStrand c
  refine ⟨ι, fin, j, g, ⟨fun i => (v i).toEmbeddedArc, ?_⟩, ?_, v⟩
  · intro i k h
    rw [e, e]
    exact s.sep h
  exact (iUnion_congr e).trans r

open Classical in
def endpointOrientation (w : BarrelFrame) (b : PlanarTrace.Endpoint) : Bool :=
  decide (CompatibleOrientation Manifold.Orientation.realOrientation spaceOrientation w b.line
      (sign b.side))

lemma endpointOrientation_congr {v : BarrelFrame} (h : w b.point = v b.point) :
    endpointOrientation w b = endpointOrientation v b := by
  have e :
      CompatibleOrientation Manifold.Orientation.realOrientation spaceOrientation w b.line
        (sign b.side) ↔
      CompatibleOrientation Manifold.Orientation.realOrientation spaceOrientation v b.line (sign b.side) :=
    ⟨(·.frame h), (·.frame h.symm)⟩
  simp [endpointOrientation, e]

lemma Cuttable.endpointOrientation_head (c : Cuttable w) (m : b.point ∈ TangleCategory.support w) :
    CompatibleOrientation (strandOrientation (endpointOrientation w b)) spaceOrientation w b.line
      (sign b.side) := by
  by_cases p : CompatibleOrientation Manifold.Orientation.realOrientation spaceOrientation w b.line (sign b.side)
  · simp [endpointOrientation, strandOrientation, p]
  simp only [endpointOrientation, p, decide_false]
  exact (CompatibleOrientation.cases Manifold.Orientation.realOrientation spaceOrientation
      (c.regular _ b.point_mem_boundary.1)
    (b.imm_line _) (((b.imm_line _).continuous.eventually (c.straightAtEndpoint m).local_line).mono
      fun _ h => h.mpr rfl)).resolve_left p

lemma Cuttable.endpointOrientation_eq (c : Cuttable w) (m : b.point ∈ TangleCategory.support w) (e)
    (h : CompatibleOrientation Manifold.Orientation.realOrientation spaceOrientation w
        (b.parametrization e) (endParam e)) :
    endpointOrientation w b = b.aligned e := by
  by_contra d
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation.neg
        (strandOrientation (endpointOrientation w b)) (b.axialCoord e) := by
    have q := b.orientation e
    revert d q
    cases endpointOrientation w b <;> cases b.aligned e <;> intro d q
    · exact (d rfl).elim
    · exact q.neg
    · exact q.negL
    · exact (d rfl).elim
  have k :
      CompatibleOrientation (strandOrientation (endpointOrientation w b)) spaceOrientation w b.line
        (b.axialCoord e (endParam e)) := by
    simpa [Endpoint.axialCoord] using c.endpointOrientation_head m
  exact h.excl (k.pre (b.imm_line _).smoothAt (p.pointwise _))

lemma OrientedStrand.oriented_endpoint {g : ℝ → Solid} (u : OrientedStrand w .edge g)
    (c : Cuttable w) {e}
    (i : g (endParam e) = b.point) :
    g =ᶠ[𝓝 (endParam e)] b.parametrization e ∧ endpointOrientation w b = b.aligned e := by
  obtain ⟨d, h⟩ := u.brace' e
  obtain rfl :=
    Endpoint.injective ((h.eq_of_nhds.trans (d.endParam_parametrization e)).symm.trans i)
  exact ⟨h, c.endpointOrientation_eq (i ▸ (u.toStrandGerm.mem (endParam_seg e)).2) e
    ((u.head _ (endParam_seg e)).congr h)⟩

end PlanarTrace

end

end OAI.Geometry.ExoticSphere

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

namespace Endpoint

/-- Width thickening near one of the ends. -/
def planarChart (b : PlanarTrace.Endpoint) (e : Bool) (p : ℝ × ℝ) : Base :=
  (b.axialCoord e p.1, b.y + sign (b.aligned e) * p.2)

def tubularChart (b : PlanarTrace.Endpoint) (e : Bool) (p : ℝ × Skein.Euclidean 2) : Solid :=
  (b.planarChart e (p.1, -p.2 1), p.2 0)

lemma planarChart_positive (b : PlanarTrace.Endpoint) (e) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.leftFirst CurveShape.edge.dir
        Manifold.Orientation.realOrientation) planeOrientation (b.planarChart e) := by
  have p := strandOrientation_line (b.aligned e) b.y 0
  simp only [sub_zero] at p
  have v := (b.orientation e).leftProd p
  rw [xyWind_eq]
  have same (t) :
      Manifold.Orientation.leftFirst (strandOrientation t) (strandOrientation t) =
        Manifold.Orientation.leftFirst Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation := by
    cases t <;> simp [strandOrientation]
    erw [Manifold.Orientation.leftFirst_neg_left, Manifold.Orientation.leftFirst_neg_right,
        Manifold.TangentOrientation.AtlasOrientation.neg_neg]
  rw [same] at v
  exact v

end Endpoint

lemma unpair_positive :
    Manifold.Orientation.PreservesOrientation (Manifold.Collars.euclidean 2).orientation
      (Manifold.Orientation.leftFirst Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation) (fun v : Skein.Euclidean 2 => (-v 1, v 0)) := by
  have p := positive_zip2.inverse zip2.symm_apply_apply zip2.surjective
  rw [xyWind_eq] at p
  have q :=
    Manifold.Orientation.positive_swap_head Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation
  rw [Manifold.Orientation.withSign_no _ (by decide)] at q
  have k :=
    (Manifold.Orientation.negative_real (f := Neg.neg) (by fun_prop) (by simp)).negL.leftProd
    (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation)
  rw [Manifold.Orientation.leftFirst_neg_left] at k
  exact (p.comp q).comp k

def ambientCoords {A : OpenManifold 1} (p : A.X × Skein.Euclidean 2) : (A.X × ℝ) × ℝ :=
  ((p.1, -p.2 1), p.2 0)

lemma ambientCoords_zero {A : OpenManifold 1} (x : A.X) :
    ambientCoords (A := A) (x, 0) = ((x, 0), 0) :=
  Prod.ext (Prod.ext rfl (neg_zero (G := ℝ))) rfl

lemma ambientCoords_positive {A : OpenManifold 1} (o : Orientation.Field A) :
    Manifold.Orientation.PreservesOrientation (b := (A.prod R).prod R) (tubular o)
      (Manifold.Orientation.leftFirst (Manifold.Orientation.leftFirst o
          Manifold.Orientation.realOrientation) Manifold.Orientation.realOrientation)
      (ambientCoords (A := A)) :=
  ((Manifold.Orientation.PreservesOrientation.identity o).leftProd unpair_positive).comp
    ((Manifold.Orientation.positive_assoc_head o Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation).inverse
      (Equiv.prodAssoc ..).symm_apply_apply (Equiv.prodAssoc ..).surjective)

lemma xyz_eq :
    spaceOrientation = Manifold.Orientation.leftFirst planeOrientation Manifold.Orientation.realOrientation := by
  rw [Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_yes _ (by decide)]; rfl

def thickenRibbon {A : OpenManifold 1} (g : A.X × ℝ → Base) : A.X × Skein.Euclidean 2 → Solid :=
  Prod.map g id ∘ ambientCoords (A := A)

lemma thickenRibbon_positive {A : OpenManifold 1} {o : Orientation.Field A} {g : A.X × ℝ → Base}
    {a : A.X}
    (p : Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.leftFirst o
          Manifold.Orientation.realOrientation) planeOrientation g (a, 0)) :
    Manifold.Orientation.PreservesOrientationAt (tubular o) spaceOrientation
      (thickenRibbon (A := A) g) (a, 0) := by
  rw [xyz_eq]
  exact ((ambientCoords_positive o).pointwise (a, 0)).comp
    (ambientCoords_zero (A := A) a ▸ p.leftProd ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation).pointwise 0))

def CompatibleEnds :
    (j : CurveShape) → (j.dom.X → Solid) → (j.dom.X × Skein.Euclidean 2 → Solid) → Prop
| .loop, _, _ => True
| .edge, f, D => ∀ (b : PlanarTrace.Endpoint) e, f (endParam e) = b.point → D =ᶠ[𝓝 (endParam e,0)] b.tubularChart e

structure TubularChart (w : BarrelFrame) (j : CurveShape) (f : j.dom.X → Solid)
    (D : j.dom.X × Skein.Euclidean 2 → Solid) : Prop extends OrientedStrand w j f where
  tube (a) : a ∈ j.span → Tube (tubular j.dir) spaceOrientation f D a
  compatibleEnds : CompatibleEnds j f D
  height (a v) : (D (a, v)).2 = v 0
  above (a v) (r : ℝ) : (D (a, v + r • firstUnit)).1 = (D (a, v)).1

variable {w : BarrelFrame} {j : CurveShape} {f : j.dom.X → Solid} {D : j.dom.X × Skein.Euclidean 2 →
    Solid}
  {a : j.dom.X}

lemma OrientedStrand.height_zero (u : OrientedStrand w j f) (flat : Flat w)
    (m : a ∈ j.span) : ∀ᶠ t in 𝓝 a, (f t).2 = 0 := by
  by_cases n : a ∈ j.ends
  · cases j
    case loop => exact n.elim
    obtain ⟨e, rfl⟩ := ends_edge.mp n
    obtain ⟨b, k⟩ := u.brace' e
    filter_upwards [k] with x h
    rw [h]; rfl
  exact eventually_of_mem (CurveShape.nhds m n) fun _ y =>
    flat _ (u.toStrandGerm.mem y).1 (u.toStrandGerm.mem y).2

lemma OrientedStrand.fst_imm (u : OrientedStrand w j f) (flat : Flat w)
    (m : a ∈ j.span) : ImmersionAt j.dom floorPlane (Prod.fst ∘ f) a :=
  .of_comp (C := ambientSpace) (g := fun y => (y, (0 : ℝ))) ((u.reg _ m).congr
      ((u.height_zero flat m).mono fun _ k =>
      Prod.ext rfl k))
    (u.reg _ m).smoothAt.fst (smoothAt_id.pair (smoothAt_const (B := R) 0))

local instance : T2Space floorPlane.X := inferInstanceAs (T2Space Base)
local instance : SecondCountableTopology floorPlane.X :=
  inferInstanceAs (SecondCountableTopology Base)

lemma shape_t2 (j : CurveShape) : T2Space j.dom.X := by
  cases j
  · exact inferInstanceAs (T2Space ℝ)
  exact inferInstanceAs (T2Space Circle)

lemma shape_sc (j : CurveShape) : SecondCountableTopology j.dom.X := by
  cases j
  · exact inferInstanceAs (SecondCountableTopology ℝ)
  exact inferInstanceAs (SecondCountableTopology Circle)

attribute [local instance] shape_t2 shape_sc

private lemma OrientedStrand.exists_ribbon (u : OrientedStrand w j f) (flat : Flat w) :
    ∃ g : j.dom.X × ℝ → Base,
      (∀ a ∈ j.span, OrientedRibbon (Manifold.Orientation.leftFirst j.dir
            Manifold.Orientation.realOrientation) planeOrientation (Prod.fst ∘ f) g a) ∧
      CompatibleEnds j f (thickenRibbon (A := j.dom) g) := by
  cases j
  case loop =>
    obtain ⟨g, h⟩ :=
      orientedRibbon (Manifold.Orientation.leftFirst CurveShape.loop.dir
          Manifold.Orientation.realOrientation) planeOrientation CurveShape.loop.compact
      (fun _ => u.fst_imm flat)
    exact ⟨g, h, trivial⟩
  choose b near using fun e => u.brace' e
  let guess (p : ℝ × ℝ) : Base :=
    if p.1 < 1/2 then (b false).planarChart false p else (b true).planarChart true p
  have good (e) : (b e).planarChart e =ᶠ[𝓝 (endParam e, 0)] guess := by
    cases e
    · exact (continuous_fst.continuousAt.eventually
        (eventually_lt_nhds (show endParam false < 1/2 by norm_num [endParam]))).mono
        fun _ h => (ite_eq_left h).symm
    exact (continuous_fst.continuousAt.eventually
      (eventually_gt_nhds (show 1/2 < endParam true by norm_num [endParam]))).mono
      fun _ h => (ite_eq_right h.not_gt).symm
  have p (t) (m : t ∈ CurveShape.edge.ends) :
      OrientedRibbon (Manifold.Orientation.leftFirst CurveShape.edge.dir Manifold.Orientation.realOrientation) planeOrientation (Prod.fst ∘ f) guess t := by
    obtain ⟨e, rfl⟩ := ends_edge.mp m
    refine ⟨(((b e).planarChart_positive e).pointwise _).germ (good e), ?_⟩
    filter_upwards [near e, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (good e)]
      with a h k
    rw [id_eq] at k
    simp [← k, Endpoint.planarChart, h, Endpoint.parametrization, Endpoint.line]
  obtain ⟨g, s, r⟩ :=
    orientedRibbon_rel (Manifold.Orientation.leftFirst CurveShape.edge.dir
        Manifold.Orientation.realOrientation) planeOrientation CurveShape.edge.compact
    (fun _ => u.fst_imm flat)
    (((finite_singleton (1 : ℝ)).insert 0).isClosed) CurveShape.edge.ends_sub p
  refine ⟨g, s, ?_⟩
  intro d e h
  have i := (near e).eq_of_nhds.trans ((b e).endParam_parametrization e)
  obtain rfl := Endpoint.injective (h.symm.trans i)
  have a := (good e).trans (r _ (ends_edge.mpr ⟨e, rfl⟩))
  have c :=
    (LocalDiffeoAt.smoothAt ((ambientCoords_positive CurveShape.edge.dir).regular (endParam e,
            0))).continuous
  unfold ContinuousAt at c
  rw [ambientCoords_zero] at c
  exact (c.fst_nhds.eventually a).mono fun _ h => Prod.ext h.symm rfl

lemma OrientedStrand.tubularChart (u : OrientedStrand w j f) (flat : Flat w) :
    ∃ D, TubularChart w j f D := by
  obtain ⟨g, p, k⟩ := u.exists_ribbon flat
  refine ⟨_, ⟨u, fun a m => ?_, k, fun _ _ => rfl, ?_⟩⟩
  · refine ⟨thickenRibbon_positive (p _ m).positive, ?_⟩
    filter_upwards [(p _ m).center, u.height_zero flat m] with t h z
    simp only [thickenRibbon, comp_apply, ambientCoords_zero]
    exact Prod.ext h z.symm
  · intro a v r
    change g (a, -_) = g _
    simp [firstUnit, zip2_snd]

lemma ends_closed (j : CurveShape) : IsClosed j.ends := by
  cases j
  · exact ((finite_singleton (1 : ℝ)).insert 0).isClosed
  exact isClosed_empty

namespace TubularChart

lemma up (s : TubularChart w j f D) (a v) (r : ℝ) :
    D (a, v + r • firstUnit) = ((D (a, v)).1, (D (a, v)).2 + r) :=
  Prod.ext (s.above ..) (by simp [s.height, firstUnit, zip2_fst])

lemma at_zero (s : TubularChart w j f D) (m : a ∈ j.span) : D (a, 0) = f a :=
  (s.tube _ m).center.eq_of_nhds

lemma trim (s : TubularChart w j f D) (c : Cuttable w) (m : a ∈ j.span) :
    ∀ᶠ p in 𝓝 (a, 0), (D p ∈ barrel ↔ p.1 ∈ j.span) ∧
      (D p ∈ bore ↔ p.1 ∈ j.span \ j.ends) := by
  have d : Tendsto D (𝓝 (a, 0)) (𝓝 (f a)) := by
    rw [← s.at_zero m]; exact (s.tube _ m).smoothAt.continuous
  by_cases n : a ∈ j.ends
  · cases j
    case loop => exact n.elim
    obtain ⟨e, rfl⟩ := ends_edge.mp n
    obtain ⟨b, k⟩ := s.brace' e
    have z := k.eq_of_nhds.trans (b.endParam_parametrization e)
    have l : ‖normalCoords (f (endParam e))‖ < 1 := by
      rw [z]
      exact (Boundary.norm_tip b.y).trans_lt b.bound
    filter_upwards [d.eventually (continuous_normalCoords.norm.continuousAt.eventually
      (eventually_lt_nhds l)), continuous_fst.continuousAt.eventually (b.axialCoord_near e),
      s.compatibleEnds b e z] with p h k eq
    rw [eq] at h ⊢
    exact ⟨(and_iff_left h.le).trans k.1, (and_iff_left h).trans k.2⟩
  filter_upwards [d.eventually (open_bore.eventually_mem
      (s.toStrandGerm.interior c m n)), continuous_fst.continuousAt.eventually
      (inter_mem (CurveShape.nhds m n) ((ends_closed j).isOpen_compl.mem_nhds n))]
    with p h k
  exact ⟨iff_of_true (bore_subset h) k.1, iff_of_true h k⟩

end TubularChart

structure TubularCover (w : BarrelFrame) where
  cut : Cuttable w
  ι : Type
  finite : Finite ι
  shape : ι → CurveShape
  core : ∀ i, (shape i).dom.X → Solid
  strands : Strands ambientSpace shape core
  covers : route shape core = trimmedSupport w
  tubularChart : ∀ i, (shape i).dom.X × Skein.Euclidean 2 → Solid
  tubular : ∀ i, TubularChart w (shape i) (core i) (tubularChart i)

lemma tubularCover_exists (c : Cuttable w) (h : Flat w) : Nonempty (TubularCover w) := by
  obtain ⟨ι, fin, j, f, s, r, g⟩ := c.exists_strands
  choose D t using fun i => (g i).tubularChart h
  exact ⟨⟨c, ι, fin, j, f, s, r, D, t⟩⟩

attribute [local instance] TubularCover.finite

namespace TubularCover
variable (S : TubularCover w)

lemma cover {x : Solid} (m : x ∈ trimmedSupport w) :
    ∃ i, ∃ t ∈ (S.shape i).span, S.core i t = x :=
  mem_iUnion.mp (S.covers.symm ▸ m)

lemma endpoint {b : PlanarTrace.Endpoint} (m : b.point ∈ TangleCategory.support w) :
    ∃ i, ∃ t ∈ (S.shape i).ends, S.core i t = b.point := by
  obtain ⟨i, t, h, e⟩ := S.cover ⟨b.point_mem_boundary.1, m⟩
  exact ⟨i, t, by_contradiction fun n => b.point_mem_boundary.2
    (e ▸ (S.tubular i).toStrandGerm.interior S.cut h n), e⟩

def HasNormalCoords (q : Solid → Skein.Euclidean 2) :=
  ∀ i, ∀ t ∈ (S.shape i).span, q ∘ S.tubularChart i =ᶠ[𝓝 (t, 0)] Prod.snd

end TubularCover

def isLastEnd : (j : CurveShape) → j.dom.X → Bool
| .loop, _ => false
| .edge, t => decide (t = (1:ℝ))

lemma isLastEnd_endParam (e) : isLastEnd .edge (endParam e) = e := by
  cases e <;> simp [endParam, isLastEnd]

def Endpoint.boundaryFunction (b : PlanarTrace.Endpoint) (p : Bool) (x : Solid) :=
  zip2 (x.2, sign p * (b.y - x.1.2))

def Endpoint.offset (b : PlanarTrace.Endpoint) (p : Bool) (v : Skein.Euclidean 2) : Solid :=
  ((sign b.side, b.y + sign p * (-v 1)), v 0)

lemma TubularChart.endpoint (s : TubularChart w j f D) (n : a ∈ j.ends) :
    ∃ b : PlanarTrace.Endpoint, b.point = f a ∧ b.point ∈ TangleCategory.support w := by
  cases j
  case loop => exact n.elim
  obtain ⟨e, rfl⟩ := ends_edge.mp n
  obtain ⟨b, h⟩ := s.brace' e
  have i := h.eq_of_nhds.trans (b.endParam_parametrization e)
  exact ⟨b, i.symm, i ▸ (s.head _ (endParam_seg e)).mem⟩

lemma TubularChart.frame_at_endpoint (s : TubularChart w j f D) (c : Cuttable w)
    {b : PlanarTrace.Endpoint}
    (n : a ∈ j.ends) (h : f a = b.point) :
    endpointOrientation w b = b.aligned (isLastEnd j a) ∧
    (∀ᶠ v in 𝓝 (0 : Skein.Euclidean 2), D (a, v) = b.offset (endpointOrientation w b) v) ∧
    b.boundaryFunction (endpointOrientation w b) ∘ D =ᶠ[𝓝 (a, 0)] Prod.snd := by
  cases j
  case loop => exact n.elim
  obtain ⟨e, rfl⟩ := ends_edge.mp n
  rw [(s.toOrientedStrand.oriented_endpoint c h).2, isLastEnd_endParam]
  have d := s.compatibleEnds b e h
  refine ⟨rfl, ?_, ?_⟩
  · filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually d]
      with v i
    exact i.trans
      (by simp [Endpoint.tubularChart, Endpoint.planarChart, Endpoint.axialCoord, Endpoint.offset])
  filter_upwards [d] with p i
  simp [i, Endpoint.tubularChart, Endpoint.planarChart, Endpoint.boundaryFunction, sign_cancel,
      zip2_eta]

lemma TubularCover.HasNormalCoords.endpoint_formula {S : TubularCover w}
    {q : Solid → Skein.Euclidean 2}
    (r : S.HasNormalCoords q) {b : PlanarTrace.Endpoint} (m : b.point ∈ TangleCategory.support w) :
    q =ᶠ[𝓝 b.point] b.boundaryFunction (endpointOrientation w b) := by
  obtain ⟨i, t, n, e⟩ := S.endpoint m
  have k := (S.shape i).ends_sub n
  rw [← e, ← (S.tubular i).at_zero k, ← ((S.tubular i).tube t k).localDiffeoAt.map]
  exact eventually_map.mpr
    ((r i t k).trans ((S.tubular i).frame_at_endpoint S.cut n e).2.2.symm)

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
