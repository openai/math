import OAI.Geometry.Skein.WeightedTangle.Crossing.Strands
import OAI.Geometry.Skein.WeightedTangle.Plots
import OAI.Geometry.Tangle.BoundaryCharge

/-!
Framed points determine ports. Families of framed strands give braid plots with prescribed
endpoints.
-/

/-! Finite strictly positive strands. -/

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

variable {I : Type} {n : ℕ} {A : OpenManifold n} {s : Set A.X}

structure EndpointConfig (I : Type) where
  points : I → FramedPoint
  sep : Injective fun i => (points i).pt

lemma EndpointConfig.ext {r r' : EndpointConfig I} (h : r.points = r'.points) : r = r' := by
  cases r; cases r'; congr

abbrev EndpointConfig.pt (r : EndpointConfig I) (i : I) : Manifold.Collars.DiskPoint := (r.points i).pt

namespace EndpointConfig

variable [Finite I] (r : EndpointConfig I)

def spots : FramedPoints DiskManifold where
  sites := (Set.finite_range r.pt).toFinset
  atSite _ hx := (r.points ((Set.finite_range r.pt).mem_toFinset.mp hx).choose).iso

lemma supp (x : Manifold.Collars.DiskPoint) : x ∈ TangleCategory.support r.spots.w ↔ ∃ i, r.pt i = x := by
  rw [spot_support]
  exact (Set.finite_range r.pt).mem_toFinset

lemma eval (i : I) : r.spots.w (r.pt i) = (r.points i).frame := by
  have h := mem_range_self (f := r.pt) i
  rw [FramedPoints.w, dite_eq_left (show r.pt i ∈ r.spots.sites from
    (Set.finite_range r.pt).mem_toFinset.mpr h)]
  change (r.points h.choose).frame = _
  rw [r.sep h.choose_spec]

end EndpointConfig

structure Braid (I : Type) where
  strands : I → Strand
  sep : ∀ x, Injective fun i => (strands i).position x

namespace Braid

variable (a : Braid I)

def endpointsAt (x : ℝ) : EndpointConfig I := ⟨_, a.sep x⟩

abbrev endpoints (e : Bool) := a.endpointsAt (tip e)

open Classical in
def w : Frame Spine :=
  fun z => if h : ∃ i, (a.strands i).position z.2 = z.1 then
    (a.strands h.choose).jet z.2 else 0

lemma eval (i : I) (x : ℝ) :
    a.w ((a.strands i).position x, x) = (a.strands i).jet x := by
  have h : ∃ j, (a.strands j).position x = (a.strands i).position x := ⟨i, rfl⟩
  rw [w, dite_eq_left h, a.sep x h.choose_spec]

lemma support (z) : z ∈ TangleCategory.support a.w ↔ ∃ i, (a.strands i).position z.2 = z.1 := by
  constructor
  · intro h
    exact by_contra fun j => h (dite_eq_right j)
  · rcases z with ⟨y, x⟩
    rintro ⟨i, (h : (a.strands i).position x = y)⟩
    subst y
    exact surjective_nonzero ((a.eval i x).symm ▸ (a.strands i).jet_surj x)

lemma pull [Finite I] (y : Manifold.Collars.DiskPoint) (x : ℝ) :
    pullFrame DiskManifold (fun t => (t, x)) a.w y = (a.endpointsAt x).spots.w y := by
  change (a.w (y, x)).comp _ = _
  by_cases h : ∃ i, (a.strands i).position x = y
  · obtain ⟨i, rfl⟩ := h
    erw [a.eval, (a.endpointsAt x).eval i]
    ext v : 1
    rw [ContinuousLinearMap.comp_apply]
    erw [((mapsTangent_id DiskManifold _ _).pair (mapsTangent_const R x)).deriv_eq,
        (a.strands i).jet_transverse x v]
    rfl
  · have e : a.w (y, x) = 0 := dite_eq_right h
    rw [e]
    exact (not_not.mp (mt ((a.endpointsAt x).supp y).mp h)).symm

end Braid

def SmoothBraidFamily (A : OpenManifold n) (s : Set A.X) (a : A.X → Braid I) :=
  ∀ i, SmoothStrandFamily A s (fun p => (a p).strands i)

namespace SmoothBraidFamily

variable [Finite I] {a : A.X → Braid I} (w : SmoothBraidFamily A s a)
include w

lemma family : RegularFamily A Spine s (fun p => (a p).w) := by
  intro z hz
  have localize : ∀ᶠ y in fiberNhds s z, y.2 ∈ TangleCategory.support (a y.1).w →
      ∃ i, ((a z.1).strands i).position z.2.2 = z.2.1 ∧
        ((a y.1).strands i).position y.2.2 = y.2.1 := by
    have ev (i : I) : ∀ᶠ y in fiberNhds s z,
        ((a y.1).strands i).position y.2.2 = y.2.1 → ((a z.1).strands i).position z.2.2 = z.2.1 := by
      by_cases h : ((a z.1).strands i).position z.2.2 = z.2.1
      · exact .of_forall fun _ _ => h
      have t :
          ContinuousWithinAt (fun y => ((a y.1).strands i).position y.2.2) (Prod.fst ⁻¹' s) z :=
        ((w i).continuousOn_position _ hz).comp
          (continuousWithinAt_fst.prodMk continuousWithinAt_snd.snd) (fun _ => id)
      filter_upwards [(t.prodMk continuousWithinAt_snd.fst)
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)] with y ky
      exact fun e => (ky e).elim
    filter_upwards [eventually_all.mpr ev] with y hy
    intro h
    obtain ⟨i, e⟩ := ((a _).support _).mp h
    exact ⟨i, hy i e, e⟩

  by_cases h : ∃ i, ((a z.1).strands i).position z.2.2 = z.2.1
  · obtain ⟨i, hi⟩ := h
    obtain ⟨g, sg, eg⟩ := (w i).nib z hz
    refine ⟨g, sg, ?_⟩
    filter_upwards [
      eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp eg),
      eventually_nhdsWithin_iff.mp localize] with y gy hy
    intro ym
    rw [gy.self_of_nhds ym, Strand.definingMap_zero]
    have back (h : y.2 ∈ TangleCategory.support (a y.1).w) : y.2.1 = ((a y.1).strands i).position y.2.2 := by
      obtain ⟨j, x, t⟩ := hy ym h
      exact ((a z.1).sep _ (x.trans hi.symm)) ▸ t.symm
    refine ⟨⟨fun e => ((a _).support _).mpr ⟨i, e.symm⟩, back⟩, fun h => ?_⟩
    have e : (fun u => g (y.1, u)) =ᶠ[𝓝 y.2] ((a y.1).strands i).definingMap :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually gy).mono
        (fun _ k => k ym)
    rw [d_congr e]
    obtain ⟨p, q, x⟩ := y
    have b : q = ((a p).strands i).position x := back h
    subst q
    rw [(a p).eval]
    exact ⟨Strand.jet_surj _ _, Strand.jet_eq _ _ (((w i).nib _ ym).slice ym)⟩
  · exact regularFamilyAt_blank (localize.mono fun _ k y => by
      obtain ⟨i, b, _⟩ := k y; exact h ⟨i, b⟩)

lemma compact (hs : IsCompact s) :
    ∃ K, IsCompact K ∧ ∀ p ∈ s, ∀ i x, ((a p).strands i).position x ∈ K := by
  choose K c h using fun i => (w i).range hs
  exact ⟨_, isCompact_iUnion c, fun p hp i x => mem_iUnion.mpr ⟨i, h i p hp x⟩⟩

lemma spot (hs : IsCompact s) (x : ℝ) :
    SpotPlot A DiskManifold s (fun p => ((a p).endpointsAt x).spots) := by
  let v p := ((a p).endpointsAt x).spots.w
  let w' p := (a p).w
  let F (z : A.X × DiskManifold.X) : Spine.X := (z.2, x)
  have e : pullFamily DiskManifold Spine F w' = v := funext fun p => funext fun y => (a p).pull y x
  obtain ⟨K, c, h⟩ := w.compact hs
  refine ⟨fun z hz => ?_, K, c, fun p hp y hy => ?_⟩
  · change RegularFamilyAt A DiskManifold s v z
    rw [← e]
    exact (w.family («over» F z) hz).pull hz (smoothAt_snd.pair
        (smoothAt_const (B := R) x)).smoothGermWithin (by
      intro h
      obtain ⟨i, q⟩ := ((a z.1).support (z.2, x)).mp h
      rw [e]
      change Surjective (((a z.1).endpointsAt x).spots.w z.2)
      have q' : ((a z.1).endpointsAt x).pt i = z.2 := q
      rw [← q', EndpointConfig.eval]
      exact (FramedPoint.bijective _).2)
  · obtain ⟨i, rfl⟩ := (((a p).endpointsAt x).supp y).mp hy
    exact h p hp i x

end SmoothBraidFamily

variable [Finite I]

def edgePair (r : Bool → EndpointConfig I) : Cylinder.Boundary .bare Manifold.Collars.planeDisk :=
  .bare (r false).spots (r true).spots

abbrev boundary (r : Bool → EndpointConfig I) : WeightedTangle.Boundary Manifold.Collars.planeCylinder :=
  (edgePair r).signature

abbrev Braid.pen (a : Braid I) : Field Spine := makeField a.w 1

lemma Braid.ends (a : Braid I) {r : ℝ} (h : ∀ i, ConstantNearEnds (a.strands i).framedPoint r)
    {e : Bool} {x : ℝ} (t : far r e x) (y : Manifold.Collars.DiskPoint) :
    a.pen (y, x) = gaugePull Spine Prod.fst 1
      (unphasedBoundary (a.endpoints e).spots).field (y, x) := by
  have u : a.endpoints e = a.endpointsAt x :=
    EndpointConfig.ext (funext fun i => (h i e x t).symm)
  rw [u]
  apply Fiber.ext
  · change a.w (y, x) = ((a.endpointsAt x).spots.w y).comp (derivAt Spine DiskManifold Prod.fst
        (y, x))
    erw [d_fst]
    by_cases k : ∃ i, (a.strands i).position x = y
    · obtain ⟨i, rfl⟩ := k
      erw [a.eval, (a.endpointsAt x).eval i]
      rw [Strand.jet, (a.strands i).slope_tail (h i) t, ContinuousLinearMap.zero_comp, sub_zero]
      rfl
    rw [show a.w (y, x) = 0 from dite_eq_right k]
    have E : (a.endpointsAt x).spots.w y = 0 := not_not.mp (mt ((a.endpointsAt x).supp y).mp k)
    rw [E]
    rfl
  · change (1 : Circle) = _

    exact (by change 1 = (1 : Circle) / 1; rw [div_one])

lemma SmoothBraidFamily.small {a : A.X → Braid I} (w : SmoothBraidFamily A s a) (hs : IsCompact s) :
    ∀ᶠ y in cocompact DiskManifold.X, ∀ p ∈ s, ∀ x, (a p).pen (y, x) = 0 := by
  obtain ⟨K, c, h⟩ := w.compact hs
  filter_upwards [c.compl_mem_cocompact] with y hy p hp x
  refine Fiber.ext ?_ rfl
  by_contra k
  obtain ⟨i, t⟩ := ((a p).support (y, x)).mp k
  change _ = y at t
  exact hy (t ▸ h p hp i x)

lemma SmoothBraidFamily.stackingBoundaries {a : A.X → Braid I} (w : SmoothBraidFamily A s a) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ p ∈ s, Cylinder.ConstantEnds (edgePair (a p).endpoints)
      (a p).pen d := by
  obtain ⟨r, dr, t⟩ := exists_uniform_radius (fun i a b h v p m => ConstantNearEnds.sub (v p m) h)
    (fun i => (w i).constantNearEnds)
  obtain ⟨d, l, u⟩ := exists_between dr.2
  exact ⟨d, dr.1.trans l, u, fun p hp =>
    ⟨fun _ h => (a p).ends (fun i => t i p hp)
        (e := false) (lt_of_le_of_lt h (neg_lt_neg l)) _,
      fun _ h => (a p).ends (fun i => t i p hp)
        (e := true) (lt_of_lt_of_le l h) _⟩⟩

def Braid.flat (a : Braid I) (r : Bool → EndpointConfig I) (h : r = a.endpoints) :
    Cylinder.ExtendedDecoration (edgePair r) :=
  let w : SmoothBraidFamily R {0} (fun _ => a) := fun _ => .const _
  { field := a.pen
    phaseCondition := fun z => ⟨(w.family (0, z) rfl).slice rfl, fun _ => rfl, by simp⟩
    small := (w.small isCompact_singleton).mono (fun _ t => t 0 rfl)
    constantEnds := h.symm ▸ (by obtain ⟨d,l,u,t⟩ := w.stackingBoundaries; exact ⟨d,l,u,t 0 rfl⟩) }

def Braid.act (a : Braid I) (r : Bool → EndpointConfig I) (h : r = a.endpoints) :
    DecoratedTangle (boundary r) :=
  (a.flat r h).act

lemma SmoothBraidFamily.act {a : A.X → Braid I} (w : SmoothBraidFamily A s a) (hs : IsCompact s)
    (r : A.X → Bool → EndpointConfig I) (h : ∀ p, r p = (a p).endpoints) :
    DecoratedTangleFamilyOn A s (fun p => (a p).act (r p) (h p)) := by
  obtain rfl : r = fun p => (a p).endpoints := funext h
  exact Cylinder.ExtendedDecorationFamily.act
    ⟨⟨BoundaryFamilyOn.of_unphased (w.spot hs _), BoundaryFamilyOn.of_unphased (w.spot hs _)⟩,
      fun z hz => ⟨w.family z hz, fun _ => rfl, by simp⟩,
      w.small hs, w.stackingBoundaries⟩

lemma d_rib (z : (Inner Manifold.Collars.planeCylinder).X) :
    derivAt (Inner Manifold.Collars.planeCylinder) Spine Cylinder.bandIncl z = .id ℝ _ := by
  apply ContinuousLinearMap.ext; intro v
  have n := mapsTangent_id (DiskManifold.prod openBand) z v
  exact (n.fst.pair n.snd.band).deriv_eq

lemma Braid.frame (a : Braid I) (r : Bool → EndpointConfig I) (h : r = a.endpoints)
    (z : Manifold.Collars.DiskPoint × Band) :
    frame (a.act r h) z = a.w (z.1, z.2.val) := by
  change (a.w (Cylinder.bandIncl z)).comp (derivAt (Inner Manifold.Collars.planeCylinder) Spine
      Cylinder.bandIncl z) = _
  rw [d_rib]
  rfl

end

end OAI.Geometry.Skein.WeightedTangle.Crossing

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

open _root_.CategoryTheory

variable {P Q : Topology.Prism} {m : ℕ}

structure StrandPlot (s : P → Strand) : Prop where
  spot : ∀ p x, PlotAt R (TangleCategory.Euclidean 2) (fun q y => ((s q).framedPoint y).y) p x
  frame : ∀ p x, PlotAt R FrameSpace (fun q y => ((s q).framedPoint y).frame) p x
  constantNearEnds : ∃ r, InteriorRadius r ∧ ∀ p, ConstantNearEnds (s p).framedPoint r

lemma patch_all {A : OpenManifold m} {r : ℝ} (d : InteriorRadius r) {f : P → ℝ → A.X}
    (w : ∀ p x, PlotAt R A f p x) (t : ∀ p, ConstantNearEnds (f p) r) :
    ∀ᶠ s in Topology.AffinePlot.cover P.s, ∀ z, PlotAt.patch (A := R) (B := A) f z s := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  have cp : IsCompact (univ ×ˢ Icc (-1) 1 : Set (P × ℝ)) :=
    isCompact_univ.prod isCompact_Icc
  filter_upwards [PlotAt.assembled (A := R) (B := A) cp (fun z _ => w z.1 z.2)] with s h
  rintro ⟨p, x⟩ ps
  change ℝ at x
  by_cases i : x ∈ Icc (-1) 1
  · exact h (p, x) ⟨trivial, i⟩ ps
  obtain ⟨b, k⟩ : ∃ b, far r b x := by
    rcases lt_or_ge x (-1) with l|l
    · exact ⟨false, l.trans (neg_lt_neg d.2)⟩
    exact ⟨true, d.2.trans (lt_of_not_ge fun e => i ⟨l, e⟩)⟩
  have m : tip b ∈ Icc (-1) 1 := by cases b <;> norm_num [tip]
  obtain ⟨g, u, v⟩ := h (p, tip b) ⟨trivial, m⟩ ps
  refine ⟨_, PlotAt.post (smoothAt_fst.pair (smoothAt_const (B := R) (tip b))) u, ?_⟩
  filter_upwards [((continuous_fst.prodMk continuous_const).continuousAt
    (x := (p, x))).eventually v,
    continuous_snd.continuousAt.eventually k.nhds] with y e n c
  exact (e c).trans (t _ b _ n).symm

lemma StrandPlot.wide {a : P → Strand} (h : StrandPlot a) :
    ∀ᶠ s in Topology.AffinePlot.cover P.s, ∀ ρ, Retracts ρ →
      SmoothStrandFamily (vec P.E) s.v (fun x => a (s.i (ρ x))) := by
  obtain ⟨r, d, t⟩ := h.constantNearEnds
  filter_upwards [
    patch_all d h.spot (fun p e x k => congrArg FramedPoint.y (t p e x k)),
    patch_all d h.frame (fun p e x k => congrArg FramedPoint.frame (t p e x k))]
    with s y f ρ j
  exact ⟨fun z k => (y (s.i ⟨_, k⟩, z.2)).smoothGermOn k ρ j,
    fun z k => (f (s.i ⟨_, k⟩, z.2)).smoothGermOn k ρ j, r, d, fun _ _ => t _⟩

variable {I : Type} [Finite I]

lemma braid_plot {a : P → Braid I} (w : ∀ i, StrandPlot (fun p => (a p).strands i))
    {r : P → Bool → EndpointConfig I} (h : ∀ p, r p = (a p).endpoints) :
    DecoratedTanglePlot (fun p => (a p).act (r p) (h p)) := by
  filter_upwards [eventually_all.mpr (fun i => (w i).wide)] with s j
  intro ρ e
  have b : SmoothBraidFamily (vec P.E) s.v (fun x => a (s.i (ρ x))) := fun i => j i ρ e
  exact b.act s.cell.compact _ (fun _ => h _)

end

end OAI.Geometry.Skein.WeightedTangle.Crossing

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

lemma smoothGerm_inverse_at (a : FrameMap) (ha : a.det ≠ 0) :
    SmoothAt FrameSpace FrameSpace ContinuousLinearMap.inverse a := by
  apply (smoothAt_self_iff ..).mpr
  filter_upwards [ContinuousLinearMap.continuous_det.continuousAt.eventually
    (eventually_ne_nhds ha)] with b hb
  exact contDiffAt_map_inverse
    ((b.toLinearMap.equivOfDetNeZero hb).toContinuousLinearEquiv)

lemma oval_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeDisk.orientation
      (Manifold.Collars.euclidean 2).orientation Subtype.val :=
  Manifold.Orientation.positive_pullOrientation (fun _ => oval_here _) _

open Manifold.TangentOrientation

lemma plane_positive {f : Plane → Plane} {x} (hf : SmoothAt (TangleCategory.Euclidean 2)
      (TangleCategory.Euclidean 2) f x)
    (hd : 0 < (derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) f x).det) :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Collars.euclidean 2).orientation
      (Manifold.Collars.euclidean 2).orientation f x := by
  refine ⟨hf.localDiffeoAt (((derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) f
          x).toLinearMap.equivOfDetNeZero hd.ne').bijective), ?_⟩
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change map _ 2 b.orientation = b.orientation
  rw [Manifold.Orientation.RightFirst.shift_basis,
      Module.Basis.orientation_comp_linearEquiv_eq_iff_det_pos]
  exact hd

namespace FramedPoint

variable (b : FramedPoint)

def affineChart (u : Plane) : Plane := b.y + b.iso.symm u

lemma affineChart_zero : b.affineChart 0 = b.y := by simp [affineChart]

def value (v : Plane) : Plane := b.frame (v - b.y)

lemma value_affineChart (u : Plane) : b.value (b.affineChart u) = u := by
  rw [value, affineChart, add_sub_cancel_left]
  exact b.iso.apply_symm_apply _

lemma d_value (x : Plane) :
    derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) b.value x = b.frame := by
  have h := smoothAt_id (A := TangleCategory.Euclidean 2) (x := x)
  have k :=
    smoothAt_const (A := TangleCategory.Euclidean 2) (x := x) (B := TangleCategory.Euclidean 2) b.y
  have t := (h.sub k).d_post b.frame (TangleCategory.Euclidean 2).atlas.dim
  erw [h.d_sub k, d_id, d_const, sub_zero] at t
  exact t

lemma value_positive :
    Manifold.Orientation.PreservesOrientation (Manifold.Collars.euclidean 2).orientation
      (Manifold.Collars.euclidean 2).orientation b.value := by
  apply Manifold.Orientation.positive_of
  intro x
  refine plane_positive ((smoothAt_id.sub (smoothAt_const _)).post _ b.frame.contDiff _) ?_
  erw [d_value]
  exact b.pos

lemma affineChart_positive :
    Manifold.Orientation.PreservesOrientation (Manifold.Collars.euclidean 2).orientation
      (Manifold.Collars.euclidean 2).orientation b.affineChart := by
  apply b.value_positive.of_comp_left
  · exact fun _ _ h => by simpa using (b.bijective.1 h)
  rw [show b.value ∘ b.affineChart = id from funext b.value_affineChart]
  exact .identity _

open Classical in
def chart (u : Plane) : Manifold.Collars.DiskPoint :=
  if h : b.affineChart u ∈ oval then ⟨_, h⟩ else b.pt

lemma chart_eq (u : Plane) (h : b.affineChart u ∈ oval) :
    (b.chart u).val = b.affineChart u := by
  rw [chart, dite_eq_left h]

lemma chart_germ : Subtype.val ∘ b.chart =ᶠ[𝓝 0] b.affineChart :=
  ((LocalDiffeoAt.smoothAt ((b.affineChart_positive.pointwise 0).regular)).continuous.eventually
    (oval.isOpen.eventually_mem (b.affineChart_zero.symm ▸ b.inPlate))).mono b.chart_eq

lemma chart_zero : b.chart 0 = b.pt :=
  Subtype.ext (b.chart_germ.eq_of_nhds.trans b.affineChart_zero)

lemma chart_positive :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Collars.euclidean 2).orientation
      Manifold.Collars.planeDisk.orientation b.chart 0 :=
  (oval_positive.pointwise _).of_comp_left Subtype.val_injective
    ((b.affineChart_positive.pointwise 0).germ b.chart_germ.symm)

lemma chart_frame :
    b.frame.comp (derivAt (TangleCategory.Euclidean 2) DiskManifold b.chart 0) = .id ℝ Plane := by
  have s := LocalDiffeoAt.smoothAt b.chart_positive.regular
  have r := (oval_here _).smoothAt.d_comp s
  rw [d_congr b.chart_germ, d_oval] at r
  have t := (LocalDiffeoAt.smoothAt ((b.value_positive.pointwise _).regular)).d_comp
    (LocalDiffeoAt.smoothAt ((b.affineChart_positive.pointwise 0).regular))
  erw [show b.value ∘ b.affineChart = id from funext b.value_affineChart, d_id,
    d_value, r] at t
  exact t.symm

lemma inverse_frame : ContinuousLinearMap.inverse b.frame = b.iso.symm.toContinuousLinearMap :=
  ContinuousLinearMap.inverse_equiv b.iso

lemma chart_plot {P : Topology.Prism} {p : P} {c : P → FramedPoint}
    (hy : PlotValAt (TangleCategory.Euclidean 2) (fun q => (c q).y) p)
    (hf : PlotValAt FrameSpace (fun q => (c q).frame) p) :
    PlotAt (TangleCategory.Euclidean 2) DiskManifold (fun q => (c q).chart) p (0 : Plane) := by
  have k : PlotAt (TangleCategory.Euclidean 2) FrameSpace
      (fun q _ => (c q).iso.symm.toContinuousLinearMap) p (0 : Plane) :=
    (hf.use.then_smoothGerm (smoothGerm_inverse_at _ (c p).pos.ne')).congr
      (.of_forall fun _ => inverse_frame _)
  have s :
      PlotAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2)
        (fun q => (c q).affineChart) p (0 : Plane) :=
    hy.use.add ((k.prodVec PlotAt.identityMap).apply_smooth _
      (contDiff_fst.clm_apply contDiff_snd) (TangleCategory.Euclidean 2).atlas.dim)
  have m : (c p).affineChart 0 ∈ oval := by rw [affineChart_zero]; exact (c p).inPlate
  apply s.through (oval_here _) Subtype.val_injective
  filter_upwards [s.tendsto.eventually (oval.isOpen.eventually_mem m)]
    with _ t
  exact (chart_eq _ _ t).symm

end FramedPoint

def cylinderEnd (e : Bool) : Manifold.Collars.DiskPoint → Manifold.Collars.planeCylinder.bd.X :=
  cond e Sum.inr Sum.inl

lemma preservesOrientation_cylinderEnd (e : Bool) :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeDisk.orientation
      (if e then Manifold.Collars.planeCylinder.orientedBoundary.orientation else
        Manifold.Collars.planeCylinder.orientedBoundary.orientation.neg) (cylinderEnd e) := by
  cases e
  · exact (Manifold.Collars.negative_cylinder_inl Manifold.Collars.planeDisk).negR
  · exact Manifold.Collars.positive_cylinder_inr Manifold.Collars.planeDisk

lemma localDiffeoAt_cylinderEnd (e : Bool) (x : Manifold.Collars.DiskPoint) :
    LocalDiffeoAt DiskManifold Manifold.Collars.planeCylinder.bd (cylinderEnd e) x :=
  (preservesOrientation_cylinderEnd e).regular x

lemma cylinderBoundary_induction (p : Manifold.Collars.planeCylinder.bd.X → Prop) (h : ∀ e x, p (cylinderEnd e x)) (x) :
    p x := by
  rcases x with (_|_)
  · exact h false _
  · exact h true _

lemma cylinderEnd_eq_iff {e d : Bool} {x y : Manifold.Collars.DiskPoint} :
    cylinderEnd e x = cylinderEnd d y ↔ e = d ∧ x = y := by
  cases e <;> cases d <;> simp [cylinderEnd]
  · exact ⟨Sum.inl.inj, fun h => h ▸ rfl⟩
  · exact ⟨Sum.inr.inj, fun h => h ▸ rfl⟩

def FramedPoint.port (b : FramedPoint) (e : Bool) (c : ℝ) (h : c ≠ 0) :
    Port Manifold.Collars.planeCylinder where
  weight := c
  ne := h
  chart := cylinderEnd e ∘ b.chart
  out := e
  pos := b.chart_positive.comp ((preservesOrientation_cylinderEnd e).pointwise _)

lemma FramedPoint.port_center (b : FramedPoint) (e : Bool) (c : ℝ) (h : c ≠ 0) :
    (b.port e c h).center = cylinderEnd e b.pt :=
  congrArg (cylinderEnd e) b.chart_zero

end

end OAI.Geometry.Skein.WeightedTangle.Crossing
