import OAI.Geometry.ExoticSphere.PageFibration.ProjectedLoops
import OAI.Geometry.Skein.FramedCurve.ProductHeight
import OAI.Geometry.Skein.TorusSlopes.SlopeLinks

/-!
An isotopy straightens disjoint framed circles into ordered stacks of torus curves.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.DisjointCurves
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Skein.FramedCurve
open Manifold.PlanarIsotopy hiding spin_zero spin_add

open PageFibration PageFibration.PuncturedDisk
open Skein.TorusSlopes

private lemma smooth_log {f : Circle → Circle} (s : ∀ x, SmoothAt smoothCircle smoothCircle f x)
    (h : AngleChange (f ∘ spin) 0) :
    ∃ g : Circle → ℝ, (∀ x, SmoothAt smoothCircle R g x) ∧ spin ∘ g = f := by
  obtain ⟨q, c, e, k⟩ := h
  obtain ⟨g, a, d⟩ := as_circle c (sub_eq_zero.mp k).symm
  have z : spin ∘ g = f := by
    funext x
    obtain ⟨t, ht, rfl⟩ := spin_seg.symm.subset (mem_univ x)
    exact (congrArg spin (d ht).symm).trans (e ht).symm
  refine ⟨g, fun x => ?_, z⟩
  obtain ⟨r, b, l⟩ := (spin_here (g x)).immersionAt.ret
  exact (b.comp (show SmoothAt smoothCircle smoothCircle (spin ∘ g) x by rw [z]; exact s x)).congr
    (l.comp_tendsto a.continuousAt)

private lemma homotopy_to_powerMap {f : Circle → Circle}
    (s : ∀ x, SmoothAt smoothCircle smoothCircle f x) :
    ∃ (k : ℤ) (a : ℝ → Circle → Circle), AngleChange (f ∘ spin) k ∧
      a 0 = f ∧ (∀ x, a 1 x = x ^ k) ∧ (∀ p, SmoothAt (R.prod smoothCircle) smoothCircle
          (uncurry a) p) := by
  obtain ⟨c, h⟩ := has_angleChange
    (((show Continuous f from continuous_iff_continuousAt.mpr fun x => (s x).continuous).comp
      spin_cont).continuousOn)
  obtain ⟨k, rfl⟩ := h.int (by simp [PageFibration.spin_zero, spin_one])

  have pow (x) : SmoothAt smoothCircle smoothCircle (fun y : Circle => y ^ k) x :=
    smoothAt_of_global (smooth_power (M := smoothCircle) contMDiff_id k) _
  have w := (angleChange_spin.zpow k).div h
  rw [mul_one, sub_self] at w
  obtain ⟨g, b, e⟩ := smooth_log (fun x => (pow x).divCirc (s x)) w
  refine ⟨k, fun t x => spin (t * g x) * f x,
      h, by simp [PageFibration.spin_zero], fun x => ?_, fun _ => ?_⟩
  · dsimp; rw [one_mul, show spin (g x) = _ from congrFun e x, div_mul_cancel]
  exact ((smoothAt_spin _).comp (smoothAt_fst.smul ((b _).comp smoothAt_snd))).mulCirc
    ((s _).comp smoothAt_snd)

private lemma imm_rotateFiber {x} {f : Circle → Circle} {g : Circle → ℂ}
    (s : SmoothAt smoothCircle smoothCircle f x) (i : ImmersionAt smoothCircle ComplexPlane g x)
      (p) :
    ImmersionAt (smoothCircle.prod R) ambientCylinder (fun q => (f q.1 * spin q.2, g q.1))
      (x, p) := by
  obtain ⟨r, a, e⟩ := i.ret
  have sf : SmoothAt (smoothCircle.prod R) smoothCircle (fun q => f q.1 * spin q.2) (x, p) :=
    (s.comp smoothAt_fst).mulCirc ((smoothAt_spin _).comp smoothAt_snd)
  refine ImmersionAt.of_comp ?_ (sf.pair (i.smoothAt.comp smoothAt_fst))
    ((a.comp (f := Prod.snd) smoothAt_snd).pair smoothAt_fst)
  refine (imm_over sf (LocalDiffeoAt.immersionAt (LocalDiffeoAt.comp
          ((Manifold.Orientation.positive_rotation (f x)).regular _) (spin_here p)))).congr ?_
  filter_upwards [e.comp_tendsto continuousAt_fst] with q h using Prod.ext h.symm rfl

variable {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} {r : PuncturedDisk}
variable (m : TorusChart Z r)

private lemma lift_graphIsotopy {f : ℝ → Circle → Circle} {g : ℝ → Circle → ℂ}
    (s : ∀ p, SmoothAt (R.prod smoothCircle) smoothCircle (uncurry f) p)
    (u : ∀ p, SmoothAt (R.prod smoothCircle) ComplexPlane (uncurry g) p)
    (i : ∀ t x, ImmersionAt smoothCircle ComplexPlane (g t) x) (j : ∀ t, Injective (g t))
    (k : ∀ t x, g t x ∈ r.disk) :
    ∃ a, Ribbon.SmoothFamily R seg a ∧
      ∀ t ∈ seg,
        (a t).s = m.raw '' range (fun x => (f t x, g t x)) ∧
        FrameAgrees m (a t) (range (fun x => (f t x, g t x))) := by
  let C := smoothCircle.prod R
  let stalk : Ribbon C := Ribbon.axial R 0 (1 : ℝ) (one_ne_zero (α := ℝ))
  have ax : stalk.s = {p | p.2 = 0} := Ribbon.axial_s
  let h (t : ℝ) (p : Circle × ℝ) := m.raw (f t p.1 * spin p.2, g t p.1)
  have S (t p) : SmoothAt (R.prod C) W.toOpenManifold (uncurry h) (t, p) :=
    SmoothAt.comp (g := m.raw) (B := ambientCylinder) (C := W.toOpenManifold) (smoothAt_of_preservesOrientation (m.pos _ (k _ _))) (A := R.prod C) (x := (t, p)) (f := fun z => (f z.1 z.2.1 * spin z.2.2, g z.1 z.2.1))
      ((((s _).comp (smoothAt_fst.pair smoothAt_snd.fst)).mulCirc
        ((smoothAt_spin _).comp smoothAt_snd.snd)).pair ((u _).comp (smoothAt_fst.pair smoothAt_snd.fst)))

  have I (t p) : ImmersionAt C W.toOpenManifold (h t) p :=
    ImmersionAt.comp (A := C) (B := ambientCylinder) (C := W.toOpenManifold) (x := p) (g := m.raw)
      (f := fun q : Circle × ℝ => (f t q.1 * spin q.2, g t q.1))
      (LocalDiffeoAt.immersionAt (m.pos _ (k _ _)).regular) (imm_rotateFiber (f := f t) (g := g t) (x := p.1)
        ((s (t, p.1)).comp ((smoothAt_const _).pair smoothAt_id)) (i t p.1) p.2)
  have J (t) : InjOn (h t) stalk.s := by
    rw [ax]
    rintro ⟨x, _⟩ rfl ⟨y, _⟩ rfl e
    exact Prod.ext (j t (congrArg Prod.snd (m.inj (k _ _) (k _ _) e))) rfl
  obtain ⟨a, d, e⟩ := (Ribbon.smoothFamily_const (P := R) compact_seg stalk).map
    (fun _ _ _ _ => S _ _) (fun _ _ _ _ => I _ _) (fun _ _ => J _)
  refine ⟨a, d, fun t ht => ?_⟩
  rw [e _ ht]
  constructor
  · rw [Ribbon.map_s, ax]
    apply Subset.antisymm
    · rintro _ ⟨⟨x, _⟩, rfl, rfl⟩; exact ⟨_, ⟨x, rfl⟩, by simp [h, PageFibration.spin_zero]⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨(x, 0), rfl, by simp [h, PageFibration.spin_zero]⟩
  · rintro _ ⟨x, rfl⟩

    have hx : (x, 0) ∈ stalk.s := ax.symm.subset rfl
    rw [show m.raw _ = uncurry h (t, x,
          0) by simp [h, PageFibration.spin_zero], Ribbon.map_v hx, Ribbon.axial_v hx]
    exact (((VelocityAt.still smoothCircle x).pair VelocityAt.time).post
        (I t (x, 0)).smoothAt).velocity_eq
      (m.velocityAt (f t x) (k t x))

variable {a : ℝ}

def circle (r : PuncturedDisk) (l : BoundaryLabel) (a : ℝ) (x : Circle) :=
  r.center l + polarPoint x a

lemma range_circle (r : PuncturedDisk) (l : BoundaryLabel) (ha : 0 < a) :
    range (circle r l a) = r.levelCircle l a :=
  polarPoint_range _ ha

private lemma eye_circle (r : PuncturedDisk) (l : BoundaryLabel) (ha : 0 < a) :
    LeftInverse (directionFrom (r.center l)) (circle r l a) := by
  intro x; rw [circle, directionFrom, add_sub_cancel_left, unitDirection_polarPoint _ ha]

private lemma imm_circle (r : PuncturedDisk) (l : BoundaryLabel) (ha : 0 < a) (x) :
    ImmersionAt smoothCircle ComplexPlane (circle r l a) x := by
  refine ImmersionAt.of_comp (g := directionFrom (r.center l)) (C := smoothCircle)
    (by rw [(eye_circle r l ha).comp_eq_id]; exact localDiffeoAt_id.immersionAt)
    ((smoothAt_const _).add ((smoothAt_polarPoint _).comp (smoothAt_id.pair (smoothAt_const _)))) ?_
  refine (smoothAt_unitDirection (z := circle r l a x - r.center l) ?_).comp
    (smoothAt_id.sub (smoothAt_const _))
  rw [circle, add_sub_cancel_left]; exact polarPoint_ne _ ha

/-- Linear graph after straightening. -/
def strand (r : PuncturedDisk) (l : BoundaryLabel) (a : ℝ) (k : ℤ) (y : Circle) :=
  (y ^ k, circle r l a y)

structure PeripheralIsotopy (v : BoundaryLoop r) (p : CompactIsotopy ComplexPlane) (a : ℝ) where
  winding : ℤ
  links : ℝ → Ribbon W.toOpenManifold
  run : Ribbon.SmoothFamily R seg links
  projectsToIsotopy : ∀ t ∈ seg, (links t).s ⊆ m.raw '' (Prod.snd ⁻¹' (p.f t '' v.projection))

  start_support : (links 0).s = m.raw '' v.s
  start_frame : FrameAgrees m (links 0) v.s
  end_support : (links 1).s = m.raw '' range (strand r v.port a winding)
  end_frame : FrameAgrees m (links 1) (range (strand r v.port a winding))
  winding_eq : v.port = some false → ∀ c, WindingRatio r.left v.s c → winding = c

theorem straighten_peripheral (v : BoundaryLoop r) {p : CompactIsotopy ComplexPlane}
    (w : p.Within r.disk) (ha : 0 < a)
    (matchup : p.f 1 '' v.projection = r.levelCircle v.port a) :
    Nonempty (PeripheralIsotopy m v p a) := by
  let b := (p.f 1).symm ∘ circle r v.port a
  let g (t : ℝ) := (p.f t) ∘ b
  have g0 : g 0 = b := by unfold g; rw [p.start,id_comp]
  have g1 : g 1 = circle r v.port a :=
    funext fun _ => (p.f 1).apply_symm_apply _
  have V : range b = v.projection := by
    rw [← (image_injective.mpr (show Injective (p.f 1) from (p.f 1).injective)).eq_iff,
      matchup, ← range_comp]
    change range (g 1) = _
    rw [g1, range_circle _ _ ha]
  have bi (x) : ImmersionAt smoothCircle ComplexPlane b x :=
    (localDiffeoAt_diffeo (p.f 1).symm _).immersionAt.comp (imm_circle _ _ ha x)
  have bj : Injective b := (p.f 1).symm.injective.comp (eye_circle _ _ ha).injective
  have mem x := V.subset (mem_range_self x)
  have disk t x : g t x ∈ r.disk := w.maps _ (v.enclosesBoundary.sub (mem x))

  choose f sub using show ∀ x, ∃ u, (u, b x) ∈ v.s by
    intro x; obtain ⟨⟨u, y⟩, h, e⟩ := mem x
    exact ⟨u, e ▸ h⟩
  let L x := (f x, b x)
  have rangeL : range L = v.s := by
    refine Subset.antisymm (range_subset_iff.mpr sub) ?_
    intro z hz; obtain ⟨x, e⟩ := V.symm.subset (LiftedCurve.projection_mem hz)
    exact ⟨x, v.projectedLoop.proj_inj (sub x) hz e⟩
  have sl x : SmoothAt smoothCircle ambientCylinder L x :=
    v.projectedLoop.smoothAt sub (bi x).smoothAt
  have ug z : SmoothAt (R.prod smoothCircle) ComplexPlane (uncurry g) z :=
    (p.smoothAt _).comp (smoothAt_fst.pair ((bi _).smoothAt.comp smoothAt_snd))
  obtain ⟨k, F, S, d0, d1, u⟩ := homotopy_to_powerMap (fun x => (sl x).fst)
  obtain ⟨q, runs, e⟩ := lift_graphIsotopy m u ug
    (fun t x => (localDiffeoAt_diffeo (p.f t) _).immersionAt.comp (bi x))
    (fun t => (p.f t).injective.comp bj)
    disk
  have e0 := e _ seg_zero
  have e1 := e _ seg_one
  rw [d0, g0, rangeL] at e0
  rw [g1, funext d1] at e1
  refine ⟨⟨k, q, runs, fun t ht => ?_, e0.1, e0.2, e1.1, e1.2, ?_⟩⟩
  · rw [(e t ht).1]
    exact image_mono (range_subset_iff.mpr fun x => mem_image_of_mem _ (mem x))

  intro port c cost
  have race : SimpleLoop (L ∘ spin) :=
    ⟨fun _ _ => ((sl _).continuous.comp spin_cont.continuousAt).continuousWithinAt,
     by simp [PageFibration.spin_zero,spin_one],
     fun _ hx _ hy k => seg_smoothLoop hx hy (bj (congrArg Prod.snd k))⟩
  suffices wind : Winding r.left (b ∘ spin) 1 by
    have he := cost _ race (by rw [image_comp, spin_seg, image_univ, rangeL]) 1 wind
    rw [mul_one] at he
    exact S.unique he
  have avoid t : r.left ∉ (g t ∘ spin) '' seg := by
    rintro ⟨x, -, e⟩
    exact (r.disk_iff.mp (disk t (spin x))).2 false e
  obtain ⟨d, start⟩ :=
    has_winding (fun _ _ => ((bi _).continuous.comp spin_cont.continuousAt).continuousWithinAt)
    (g0 ▸ avoid 0)
  have endw : Winding r.left (g 1 ∘ spin) d :=
    Winding.carry (F := fun t => g t ∘ spin) (p := fun _ => r.left)
      (by rwa [g0]) continuousOn_const
      (fun _ _ => ((ug _).continuous.comp
        (continuousAt_fst.prodMk (spin_cont.comp continuous_snd).continuousAt)).continuousWithinAt)
      (fun _ _ => avoid _)
      (fun _ _ => by simp [PageFibration.spin_zero, spin_one])
  have S := endw.angleChange
  rw [g1, port, ← comp_assoc, show r.left = r.center (some false) from rfl,
    (eye_circle r (some false) ha).comp_eq_id] at S
  rw [← S.unique angleChange_spin]
  exact start

end Western.DisjointCurves

end

end OAI.Geometry.ExoticSphere

/-! At the end of straightening, one layer of the stack. Compatibility requires only the raw
points in slot coordinates on whole concentric tori at a range of depths. The frame then
rotates directly. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.DisjointCurves
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Skein.FramedCurve
open Manifold.PlanarIsotopy hiding spin_zero spin_add

open PageFibration PageFibration.PuncturedDisk
open Skein.TorusSlopes

variable {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} {r : PuncturedDisk}

abbrev SmoothThickenedTorus := thickenedTorus.toOpenManifold

/-- Slot, either orientation. -/
structure TorusEmbedding (W : Manifold.Collars.OrientedManifold 3) where
  map : SmoothThickenedTorus.X → W.X
  regular : ∀ x, Skein.FramedFamily.LocalDiffeoAt SmoothThickenedTorus W.toOpenManifold map x
  inj : Injective map

namespace TorusEmbedding

def apply (s : TorusEmbedding W) (a : Ribbon SmoothThickenedTorus) : Ribbon W.toOpenManifold :=
  a.map s.map (fun _ _ => (s.regular _).immersionAt) s.inj.injOn

private local instance : Nonempty SmoothThickenedTorus.X :=
  ⟨((1, 1), ⟨0, by norm_num⟩)⟩

def height (s : TorusEmbedding W) (x : W.X) : Band := (invFun s.map x).2

lemma height_apply (s : TorusEmbedding W) (x) : s.height (s.map x) = x.2 :=
  congrArg Prod.snd (leftInverse_invFun s.inj x)

lemma height_smooth (s : TorusEmbedding W) (x) :
    SmoothAt W.toOpenManifold openBand s.height (s.map x) :=
  ((s.regular x).of_left (g := invFun s.map) (Eventually.of_forall
        (leftInverse_invFun s.inj))).smoothAt.snd

end TorusEmbedding

structure CompatibleFramings (a b : Ribbon W.toOpenManifold) : Prop where
  same : a.s = b.s
  clear : ∀ x ∈ a.s, ∀ p ∈ seg,
    (1-p) • a.v x + p • b.v x ∉ tangent W.toOpenManifold a.s x

lemma CompatibleFramings.disjointUnion {ι : Type} [Finite ι] {a b : ι → Ribbon W.toOpenManifold}
    (sep : Ribbon.PairwiseDisjoint a) (t : ∀ i, CompatibleFramings (a i) (b i)) :
    ∃ sep', CompatibleFramings (Ribbon.many a sep) (Ribbon.many b sep') := by
  have e : (fun i => (a i).s) = (fun i => (b i).s) := funext fun i => (t i).same
  have d : Ribbon.PairwiseDisjoint b := by unfold Ribbon.PairwiseDisjoint; rw [← e]; exact sep
  refine ⟨d, ⟨congrArg iSup e, ?_⟩⟩
  intro x hx p hp
  obtain ⟨i, h⟩ := mem_iUnion.mp hx
  rw [Ribbon.many_v sep h, Ribbon.many_v d ((t i).same.subset h), Ribbon.many_s,
    ← tangent_congr (local_one (fun j => (a j).compact) sep h)]
  exact (t i).clear x h p hp

abbrev RadiusInterval := ↥(Ioo (1/4 : ℝ) (3/8))

structure TorusCoordinates (m : TorusChart Z r) (l : BoundaryLabel) where
  torusEmbedding : TorusEmbedding W
  scale : RadiusInterval → ℝ
  size : ∀ d, scale d ∈ r.size l
  near : ∀ d, ∀ σ ∈ Icc (-1 : ℝ) 1, r.levelCircle l (scale d) ⊆ r.truncatedDisk σ
  scale_inj : Injective scale
  height : RadiusInterval → Band
  distinct : Injective height
  slopeCurve : RadiusInterval → ℤ → FramedSlope
  level : ∀ d k, (slopeCurve d k).height = height d
  layer : ∀ d x y, ∃ q, m.raw (x, circle r l (scale d) y) = torusEmbedding.map (q, height d)
  map_strand : ∀ d k y, m.raw (strand r l (scale d) k y) = torusEmbedding.map ((slopeCurve d k).point y)

namespace TorusCoordinates
variable {m : TorusChart Z r} {l : BoundaryLabel} (A : TorusCoordinates m l)

structure ExceptionalSlopes : Prop where
  order {d d'} : A.scale d < A.scale d' → A.height d < A.height d'
  slope : ∀ d k, (A.slopeCurve d k).slope = (1-2*k, -k)

lemma compatibleFramings {D : RadiusInterval} {k} {a : Ribbon W.toOpenManifold}
    (ss : a.s = m.raw '' range (strand r l (A.scale D) k))
    (v : FrameAgrees m a (range (strand r l (A.scale D) k))) :
    CompatibleFramings a (A.torusEmbedding.apply (A.slopeCurve D k).link) := by
  let g := A.torusEmbedding.height
  let p := A.slopeCurve D k
  let b := A.torusEmbedding.apply p.link
  have level x y : g (m.raw (x, circle r l (A.scale D) y)) = A.height D := by
    obtain ⟨q, e⟩ := A.layer D x y; unfold g; rw [e, A.torusEmbedding.height_apply]
  refine ⟨?_, ?_⟩
  · rw [ss, TorusEmbedding.apply, Ribbon.map_s, FramedSlope.link_s, ← range_comp, ← range_comp]
    exact congrArg range (funext (A.map_strand D k))
  intro x hx t ht k0
  by_cases z : t = 0
  · simp [z] at k0; exact a.out x hx k0
  obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := ss.subset hx
  let q := strand r l (A.scale D) k y
  have sg : SmoothAt W.toOpenManifold openBand g (m.raw q) := by
    rw [A.map_strand]
    exact A.torusEmbedding.height_smooth _
  have lhs : derivAt W.toOpenManifold openBand g (m.raw q) (a.v (m.raw q)) = 0 := by
    rw [v _ (mem_range_self _)]
    have disk : q.2 ∈ r.disk :=
      (levelCircle_enclosesBoundary (A.size D)).sub
        ((range_circle _ _ (size_pos (A.size D))).subset (mem_range_self _))
    refine ((m.velocityAt q.1 disk).post sg).velocity_eq
      ((VelocityAt.still openBand (A.height D)).germ (Eventually.of_forall fun _ => (level _ _).symm))

  have rhs : derivAt W.toOpenManifold openBand g (m.raw q) (b.v (m.raw q)) = p.normalSpeed := by
    rw [A.map_strand]
    unfold b TorusEmbedding.apply
    rw [Ribbon.map_v (p.point_mem y), p.link_v (p.point_mem y),
      ← ContinuousLinearMap.comp_apply,
      ← (A.torusEmbedding.height_smooth _).d_comp (A.torusEmbedding.regular _).smoothAt,
      show A.torusEmbedding.height ∘ A.torusEmbedding.map = Prod.snd from funext A.torusEmbedding.height_apply]
    erw [d_snd]; rfl
  have germ : EqOn g (fun _ => A.height D) a.s := by
    rw [ss]
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact level _ _
  have h := k0 sg (smoothAt_const (A.height D)) (eventually_mem_nhdsWithin.mono fun _ h => germ h)
  rw [d_const, zero_apply, map_add, map_smul, map_smul,
    lhs, rhs, smul_zero, zero_add] at h
  exact smul_ne_zero z p.nonzero h

end TorusCoordinates

lemma exists_orderedStack {ι : Type} [Finite ι] (f : ι → FramedSlope) (s : Set ι)
    (inj : InjOn (FramedSlope.height ∘ f) s) :
    ∃ B : OrderedSlopes, B.framedSlopes.length = s.ncard ∧ ∀ p, p ∈ B.framedSlopes ↔ p ∈
      f '' s := by
  let := Fintype.ofFinite s
  let := LinearOrder.lift' (fun i : s => (f i).height) (fun x y h =>
    Subtype.ext (inj x.property y.property h))
  refine ⟨⟨(Finset.univ.sort (· ≤ ·)).map (fun i : s => f i),
    List.pairwise_map.mpr (Finset.sortedLT_sort _).pairwise⟩, ?_, ?_⟩
  · simp [ncard]
  intro p; simp

lemma TorusEmbedding.graph_stack (s : TorusEmbedding W) (B : OrderedSlopes) :
    (s.apply B.link).penGraph = ⋃ p ∈ B.framedSlopes, (s.apply p.link).penGraph := by
  simp only [TorusEmbedding.apply, OrderedSlopes.link, Ribbon.graph_map, Ribbon.graph_many,
      image_iUnion, iUnion_subtype]

def StandardSlopes (B : OrderedSlopes) : Prop :=
  ∃ n, B.slopes = List.replicate n (1, 0) ∨ B.slopes = List.replicate n (1, 0) ++ [(3, 1)]

private lemma slopes_eq_replicate {l : List FramedSlope} (h : ∀ p ∈ l, p.slope = (1, 0)) :
    l.map FramedSlope.slope = List.replicate l.length (1, 0) := by
  simpa [List.eq_replicate_iff] using h

lemma standardSlopes {B : OrderedSlopes} (h : ∀ p ∈ B.framedSlopes, p.slope = (1, 0)) :
    StandardSlopes B :=
  ⟨_, .inl (slopes_eq_replicate h)⟩

lemma standardSlopes_top {B : OrderedSlopes} {q : FramedSlope} (mem : q ∈ B.framedSlopes)
    (k : q.slope = (3, 1))
    (h : ∀ p ∈ B.framedSlopes, p ≠ q → p.slope = (1, 0) ∧ p.height < q.height) :
    StandardSlopes B := by
  obtain ⟨l, r, e⟩ := List.append_of_mem mem
  rw [e] at h
  have g := List.pairwise_append.mp (e ▸ B.heights_increasing)
  have a := slopes_eq_replicate (fun p hp => (h p (List.mem_append_left _ hp)
    (ne_of_apply_ne _ (g.2.2 p hp q List.mem_cons_self).ne)).1)
  cases r with
  | nil => exact ⟨l.length,.inr (by rw [OrderedSlopes.slopes,e,List.map_append,a,List.map_singleton,k])⟩
  | cons p r =>
    have f := (List.pairwise_cons.mp g.2.1).1 p List.mem_cons_self
    exact (f.not_gt (h p (by simp) (ne_of_apply_ne _ f.ne.symm)).2).elim

end Western.DisjointCurves

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.DisjointCurves
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Skein.FramedCurve
open Manifold.PlanarIsotopy hiding spin_zero spin_add

open PageFibration PageFibration.PuncturedDisk
open Skein.TorusSlopes

variable {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} {r : PuncturedDisk}
variable {m : TorusChart Z r}
variable (A : ∀ l, TorusCoordinates m l)

private lemma cut_narrows {σ : ℝ} (c : σ ∈ Icc (-1 : ℝ) 1) :
    σ ∈ seamInterval := seamInterval_of (Icc_subset_Icc (by norm_num) (by norm_num) c)

def half (Z : SeamCoordinates W) (r : PuncturedDisk) (σ : ℝ) :=
  {x | r.orientHeight (Z.height x) < r.orientHeight σ}

/-- Straightening of one side. Movement stays within the cut. -/
structure StackIsotopy (F : LoopFamily r) (σ : ℝ) where
  sourceLink : Ribbon W.toOpenManifold
  targetLink : Ribbon W.toOpenManifold
  source : sourceLink.s = m.raw '' F.supportUnion
  verticalFrame : FrameAgrees m sourceLink F.supportUnion
  motion : Ribbon.IsotopicIn (fun a => a.s ⊆ half Z r σ) sourceLink targetLink
  stack : BoundaryLabel → OrderedSlopes
  result : targetLink.penGraph = ⋃ l, ((A l).torusEmbedding.apply (stack l).link).penGraph
  count : (stack (some false)).framedSlopes.length = F.count
  slopeParity : (A (some false)).ExceptionalSlopes →
    (∀ p ∈ (stack (some false)).framedSlopes, Odd p.slope.1) ∧
      (F.AtMostOneTwist → StandardSlopes (stack (some false)))

private structure SimultaneousIsotopy (F : LoopFamily r) (σ : ℝ) where
  depth : F.ι → RadiusInterval
  inj : Injective depth
  baseIsotopy : CompactIsotopy ComplexPlane
  within : baseIsotopy.Within (r.truncatedDisk σ)
  endsOnCircle : ∀ i,
    baseIsotopy.f 1 '' (F.component i).projection =
      r.levelCircle (F.component i).port ((A (F.component i).port).scale (depth i))
  isotopy : ∀ i, PeripheralIsotopy m (F.component i) baseIsotopy ((A (F.component i).port).scale (depth i))

variable {σ : ℝ}

private lemma exists_simultaneousIsotopy [BoundaryClassification] (F : LoopFamily r)
    (c : σ ∈ Icc (-1 : ℝ) 1)
    (h : F.Within σ) : Nonempty (SimultaneousIsotopy A F σ) := by
  obtain ⟨f, j⟩ := Countable.exists_injective_nat F.ι
  have : Infinite RadiusInterval := (Ioo_infinite (by norm_num)).to_subtype
  let d := Infinite.natEmbedding RadiusInterval ∘ f
  have k : Injective d := (Infinite.natEmbedding RadiusInterval).injective.comp j
  let l i := (F.component i).port
  let s i := r.levelCircle (l i) ((A (l i)).scale (d i))
  have g : Pairwise (Disjoint on s) := by
    intro i j n
    refine disjoint_left.mpr fun _ x y => ?_
    obtain ⟨e, t⟩ := levelCircle_eq_of ((A (l i)).size (d i)) ((A (l j)).size (d j)) x y
    rw [e] at t
    exact n (k ((A _).scale_inj t))
  obtain ⟨p, w, e, mouth, matches'⟩ := match_lobes (v := s) (cut_narrows c)
    (fun i => (F.component i).enclosesBoundary)
    (fun i => levelCircle_enclosesBoundary ((A _).size _)) (fun i => (F.projection_sub i).trans h)
    (fun i => (A _).near _ _ c)
    F.sep g
  unfold s l at matches'
  have t i : p.f 1 '' (F.component i).projection =
      r.levelCircle (l i) ((A (l i)).scale (d (e i))) := by
    unfold l; rw [matches', mouth]
  exact ⟨⟨d ∘ e, k.comp e.injective, p, w, t, fun i =>
    Classical.choice (straighten_peripheral m _ (w.mono inter_subset_left)
      (size_pos ((A _).size _)) (t i))⟩⟩

variable {A} {F : LoopFamily r}

private def SimultaneousIsotopy.slopeCurve (a : SimultaneousIsotopy A F σ) (i : F.ι) :=
  (A (F.component i).port).slopeCurve (a.depth i) (a.isotopy i).winding

private lemma SimultaneousIsotopy.slopeCurve_eq (a : SimultaneousIsotopy A F σ) {i : F.ι} {l}
    (e : (F.component i).port = l) :
    a.slopeCurve i = (A l).slopeCurve (a.depth i) (a.isotopy i).winding :=
  by subst l; rfl

private lemma SimultaneousIsotopy.slopeParity (a : SimultaneousIsotopy A F σ) {B : OrderedSlopes}
    (e : ∀ p, p ∈ B.framedSlopes ↔ p ∈ a.slopeCurve '' F.leftComponents)
    (u : (A (some false)).ExceptionalSlopes) :
    (∀ p ∈ B.framedSlopes, Odd p.slope.1) ∧ (F.AtMostOneTwist → StandardSlopes B) := by
  let l := some false
  constructor
  · intro p hp; obtain ⟨i, h, rfl⟩ := (e p).mp hp
    rw [a.slopeCurve_eq h, u.slope]
    exact ⟨-(a.isotopy i).winding, by dsimp; ring⟩
  have zero i (hi : i ∈ F.leftComponents) (h : WindingRatio r.left (F.component i).s 0) :
      (a.slopeCurve i).slope = (1, 0) := by
    rw [a.slopeCurve_eq hi, u.slope, show (a.isotopy i).winding =
        0 by exact_mod_cast (a.isotopy i).winding_eq hi _ h]
    norm_num
  rintro (f | ⟨j,hj,c,h⟩)
  · refine standardSlopes (fun p hp => ?_)
    obtain ⟨i, hi, rfl⟩ := (e p).mp hp
    exact zero i hi (f i hi)
  refine standardSlopes_top ((e _).mpr (mem_image_of_mem _ hj)) ?_ ?_

  · rw [a.slopeCurve_eq hj, u.slope,
      show (a.isotopy j).winding = -1 by exact_mod_cast (a.isotopy j).winding_eq hj _ c]
    norm_num
  intro p hp
  obtain ⟨i, hi, rfl⟩ := (e p).mp hp
  intro n
  obtain ⟨cost, sub⟩ := h i hi (ne_of_apply_ne _ n)
  refine ⟨zero i hi cost, ?_⟩
  change (F.component i).port = l at hi
  change (F.component j).port = l at hj
  rw [a.slopeCurve_eq hi, a.slopeCurve_eq hj, (A l).level, (A l).level]
  apply u.order
  have k := image_mono (f := a.baseIsotopy.f 1) sub
  erw [diffeo_innerRegion, a.endsOnCircle, a.endsOnCircle, hi, hj] at k
  obtain ⟨z, hz⟩ :=
    (levelCircle_enclosesBoundary ((A l).size (a.depth i))).smoothJordanCurve.connected.nonempty
  have m : (z : ℂ) ∈ innerRegion (r.levelCircle l ((A l).scale (a.depth j))) := k hz
  rw [levelCircle, sphere_innerRegion _ (size_pos ((A l).size (a.depth j))), Metric.mem_ball,
    Metric.mem_sphere.mp hz] at m
  exact m

private lemma CompatibleFramings.moveIn {a b : Ribbon W.toOpenManifold} (h : CompatibleFramings a b)
    {U} (c : a.s ⊆ U) : Ribbon.IsotopicIn (fun a => a.s ⊆ U) a b := by
  obtain ⟨f, d, e⟩ := (linear_ribbonFamily h.same h.clear).exists_smoothFamily
  refine ⟨f, Ribbon.ext (e _ seg_zero).1 ?_, Ribbon.ext ((e _ seg_one).1.trans h.same) ?_,
    d, fun t ht => (e t ht).1.subset.trans c⟩
  · rw [(e _ seg_zero).1]
    exact fun x hx => by simpa using (e _ seg_zero).2 x hx
  · rw [(e _ seg_one).1]
    exact fun x hx => by simpa using (e _ seg_one).2 x hx

theorem exists_stackIsotopy [BoundaryClassification] (A : ∀ l, TorusCoordinates m l)
    (F : LoopFamily r)
    (c : σ ∈ Icc (-1 : ℝ) 1) (h : F.Within σ) :
    Nonempty (StackIsotopy A F σ) := by
  obtain ⟨a⟩ := exists_simultaneousIsotopy A F c h
  have inBay t i :
      a.baseIsotopy.f t '' (F.component i).projection ⊆ r.truncatedDisk σ :=
    (a.within.maps t).mono_left ((F.projection_sub i).trans h) |>.image_subset
  have sep t (ht : t ∈ seg) : Ribbon.PairwiseDisjoint (fun i => (a.isotopy i).links t) := by
    intro i j n
    refine disjoint_left.mpr fun _ hi hj => ?_
    obtain ⟨x, u, rfl⟩ := (a.isotopy i).projectsToIsotopy t ht hi
    obtain ⟨y, v, e⟩ := (a.isotopy j).projectsToIsotopy t ht hj
    obtain rfl := m.inj (inBay t j v).1 (inBay t i u).1 e

    exact disjoint_left.mp (disjoint_image_of_injective
      (show Injective (a.baseIsotopy.f t) from (a.baseIsotopy.f t).injective) (F.sep n)) u v
  obtain ⟨f, q, e⟩ := Ribbon.smoothFamily_many (fun i => (a.isotopy i).run) sep
  let x := f 0
  have move : Ribbon.IsotopicIn (fun a => a.s ⊆ half Z r σ) x (f (1 : ℝ)) := by
    refine ⟨f, rfl, rfl, q, fun t ht => ?_⟩
    beta_reduce
    rw [e t ht, Ribbon.many_s]
    refine iUnion_subset fun i => ((a.isotopy i).projectsToIsotopy t ht).trans ?_
    rintro _ ⟨⟨x, y⟩, u, rfl⟩
    have b := inBay t i u
    rw [half, mem_ofPred, m.height_eq _ b.1]
    exact ((r.truncatedDisk_iff (wide_of (cut_narrows c))).mp b).2
  let j i := (F.component i).port
  let pen i := (A (j i)).torusEmbedding.apply (a.slopeCurve i).link
  have d i : CompatibleFramings ((a.isotopy i).links 1) (pen i) :=
    (A _).compatibleFramings (a.isotopy i).end_support (a.isotopy i).end_frame
  obtain ⟨sep', twin⟩ := CompatibleFramings.disjointUnion (sep _ seg_one) d
  rw [← e _ seg_one] at twin
  let dst := Ribbon.many pen sep'
  choose stack len mem using fun l => exists_orderedStack a.slopeCurve {i | j i = l} (by
    intro i hi k hk e
    rw [comp_apply, comp_apply, a.slopeCurve_eq hi, a.slopeCurve_eq hk, (A l).level,
        (A l).level] at e
    exact a.inj ((A l).distinct e))

  refine ⟨⟨x, dst, ?_, ?_, move.trans (twin.moveIn move.stop), stack, ?_, len _,
        a.slopeParity (mem _)⟩⟩
  · unfold x
    rw [e _ seg_zero, Ribbon.many_s, LoopFamily.supportUnion, image_iUnion]
    exact iUnion_congr fun i => (a.isotopy i).start_support
  · intro z hz
    obtain ⟨i, h⟩ := mem_iUnion.mp hz
    have u : m.raw z ∈ ((a.isotopy i).links 0).s :=
      (a.isotopy i).start_support.symm.subset (mem_image_of_mem _ h)
    unfold x; rw [e _ seg_zero, Ribbon.many_v (sep _ seg_zero) u]
    exact (a.isotopy i).start_frame z h
  · unfold dst; rw [Ribbon.graph_many]
    simp only [TorusEmbedding.graph_stack]
    refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun l =>
      iUnion_subset fun p => iUnion_subset fun hp => ?_)
    · intro _ hz; exact mem_iUnion_of_mem (j i) (mem_iUnion_of_mem (a.slopeCurve i)
        (mem_iUnion_of_mem ((mem _ _).mpr ⟨i, rfl, rfl⟩) hz))
    · obtain ⟨i, e', rfl⟩ := (mem _ _).mp hp
      change j i = l at e'; subst l
      intro _ hz; exact mem_iUnion_of_mem i hz

variable {k : Bool} {p : TorusChart Z leftProduct} {q : TorusChart Z (rightModel k)}
variable {A : ∀ l, TorusCoordinates p l} {B : ∀ l, TorusCoordinates q l}
variable {F : LoopFamily leftProduct} {G : LoopFamily (rightModel k)}

lemma StackIsotopy.combineSides (u : StackIsotopy A F σ) (v : StackIsotopy B G σ) :
    ∃ s t : Ribbon W.toOpenManifold, s.s = p.raw '' F.supportUnion ∪ q.raw '' G.supportUnion ∧
      FrameAgrees p s F.supportUnion ∧ FrameAgrees q s G.supportUnion ∧
      Ribbon.Isotopic s t ∧ t.penGraph = u.targetLink.penGraph ∪ v.targetLink.penGraph := by
  obtain ⟨a, i, j, h, wa⟩ := u.motion
  obtain ⟨b, i', j', h', wb⟩ := v.motion
  have d t (ht : t ∈ seg) : Disjoint (a t).s (b t).s := by
    refine Disjoint.mono (wa t ht) (wb t ht) (disjoint_left.mpr fun _ x y => ?_)
    unfold half orientHeight at x y; rw [show (rightModel k).side = true by cases k <;> rfl] at y
    exact (neg_lt_neg (show _ < σ from x)).not_gt y
  obtain ⟨f, r, e⟩ := Ribbon.smoothFamily_union h h' d
  refine ⟨f 0, f (1 : ℝ), ?_, ?_, ?_, ⟨f, rfl, rfl, r⟩, ?_⟩
  · rw [e _ seg_zero, Ribbon.union_s, i, i', u.source, v.source]
  · intro x hx
    have l : p.raw x ∈ (a 0).s := by rw [i,u.source]; exact mem_image_of_mem _ hx
    rw [e _ seg_zero, Ribbon.union_left _ l, i]
    exact u.verticalFrame x hx

  · intro x hx
    have l : q.raw x ∈ (b 0).s := by rw [i',v.source]; exact mem_image_of_mem _ hx
    rw [e _ seg_zero, Ribbon.union_right _ l, i']
    exact v.verticalFrame x hx
  · rw [e _ seg_one, Ribbon.graph_union, j, j']

end Western.DisjointCurves

end

end OAI.Geometry.ExoticSphere
