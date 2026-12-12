import OAI.CategoryTheory.BigradedDG.PerfectHulls
import OAI.Geometry.ExoticSphere.Annulus.WritheNormalization
import OAI.Geometry.ExoticSphere.Diagram.CorrectionInvariance
import OAI.Geometry.ExoticSphere.Diagram.CrossingEvaluation
import OAI.Geometry.ExoticSphere.Diagram.SkeinCoordinates
import OAI.Geometry.ExoticSphere.DiskSubstitution.SlotStraightening
import OAI.Geometry.ExoticSphere.Excision.PhaseLift
import OAI.Geometry.ExoticSphere.PlanarTrace.ExpandedTwist
import OAI.Geometry.Skein.SignedDisk.TangleCategory.BraidEndomorphisms
import OAI.Geometry.Skein.SignedDisk.TangleCategory.WordComplex
import OAI.Geometry.Skein.SolidTorus.ExteriorLinks

/-!
Evaluate mixed diagrams by normalized local rules, with compatibility under placement of a tube and
removal of a circle.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

section Bubble

attribute [local irreducible] DotEvaluation.coloredValues

variable {w v : BarrelFrame}

lemma circleRemoval (i : Disk.Barrel.Tangle .nil w) (j : Disk.Barrel.Tangle .nil v)
    (c : IsConnected i.support) (z : j.support = ∅) :
    j.matching.addCircle.erase.Similar i.matching := by
  obtain ⟨x, h⟩ := c.nonempty
  let f : LocallyConstantColor j.support × Bool ≃ LocallyConstantColor i.support :=
    ⟨fun a => LocallyConstantColor.make (continuousOn_const (c := a.2)),
     fun a => (LocallyConstantColor.make (continuousOn_const (c := false)), a.color x),
     fun _ => Prod.ext (LocallyConstantColor.ext (fun _ m => ((z.subset) m).elim))
       (LocallyConstantColor.make_eq _ h),
     fun a => LocallyConstantColor.ext (fun _ m =>
       (LocallyConstantColor.make_eq _ m).trans (c.isPreconnected.constant a.continuousOn h m))⟩
  exact ⟨⟨f, fun _ => rfl, fun _ => rfl, fun x => x.elim⟩⟩

/-- Barrel-data of the pair. -/
structure CircleRemoval (w v : BarrelFrame) : Prop where
  plus : Disk.Barrel.Tangle .nil w
  less : Disk.Barrel.Tangle .nil v
  connected : IsConnected plus.support
  remainder_support_empty : less.support = ∅
  level : Flat w
  vertical : PositiveVertical w

variable {F : Skein.TangleOperad}

lemma DotEvaluation.dottedLabel (R : DotEvaluation F) (p : CircleRemoval w v) :
    (F.disk .nil).Deloops (p.less.value F) (p.plus.value F) := by
  have big := R.diskRules.flat_sky p.plus p.level p.vertical
  have small :=
    R.diskRules.flat_sky p.less (fun _ a b => (p.remainder_support_empty.subset ⟨a, b⟩).elim)
    (fun _ a b => (p.remainder_support_empty.subset ⟨a, b⟩).elim)
  obtain ⟨_, t, h⟩ := small.addCircle
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.Deloops.diagonalRetract_more ⟨_, rfl, h⟩
    ((t.erase.similar (circleRemoval _ _ p.connected p.remainder_support_empty)).like big)

private lemma crossingCount_zero (i : Disk.Barrel.Tangle .nil w) (l : Flat w)
    (s : PositiveVertical w) (g) :
    CrossingWritheCount w g 0 := by
  have f : TransverseBoundary w := by
    intro x m h
    obtain ⟨b, j, _⟩ := (i.boundaryGerm.on_rim m).mp h
    cases b <;> exact Fin.elim0 j
  refine ⟨f, s,∅, 0, ?_, by simp, by simp⟩
  rintro x y ⟨a, b, c, d, e, k⟩
  rw [l x a b, l y c d] at k
  exact (lt_irrefl _ k).elim

lemma WritheNormalization.splitLocalCircle (T : WritheNormalization F)
    {N : Manifold.Collars.CollaredPiece 2} (c : Chart N.inside.orientation)
    {w v : Frame (Inner N)}
    (t : CompactFraming (Inner N) w) (s : CompactFraming (Inner N) v)
    (e : w =ᶠ[𝓝ˢ c.slotᶜ] v)
    (p : CircleRemoval (c.read w) (c.read v))
    (h : PhaseMode) :
    WritheRelation N.inside.orientation (.blueLink w t) (.blueLink v s) 0 ∧
    ∃ i : Skein.TangleOperad.Color h N, ∃ x ∈ T.coloredValues i (.blueLink w t), ∃ y ∈
      T.coloredValues i (.blueLink v s),
      (F.category i).Deloops y x := by
  constructor
  · refine WritheRelation.replaceInChart (a := 0) (b := 0) c ⟨e, .rfl⟩ ?_ ?_
    · left
      unfold combinedFrame; rw [show (ColoredLink.blueLink w t).red = 0 from rfl, add_zero]
      exact crossingCount_zero p.plus p.level p.vertical _
    · left
      unfold combinedFrame; rw [show (ColoredLink.blueLink v s).red = 0 from rfl, add_zero]
      exact crossingCount_zero p.less (fun _ a b => (p.remainder_support_empty.subset ⟨a, b⟩).elim)
        (fun _ a b => (p.remainder_support_empty.subset ⟨a, b⟩).elim) _

  obtain ⟨i, l⟩ := T.framedDiagrams.live_exists h N (cohomologyClass _ w)
  let B : InhabitedPort := ⟨.nil, ⟨p.plus.diskTangle⟩⟩
  obtain ⟨g, a⟩ := DotEvaluation.unaryExterior (B := B) t p.plus l
  have b : DotEvaluation.UnaryExterior B c v g :=
    DotEvaluation.unaryExterior_congr a (fun _ m =>
      (e.filter_mono (nhds_le_nhdsSet (show _ ∈ c.slotᶜ from exterior_iff.mp m ()))).eq_of_nhds)
  obtain ⟨_, q, x⟩ := T.exists_lift_of_unaryExterior t p.plus a l.closed
  obtain ⟨_, r, y⟩ := T.exists_lift_of_unaryExterior s p.less b l.closed
  have bud :=
    CategoryTheory.BigradedDG.Morita.BundledCategory.Deloops.of_map (T.ff B h)
      ((T.dottedLabel p).diagonalRetract r.symm q.symm)
  exact ⟨i, _, x, _, y, bud.map (T.slot B i g)⟩

end Bubble

section Ring

open Manifold.Gluing Manifold.Cutting

variable {M : OpenManifold 3} {o : Orientation.Field M} {a b : Ribbon M}

/-- Barrel version of `Ribbon.LocalPrism`. -/
structure IsolatedCircle (c : Chart o) (a b : Ribbon M) : Prop where
  loop : IsConnected (barrel ∩ c.f ⁻¹' a.s)
  high (x : Solid) : x ∈ barrel → c.f x ∈ a.s →
    x ∈ bore ∧ x.2 = 0 ∧ ∃ r : ℝ, 0 < r ∧ a.v (c.f x) = r • derivAt ambientSpace M c.f x Diagram.vertical
  less : b.s = a.s \ c.area
  same : EqOn a.v b.v b.s

namespace IsolatedCircle
variable {c : Chart o} (g : IsolatedCircle c a b)

variable {w : Frame M} (f : a.CompatibleFrame w)

lemma jig (c : Chart o) (t : CompactFraming M w) (n : ∀ x ∈ rim, c.f x ∉ Skein.TangleCategory.support w) :
    Disk.Barrel.Tangle .nil (c.read w) := by
  refine c.tangle ?_ (fun y _ => t.frameRegularity y)
  unfold Chart.boundaryGerm BoundaryGerm
  rw [Ends.nil_lining]
  apply eventually_nhdsSet_iff_forall.mpr
  intro x m
  filter_upwards [(c.regular m.1).continuous.eventually ((t.frameRegularity _).off (n x m))] with y
    hy
  change (w (c.f y)).comp _ = 0
  rw [zero_of_off hy]; rfl

include g f

lemma frame_pos_on_support {x} (m : x ∈ barrel) (h : x ∈ Skein.TangleCategory.support (c.read w)) :
    x.2 = 0 ∧ 0 < c.read w x Diagram.vertical 0 := by
  have k : c.f x ∈ a.s := f.supp ▸ (c.regular m).supp_iff.mp h
  obtain ⟨_, z, r, l, e⟩ := g.high x m k
  have t := f.good _ k
  rw [e, map_smul] at t
  exact ⟨z, (mul_pos_iff_of_pos_left l).mp t⟩

lemma circleRemoval {v : Frame M} (t : CompactFraming M w) (s : CompactFraming M v)
    (h : b.CompatibleFrame v) :
    CircleRemoval (c.read w) (c.read v) := by
  have z x (m : x ∈ barrel) : c.f x ∉ Skein.TangleCategory.support v := by
    rw [h.supp, g.less]
    exact fun n => n.2 ⟨x, m, rfl⟩
  have r x (m : x ∈ rim) : c.f x ∉ Skein.TangleCategory.support w :=
    fun n => m.2 (g.high x m.1 (f.supp ▸ n)).1

  refine ⟨jig _ t r, jig _ s (fun x m => z x m.1), ?_, ?_,
    fun _ m n => (g.frame_pos_on_support f m n).1, fun _ m n => (g.frame_pos_on_support f m n).2⟩
  · convert g.loop using 1
    rw [← f.supp]
    ext x; exact and_congr_right (fun m => (c.regular m).supp_iff)
  · exact eq_empty_iff_forall_notMem.mpr fun x m => z x m.1 ((c.regular m.1).supp_iff.mp m.2)

lemma shorten [T2Space M.X] (t : CompactFraming M w) :
    ∃ v, CompactFraming M v ∧ b.CompatibleFrame v ∧ w =ᶠ[𝓝ˢ c.slotᶜ] v := by
  have h : ClopenInSupport w c.area :=
    ⟨t.compact.isClosed.inter c.compact_area.isClosed,
      by rw [f.supp,← g.less]; exact b.compact.isClosed⟩
  refine ⟨_, t.restrictFrame h.compl, ⟨by rw [restrictFrame_supp, f.supp, g.less]; rfl, ?_⟩, ?_⟩
  · intro x m
    have k := g.less.subset m
    rw [restrictFrame, piecewiseFrame_in _ _ _ k.2, ← g.same m]
    exact f.good x k.1
  have e : c.slotᶜ ⊆ (Skein.TangleCategory.support w ∩ c.area)ᶜ := by
    rintro _ n ⟨k, x, m, rfl⟩
    exact n ⟨x, (g.high x m (f.supp ▸ k)).1, rfl⟩
  filter_upwards [h.closed.isOpen_compl.mem_nhdsSet.mpr e] with x k
  by_cases m : x ∈ c.area
  · exact (zero_of_off fun n => k ⟨n, m⟩).trans (piecewiseFrame_out c.areaᶜ w 0
        (show x ∈ _ from not_not.mpr m)).symm
  exact (piecewiseFrame_in _ _ _ m).symm

end IsolatedCircle

end Ring

section Froth

attribute [local irreducible] WritheNormalization.normalizedValues
attribute [local irreducible] DotEvaluation.coloredValues

namespace WritheNormalization

variable {F : Skein.TangleOperad} (T : WritheNormalization F)
variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M}
  {u : Charge M.inside}
variable {a b : Ribbon (Inner M)} {m n : ColoredLink (Inner M)}
variable {k l : ℤ} {x y : F.category i}

variable {N : Manifold.Collars.CollaredPiece 2}

lemma splitPlacedCircle (f : Manifold.Collars.OrientedEmbedding N.inside M.inside)
    (r : LocalCrossings.AvoidsPrescribedSet f)
    {p q : Ribbon (Inner N)} {c} (g : IsolatedCircle (o := N.inside.orientation) c p q) :
    (x ∈ T.normalizedValues i u (p.place f) k ↔
      ∃ y ∈ T.normalizedValues i u (q.place f) k, CircleSplitting (F.category i) x y) := by
  obtain ⟨w, t, l⟩ := T.framedDiagrams.orient N.inside p
  obtain ⟨v, s, b, d⟩ := g.shorten l t
  obtain ⟨a, j, z, hz, y, hy, bud⟩ := T.splitLocalCircle c t s d (g.circleRemoval l t s b) h
  let m : Bool → ColoredLink (Inner N) := both (.blueLink w t) (.blueLink v s)
  let p' : Bool → Ribbon (Inner M) := both (p.place f) (q.place f)
  have through (e) (x) (h : x ∈ T.normalizedValues i u (p' e) k) :
      ∃ y : Bool → F.category i, y e = x ∧ (∀ b, y b ∈ T.normalizedValues i u (p' b) k) ∧
        (F.category i).Deloops (y true) (y false) := by
    obtain ⟨B, d, Y, t, v⟩ := T.realizesSimultaneously (k := k) (allowsRedCorrection_margin r) m p'
      (by intro i; rw [add_zero]; cases i; exact l.place _; exact b.place _)
      (fun _ => 0) (fun _ => 0) true
      (by intro i; cases i; exact a; exact .refl _)
      (j := j) (z := both z y)
      (fun | false => ⟨_,hz,⟨.refl ..⟩⟩ | true => ⟨_,hy,⟨.refl ..⟩⟩)
      (x := x) e (by rwa [add_zero])
    exact ⟨Y, t, fun i => add_zero k ▸ (v i).1,
      (bud.map B).shift (v true).2.some (v false).2.some⟩
  constructor
  · intro h
    obtain ⟨_, rfl, t, g⟩ := through false x h
    exact ⟨_, t true, g.pair (F.shift i)⟩
  rintro ⟨y, h, pair⟩
  obtain ⟨_, rfl, t, g⟩ := through true y h
  simpa only [mul_zero, add_zero] using T.shift (t false) (g.compare pair).some.change

end WritheNormalization

end Froth

section Mat

open Manifold.Gluing Manifold.Cutting

variable {M : OpenManifold 3} {o : Orientation.Field M} {a b : Ribbon M}

structure IsolatingChart (k : Prism) (z : ℝ) where
  e : Solid ≃ₜ Solid
  pose (x) : Manifold.Orientation.PreservesOrientationAt spaceOrientation spaceOrientation e x
  preservesPositiveVertical (x) : ∃ r : ℝ, 0 < r ∧ derivAt ambientSpace ambientSpace e x Diagram.vertical = r • Diagram.vertical
  maps : MapsTo e barrel k.block
  covers (x : Solid) : e x ∈ k.center → (e x).2 = z → x ∈ bore ∧ x.2 = 0

lemma carpet (pad : ∀ (k : Prism) (z : ℝ), z ∈ k.z.op → Nonempty (IsolatingChart k z))
    (g : Ribbon.LocalPrism o a b) :
    ∃ c : Chart o, IsolatedCircle c a b := by
  obtain ⟨k, f, p, i, l, ⟨z, h⟩, w, both⟩ := g
  have m : z ∈ k.z.op := by
    obtain ⟨x, t, u⟩ := l.nonempty
    obtain ⟨s, rfl, _⟩ := h x t u
    exact s.2
  obtain ⟨q⟩ := pad k z m
  let c : Chart o := ⟨f ∘ q.e,
    fun x m => (q.pose x).comp (p _ (q.maps m)),
    i.comp q.e.injective.injOn q.maps⟩
  have big (x) (m : q.e x ∈ k.block) (t : f (q.e x) ∈ a.s) :
      x ∈ bore ∧ x.2 = 0 :=
    q.covers x (h _ m t).1 (h _ m t).2.1
  refine ⟨c, ?_, ?_, ?_, both⟩
  · convert q.e.isConnected_preimage.mpr l using 1
    ext x
    exact ⟨fun k => ⟨q.maps k.1, k.2⟩, fun k => ⟨bore_subset (big x k.1 k.2).1, k.2⟩⟩
  · intro x m t
    obtain ⟨g, s⟩ := big x (q.maps m) t
    obtain ⟨_, _, r, h, j⟩ := h _ (q.maps m) t
    obtain ⟨z, k, v⟩ := q.preservesPositiveVertical x
    refine ⟨g, s, r/z, div_pos h k, ?_⟩
    change a.v (f (q.e x)) = _ • derivAt ambientSpace M (f ∘ q.e) x Diagram.vertical
    rw [j, (LocalDiffeoAt.smoothAt (p _ (q.maps m)).regular).d_comp
        (LocalDiffeoAt.smoothAt (q.pose _).regular),
      ContinuousLinearMap.comp_apply, v, map_smul, smul_smul, div_mul_cancel₀ _ k.ne']
  rw [w]
  ext x
  constructor
  · rintro ⟨a, b⟩
    refine ⟨a, ?_⟩
    rintro ⟨y, m, rfl⟩
    exact b ⟨_, q.maps m, rfl⟩
  rintro ⟨a, b⟩
  refine ⟨a, ?_⟩
  rintro ⟨y, m, rfl⟩
  obtain ⟨x, rfl⟩ := q.e.surjective y
  exact b ⟨x, bore_subset (big x m a).1, rfl⟩

end Mat

section Carpet

open Diagram.CrossingNormalization

private lemma middle_span (s : Interval) (z : ℝ) (m : z ∈ s.op) :
    ∃ k : Interval, k.cl ⊆ s.cl ∧ CrossingNormalization.interval k 0 = z := by
  let r := min (z-s.lo) (s.hi-z)
  have p : 0 < r := lt_min (sub_pos.mpr m.1) (sub_pos.mpr m.2)
  refine ⟨⟨z-r, z+r, by linarith⟩,
    Icc_subset_Icc (show _ ≤ z-r from by linarith [show r ≤ _ from min_le_left ..])
      (by linarith [show r ≤ _ from min_le_right ..]),?_⟩
  rw [interval_zero]; unfold middle; dsimp; ring

lemma exists_isolatingChart (k : Prism) (z : ℝ) (m : z ∈ k.z.op) :
    Nonempty (IsolatingChart k z) := by
  obtain ⟨w, s, rfl⟩ := middle_span k.z z m
  let η u := (CrossingNormalization.interval u).iso.toHomeomorph
  let e := ((η k.x).prodCongr (η k.y)).prodCongr (η w)
  have p (x) : Manifold.Orientation.PreservesOrientationAt spaceOrientation spaceOrientation e x :=
    (((CrossingNormalization.interval k.x).positive.pointwise _).prod ((CrossingNormalization.interval k.y).positive.pointwise _)).neg.prod
      ((CrossingNormalization.interval w).positive.pointwise _)
  refine ⟨⟨e, p, ?_, ?_, ?_⟩⟩
  · intro x
    exact ⟨_, radius_pos w, vertical_affine (LocalDiffeoAt.smoothAt (p x).regular)
      (c := (e x).1) (b := middle w) (fun _ => rfl)⟩
  · intro x m
    have a := LocalCrossings.barrel_cube m
    exact ⟨⟨(interval_mem ..).mpr a.1.1, (interval_mem ..).mpr a.1.2⟩,
        s ((interval_mem ..).mpr a.2)⟩
  · intro x m j
    have lt u v (m : CrossingNormalization.interval u v ∈ u.op) : |v| < 1 :=
      abs_lt.mpr (((CrossingNormalization.interval u).maps_Ioo (interval_lo _) (interval_hi _) v).mp m)
    have z : x.2 = 0 := (CrossingNormalization.interval w).inj j
    refine ⟨⟨lt k.x x.1.1 m.1.1, ?_⟩, z⟩
    rw [normalCoords, z, Boundary.norm_tip]
    exact lt k.y x.1.2 m.1.2

end Carpet

section Peel

open Diagram.LocalCrossings Diagram.LocalCrossings.Truncate

variable {X Y : Manifold.Collars.OrientedManifold 3} {c : Chart Y.orientation}

lemma fetch_isolatedCircle {f : Manifold.Collars.OrientedEmbedding X Y} {c' : Chart X.orientation}
    (g : ∀ x ∈ barrel, f.f ∘ c'.f =ᶠ[𝓝 x] c.f)
    {a b : Ribbon X.toOpenManifold} (h : IsolatedCircle c (a.place f) (b.place f)) :
    IsolatedCircle c' a b := by
  have e x m := (g x m).eq_of_nhds
  have high x (m : x ∈ barrel) :
      c.f x ∈ (a.place f).s ↔ c'.f x ∈ a.s := by
    rw [← e x m]; exact Truncate.stage _
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert h.loop using 1
    ext x; exact and_congr_right (fun m => (high x m).symm)
  · intro x m k
    obtain ⟨l, z, r, t, b⟩ := h.high x m ((high x m).mpr k)
    refine ⟨l, z, r, t, (placeHere f (c'.f x)).bij.1 ?_⟩
    rw [map_smul, ← ContinuousLinearMap.comp_apply,
      ← (placeHere f _).smoothAt.d_comp (c'.regular m).smoothAt, d_congr (A := ambientSpace) (g x m),
      ← Truncate.copy, show f.f (c'.f x) = _ from e x m]
    exact b
  · ext x
    rw [← Truncate.stage (f := f), h.less, Set.mem_sdiff, Truncate.stage]
    have A : c.area = f.f '' c'.area := by
      rw [Chart.area, Chart.area, ← image_comp]
      exact EqOn.image_eq (fun x m => (e x m).symm)
    rw [A, f.inj.mem_set_image]
    rfl
  intro x m
  apply (placeHere f x).bij.1
  rw [← Truncate.copy, ← Truncate.copy]
  exact h.same ((Truncate.stage _).mpr m)

/-- `Diagram.LocalCrossings.Truncate` an open subset around the entire drawing and barrel, with
margin outside to realize all charges. -/
lemma harvest {a b : Ribbon Y.toOpenManifold} (h : IsolatedCircle c a b) :
    ∃ (X : Manifold.Collars.OrientedManifold 3) (f : Manifold.Collars.OrientedEmbedding X Y),
      AvoidsPrescribedSet f ∧
      ∃ (c' : Chart X.orientation), ∃ p q, IsolatedCircle c' p q ∧ a = p.place f ∧ b =
        q.place f := by
  obtain ⟨_, cp, l, v⟩ := representativesNear_chart c
  obtain ⟨K, k, u, w⟩ := representativesNear_thick v cp a c.compact_area l
  let U : TopologicalSpace.Opens Y.X := ⟨interior K, isOpen_interior⟩
  let f := openInclusion Y U
  have e : range f.f = interior K := Subtype.range_val
  rw [← e] at u
  have r := subset_union_left.trans u
  obtain ⟨x, _, m⟩ := h.loop.nonempty
  let : Nonempty (Y.part U).X :=
    let ⟨y, _⟩ := u (Or.inr m); ⟨y⟩
  obtain ⟨_, rfl⟩ := exists_preimage_diagram f a (subset_union_right.trans u)
  obtain ⟨_, rfl⟩ := exists_preimage_diagram f b (by
    rw [h.less]
    exact sdiff_subset.trans (subset_union_right.trans u))
  exact ⟨_, f, w.avoidsPrescribedSet k f (e.subset.trans interior_subset), _, _, _,
    fetch_isolatedCircle (fun _ => near_chart f c r) h, rfl, rfl⟩

attribute [local irreducible] DotEvaluation.coloredValues

namespace WritheNormalization

variable {F : Skein.TangleOperad} (T : WritheNormalization F)
variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M}
  {u : Charge M.inside}
variable {a b : Ribbon (Inner M)} {m n : ColoredLink (Inner M)}
variable {k l : ℤ} {x y : F.category i}

lemma removeCircle (p : Ribbon.LocalPrism M.inside.orientation a b) :
    (x ∈ T.normalizedValues i u a k ↔ ∃ y ∈ T.normalizedValues i u b k,
        CircleSplitting (F.category i) x y) := by
  obtain ⟨_, g⟩ := carpet exists_isolatingChart p
  obtain ⟨X, f, r, _, _, _, t, rfl, rfl⟩ := harvest g
  exact T.splitPlacedCircle (N := X.withoutBoundary) f r t

end WritheNormalization

end Peel

def WritheNormalization.mixedEvaluation {F : Skein.TangleOperad} (T : WritheNormalization F) :
    MixedEvaluation F where
  toFramedDiagrams := T.framedDiagrams
  coloredValues := T.coloredValues
  coloredValues_ne := T.coloredValues_ne _
  coloredValues_like := T.coloredValues_like _
  coloredValues_move i := T.coloredValues_move i
  coloredValues_cancel i := T.coloredValues_cancel i
  coloredValues_blueOnly := T.coloredValues_blueOnly _ _ _
  coloredValues_unique := T.coloredValues_unique _
  coloredValues_bare := T.coloredValues_bare _
  coloredValues_erase := T.coloredValues_erase _
  coloredValues_place := T.coloredValues_place
  coloredValues_build := T.coloredValues_build _
  normalizedValues := T.normalizedValues
  normalizedValues_spec := .rfl
  normalizedValues_get f s _ a e := (T.get f s a e).2
  move i u := T.move i u
  cross := T.cross
  removeCircle := T.removeCircle
  curl i u := T.curl i u
  reframe i u := T.reframe i u
  normalizedValues_place := T.place
  normalizedValues_unique := T.unique

end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local instance] Skein.SignedDisk.Writhe.framingLaws
  Skein.SignedDisk.TangleCategory.braidsAreBricks

namespace MixedDiagrams

abbrev diagramActions :
    Skein.TangleOperad.PerfectAction CategoryTheory.BigradedDG.perfectHulls
      Excision.phaseLift.phased :=
  Excision.Chamber.reflection.hullComparison CategoryTheory.BigradedDG.perfectHulls

abbrev diagramSystem : diagramActions.action.OperadLaws :=
  Excision.Chamber.reflection.hullData CategoryTheory.BigradedDG.perfectHulls

def fits : diagramActions.Comparison diagramSystem :=
  Excision.Chamber.reflection.hullCompatible CategoryTheory.BigradedDG.perfectHulls

lemma full : diagramSystem.Full :=
  Excision.Chamber.reflection.tangleOperadFull CategoryTheory.BigradedDG.perfectHulls
    Excision.Chamber.chamberExtension.covered

lemma faithfulOnVented : diagramActions.action.ForgetFullyFaithful := by
  apply Excision.Chamber.reflection.hullComparison_forgetFullyFaithful CategoryTheory.BigradedDG.perfectHulls
  intro M b h0 h1
  exact Excision.Phase.liftDecomposition.ff_lit
    (Skein.EnhancedSewing.noCompactInteriorComponent_iff.mpr h0) b

def diskResolutionRules :
    Skein.SignedDisk.TangleCategory.Braid.CrossingRealization diagramActions.action diagramSystem :=
  Skein.SignedDisk.TangleCategory.Braid.present DiskSubstitution.planarSubstitution
    Skein.SignedDisk.markedRealization.toFramingComparison
    Excision.Chamber.chamberExtension.diskModel Excision.Chamber.reflection
    CategoryTheory.BigradedDG.perfectHulls

def writheNormalization : LocalEvaluation.WritheNormalization diagramActions.action where
  diagramSystem := diagramSystem
  diskRules := diskResolutionRules.toCrossingLaws
  faithfulOnVented := faithfulOnVented
  redCorrection := Diagram.redCorrectionInvariant
  twistRules := PlanarTrace.planar_evaluation
  cancellingPair_inhabitedOfFits := Diagram.LocalCrossings.exchangeLaw_of_realizability
  crossingRule_inhabitedOfFits := Diagram.LocalCrossings.skein_reduction

def mixedEvaluation : MixedEvaluation diagramActions.action := writheNormalization.mixedEvaluation

theorem exchange_realizable : ExchangeRealizable := mixedEvaluation.toFramedDiagrams.shows

theorem tube_transfer : Skein.SolidTorus.TransportGeneration mixedEvaluation :=
  Skein.SolidTorus.transportGeneration diagramSystem (fun i =>
    faithfulOnVented i Skein.SolidTorus.annularDomain_degree_zero Skein.SolidTorus.annularDomain_degree_one) mixedEvaluation

end MixedDiagrams

open MixedDiagrams in
def mixedDiagrams :
    AnnularWords.WritheResolutions CategoryTheory.BigradedDG.perfectHulls
      Excision.phaseLift.phased :=
  bareTheory diagramActions mixedEvaluation exchange_realizable

end Annulus

end

end OAI.Geometry.ExoticSphere
