import OAI.Geometry.ExoticSphere.DiskSubstitution.LevelGerms
import OAI.Geometry.ExoticSphere.DiskSubstitution.RegularSlices
import OAI.Geometry.ExoticSphere.DiskSubstitution.ShrinkingSlots
import OAI.Geometry.Skein.FramedCurve.NormalFrames

/-!
Straightening a finite system of slots produces small rectangles separated by gaps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching

structure Straightening where
  w : CompactIsotopy ambientSpace
  within : w.Within bore
  preservesPlane : Equator.PreservesPlane (w.f 1)

namespace Straightening

variable (s : Straightening) (c : Inset)

lemma pos (t : ℝ) :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation (s.w.f t) :=
  Manifold.Orientation.PreservesOrientation.along (P := R) (fun r => ⇑(s.w.f r))
    (isPreconnected_univ (α := ℝ))
    (fun _ _ _ => s.w.smooth _) (fun _ _ _ => s.w.localDiffeoAt _ _)
    (mem_univ (0 : ℝ)) (mem_univ t)
    (by rw [s.w.start]; exact .identity _)

def slot (s : Straightening) (c : Inset) (t : ℝ) : Inset where
  f := c.f ∘ (s.w.f t)
  pos _ m := ((s.pos t).pointwise _).comp
    (c.pos _ ((s.within.mono bore_subset).maps _ m))
  inj _ m _ n e :=
    (s.w.f t).injective
      (c.inj ((s.within.mono bore_subset).maps _ m)
        ((s.within.mono bore_subset).maps _ n) e)

lemma start : s.slot c 0 = c := by
  have ext : ∀ a b : Inset, a.f = b.f → a = b := by
    intro a b e; cases a; cases b; cases e; rfl
  exact ext _ _ (congrArg (c.f ∘ ·) s.w.start)

lemma area (t) : (s.slot c t).area = c.area :=
  (image_comp c.f (s.w.f t) _).trans (congrArg (c.f '' ·) ((s.within.mono bore_subset).image t))

lemma inside (t) : (s.slot c t).slot = c.slot :=
  (image_comp c.f (s.w.f t) _).trans (congrArg (c.f '' ·) (s.within.image t))

lemma clear (p : c.Planar) : (s.slot c 1).Planar := by
  intro x b
  have i := (s.within.mono bore_subset).maps 1 b
  exact Equator.PreservesPlaneAt.comp (g := c.f) (f := (s.w.f 1)) (p _ i) (s.preservesPlane _)
    (c.regular i).smoothAt (s.w.localDiffeoAt ..).smoothAt

lemma boundary_eq (t) : EqOn (s.slot c t).f c.f rim :=
  fun _ m => congrArg _ (s.within.fixed t m.2)

lemma wide : EmbeddingFamily R univ (s.slot c) :=
  fun t _ x b =>
    let i := (s.within.mono bore_subset).maps t b
    ((c.regular i).smoothAt.comp (s.w.smoothAt (t, x))).smoothGermWithin

lemma hems {p : Ends} {v : BarrelFrame} (h : c.boundaryGerm p v) :
    BoundaryGermFamily univ p (fun t => (s.slot c t).read v) := by
  let : T2Space ambientSpace.X := inferInstanceAs (T2Space Solid)
  apply mem_nhdsSet_iff_forall.mpr
  intro x b
  filter_upwards [(s.within.near.filter_mono
    (nhds_le_nhdsSet b.2)).eventually_nhds,
    h.filter_mono (nhds_le_nhdsSet b)] with y e a t _
  exact (pullFrame_germ v (e.mono fun _ k => congrArg c.f (k t))).trans a

def plus (d x : Solid) := x + d

def gap (x y : Solid) := y - x

lemma pos_add (d : Solid) :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation (plus d) :=
  have t (a : ℝ) :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation (fun y : ℝ => y + a) :=
    Manifold.Orientation.positive_real (contDiff_id.add contDiff_const) (by simp)
  (((t d.1.1).prod (t d.1.2)).neg.prod (t d.2))

lemma preservesPlane_add {d : Solid} (l : d.2 = 0) :
    Equator.PreservesPlane (plus d) := by
  intro x a
  refine ⟨show x.2 + d.2 = 0 from by rw [a, l, add_zero], 1, zero_lt_one, ?_⟩
  have v := Equator.vector (smoothAt_id (A := ambientSpace) (x := x))
  erw [Equator.delta (LocalDiffeoAt.smoothAt ((pos_add d).regular x)),
    v.d_add (smoothAt_const (B := vec Solid) d),
    ← Equator.delta (smoothAt_id (A := ambientSpace) (x := x)),
    d_const, d_id, add_zero, one_smul]
  rfl

lemma straighten {x : Solid} (b : x ∈ bore) (l : x.2 = 0) (p : c.Planar) :
    ∃ s : Straightening, (s.slot c 1).f =ᶠ[𝓝 x] fun y => plus (c.f x) (gap x y) := by
  let d := gap (c.f x) x
  have a : d.2 = 0 := sub_eq_zero.mpr (l.trans (p _ (bore_subset b) l).level.symm)
  let f := (plus d) ∘ c.f
  have center (z : Solid) : plus (gap z x) z = x := by unfold plus gap; abel
  have e : f x = x := center _
  have q : ∀ᶠ y in 𝓝 x, Equator.PreservesPlaneAt f y := by
    filter_upwards [open_bore.mem_nhds b] with y n
    exact (preservesPlane_add a _).comp (p _ (bore_subset n)) (LocalDiffeoAt.smoothAt
        ((pos_add d).regular _))
      (c.regular (bore_subset n)).smoothAt
  obtain ⟨w, i, t, g⟩ := Equator.above l (open_bore.mem_nhds b)
    ((c.pos _ (bore_subset b)).comp ((pos_add d).pointwise _)) e q
  have a : (w.f 1).symm x = x :=
    (w.f 1).injective (((w.f 1).apply_symm_apply x).trans
      (g.eq_of_nhds.trans e).symm)
  have k : Tendsto (w.f 1).symm (𝓝 x) (𝓝 x) := by
    simpa only [a] using (w.f 1).symm.continuous.tendsto x
  refine ⟨⟨_, i.symm, Equator.preservesPlane_inverse _ t⟩, ?_⟩
  filter_upwards [k.eventually g] with y h
  have solve (r z a : Solid) (u : plus (gap z x) r = a) : r = plus z (gap x a) := by
    rw [← u]; unfold plus gap; abel
  exact solve _ _ _ (h.symm.trans ((w.f 1).apply_symm_apply y))

end Straightening

namespace SeparatedRectangles

variable {J : Type} {p : J → Ends} {q : Ends} {c : J → Inset} {w : BarrelFrame}
variable (h : SlotDiagram p q c w) (s : J → Straightening)

lemma slotMotion (h : SlotDiagram p q c w) (s : J → Straightening) :
    SlotMotion p q (fun t j => (s j).slot (c j) t) (fun _ => w) where
  boundaryGerm := h.boundaryGerm.mono fun _ e _ _ => e
  regular _ _ m := (h.regular _ m).family
  charts j := (s j).wide _
  hems j := (s j).hems _ (h.hems j)
  maps _ j := (h.maps j).comp ((s j).within.mono bore_subset |>.maps _)
  inside _ j := (h.inside j).comp ((s j).within.maps _)
  disjoint _ := fun {i j} e => by dsimp only; rw [Straightening.area, Straightening.inside]; exact h.disjoint e

lemma exteriorSupport : ((slotMotion h s).slotDiagram 1).exteriorSupport = h.exteriorSupport := by
  simp only [SlotDiagram.exteriorSupport, exterior, Straightening.inside]

lemma planar {a} (i : h.Planar a) : ((slotMotion h s).slotDiagram 1).Planar a where
  clear j := (s j).clear _ (i.clear j)
  planarAt _ m := i.planarAt _ ((exteriorSupport h s).subset m)

lemma quote [Finite J] {a} {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F} :
    ((slotMotion h s).slotDiagram 1).HasEvaluation Q P a → h.HasEvaluation Q P a :=
  (slotMotion h s).quote h (funext fun _ => Straightening.start ..) rfl
    (SlotDiagram.reduce_id _ _ (exteriorSupport h s) (fun _ _ _ =>
      Straightening.boundary_eq _ _ _ (Ends.endpoint_rim _ _ _)))

end SeparatedRectangles
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

/-! ## Small separated rectangles -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
open LittleDisks Skein.CylinderReparam

namespace SeparatedRectangles

variable {J : Type} [Finite J] {c : J → Inset}

lemma infinite_axle {c : Inset} (p : c.Planar) :
    {t : ℝ | ∃ x ∈ bore, x.2 = 0 ∧ axisCoord (c.f x) = t}.Infinite := by
  have i : Equator.equator 0 ∈ bore := by
    constructor
    · change |(0 : ℝ)| < 1; norm_num
    · change ‖zip2 0‖ < 1
      rw [map_zero]; norm_num
  have r := Equator.proj_here (c.regular (bore_subset i))
    (by filter_upwards [open_bore.mem_nhds i] with _ n; exact p _ (bore_subset n))
  refine infinite_of_mem_nhds (Equator.proj c.f 0).1 ?_
  erw [← isOpenMap_fst.map_nhds_eq continuous_fst.continuousAt,
    ← r.map]
  change ∀ᶠ b in 𝓝 0, ∃ x ∈ bore, x.2 = 0 ∧ axisCoord (c.f x) = (Equator.proj c.f b).1
  filter_upwards [Equator.ct_equator.continuousAt (open_bore.mem_nhds i)] with b a
  exact ⟨_, a, rfl, rfl⟩

lemma distinct {P : J → Set ℝ} (h : ∀ j, (P j).Infinite) :
    ∃ f, Injective f ∧ ∀ j, f j ∈ P j := by
  classical
  have w : ∀ S : Set J, S.Finite → ∃ f, InjOn f S ∧ ∀ j ∈ S, f j ∈ P j := by
    intro S k
    induction S, k using Set.Finite.induction_on with
    | empty => exact ⟨0,injOn_empty _,by simp⟩
    | @insert j S n k t =>
      obtain ⟨f, i, r⟩ := t
      obtain ⟨v, vp, m⟩ := (h j).exists_notMem_finite (k.image f)
      let g := update f j v
      have e : EqOn f g S :=
        fun l b => (update_of_ne (fun q : l = j => n (q ▸ b)) _ _).symm
      have a : g j = v := update_self ..
      refine ⟨g, (injOn_insert n).mpr ⟨i.congr e, ?_⟩, ?_⟩
      · rwa [a, ← image_congr e]
      · rintro l (rfl|b)
        · rwa [a]
        · rw [← e b]
          exact r l b
  simpa using w univ (toFinite _)

lemma crop {x : Solid} (b : x ∈ bore) (l : x.2 = 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ u v : CylinderReparam.Interval, Small u ∧ Small v ∧
      u.c = axisCoord x ∧ u.r = r ∧
      (rect u v).f = fun y => Straightening.plus x (r • y) := by
  have w : ‖x.1.2‖ < 1 :=
    (PiLp.norm_apply_le (normalCoords x) 0).trans_lt b.2
  have i : ‖axisCoord x‖ < 1 := b.1
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr i)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr w))]
    with r (p : 0 < r) (h : r < _) (k : r < _)
  have a := (lt_sub_iff_add_lt'.mp h)
  have d := (lt_sub_iff_add_lt'.mp k)
  refine ⟨⟨⟨_, r, p⟩, a.le⟩, ⟨⟨_, r, p⟩, d.le⟩, small_iff.mpr a, small_iff.mpr d, rfl, rfl, ?_⟩
  funext y
  change ((axisCoord x + r * axisCoord y, x.1.2 + r * y.1.2), r*y.2) =
    ((r * axisCoord y + axisCoord x, r*y.1.2 + x.1.2), r*y.2+x.2)
  rw [l, add_zero]
  exact Prod.ext (Prod.ext (add_comm ..) (add_comm ..)) rfl

lemma reach {U : Set Solid} {x : Solid} (h : U ∈ 𝓝 x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ y in 𝓝ˢ barrel, Straightening.plus x (r • y) ∈ U := by
  have c : Continuous (fun z : ℝ × Solid => Straightening.plus x (z.1 • z.2)) :=
    (continuous_fst.smul continuous_snd).add continuous_const
  obtain ⟨V, s, o, v⟩ := mem_nhds_iff.mp h
  have m : ∀ᶠ r : ℝ in 𝓝 0, ∀ y ∈ barrel, Straightening.plus x (r • y) ∈ V :=
    compact_barrel.eventually_forall_of_forall_eventually fun y _ =>
      c.continuousAt (o.mem_nhds (by simpa [Straightening.plus] using v))
  filter_upwards [m.filter_mono nhdsWithin_le_nhds] with r p
  apply mem_nhdsSet_iff_forall.mpr
  intro y b
  exact (c.comp (continuous_const.prodMk continuous_id)).continuousAt
    (mem_of_superset (o.mem_nhds (p y b)) s)

lemma eventually_separated (a : J → ℝ) (i : Injective a) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Pairwise fun j k =>
      a j + r < a k - r ∨ a k + r < a j - r := by
  apply Eventually.filter_mono nhdsWithin_le_nhds
  unfold Pairwise
  simp only [eventually_all]
  intro j k n
  rcases (i.ne n).lt_or_gt with h|h
  · filter_upwards [gt_mem_nhds (half_pos (sub_pos.mpr h))] with r (u : r < _)
    left; linarith
  · filter_upwards [gt_mem_nhds (half_pos (sub_pos.mpr h))] with r (u : r < _)
    right; linarith

lemma rectangularSlots {x y : J → Solid}
    (b : ∀ j, x j ∈ bore) (l : ∀ j, (x j).2 = 0)
    (b' : ∀ j, y j ∈ bore) (l' : ∀ j, (y j).2 = 0)
    (i : Injective (fun j => axisCoord (y j)))
    (e : ∀ j, (c j).f =ᶠ[𝓝 (x j)] fun z => Straightening.plus (y j) (Straightening.gap (x j) z)) :
    RectangularSlots c := by
  obtain ⟨r, a, g, g', h⟩ := ((eventually_separated _ i).and
    ((eventually_all.mpr (fun j => crop (b j) (l j))).and
     ((eventually_all.mpr (fun j => crop (b' j) (l' j))).and
      (eventually_all.mpr (fun j => reach (e j)))))).exists
  choose u v pu pv ux ur f using g
  choose u' v' pu' pv' uy ur' f' using g'
  refine ⟨u, v, u', v', pu, pv, ⟨pu', ?_⟩, ?_⟩
  · simpa only [Homothety.lo_eq, Homothety.hi_eq, uy, ur']
  · intro j
    rw [f, f']
    filter_upwards [h j] with z (hz :
      (c j).f (Straightening.plus _ _) = Straightening.plus _ _)
    exact hz.trans (congrArg (Straightening.plus _) (add_sub_cancel_right ..))

end SeparatedRectangles

theorem squared : ReducesToRectangles := by
  intro J _ p q c w h t
  obtain ⟨a, i, g⟩ :=
    SeparatedRectangles.distinct (fun j => SeparatedRectangles.infinite_axle (t.slots j))
  choose x b l e using g
  choose s m using fun j => Straightening.straighten _ (b j) (l j) (t.slots j)
  refine ⟨_, _, _, SeparatedRectangles.planar _ s (SlotDiagram.planar_case h t), ?_,
    fun z => SeparatedRectangles.quote _ s z⟩
  exact SeparatedRectangles.rectangularSlots b l (fun j => h.planar j ⟨_, bore_subset (b j), rfl⟩)
    (fun j => (t.slots j _ (bore_subset (b j)) (l j)).level)
    ((funext e).symm ▸ i) m

end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
open Skein.FramedCurve hiding RibbonFamily

structure FrameMotion (a : Prop) where
  map : ℝ → PlaneEnd
  smooth (t) : SmoothAt R Skein.FramedCurve.planeEndSpace map t
  start : map 0 = 1
  bijective (t) : Bijective (map t)
  first_coord_fixed (t v) : a → map t v 0 = v 0
  normalizes_direction : ∀ v : Skein.Euclidean 2, v ≠ 0 → (a → 0 < v 0) →
    ∃ t, 0 < map t v 0 ∧ map t v 1 = 0

private def shearDown (t : ℝ) := Skein.FramedCurve.planeEnd (firstUnit + t • Skein.FramedCurve.secondAxis) Skein.FramedCurve.secondAxis

private lemma shear_first (t v) : shearDown t v 0 = v 0 := by
  simp [shearDown, Skein.FramedCurve.planeEnd_apply, firstUnit, Skein.FramedCurve.secondAxis, zip2_fst]

private lemma shear_second (t v) : shearDown t v 1 = v 0 * t + v 1 := by
  simp [shearDown, Skein.FramedCurve.planeEnd_apply, firstUnit, Skein.FramedCurve.secondAxis, zip2_snd]

private lemma shear_bij (t) : Bijective (shearDown t) := by
  have i : Injective (shearDown t) := by
    intro x y e
    have a := congrArg (fun v : Skein.Euclidean 2 => v 0) e
    have b := congrArg (fun v : Skein.Euclidean 2 => v 1) e
    dsimp only at a b
    rw [shear_first, shear_first] at a
    rw [shear_second, shear_second, a] at b
    ext j; fin_cases j
    · exact a
    · exact add_left_cancel b
  exact ⟨i, (LinearMap.injective_iff_surjective (f := (shearDown t).toLinearMap)).mp i⟩

open Skein.SeparatingCut.Phases (unitDirection)

lemma frameMotion (a : Prop) : Nonempty (FrameMotion a) := by
  by_cases h : a
  · refine ⟨⟨shearDown, fun t => ?_, ?_, shear_bij, fun _ _ _ => shear_first .., ?_⟩⟩
    · have k (v : Skein.Euclidean 2) : SmoothAt R (TangleCategory.Euclidean 2) (fun _ => v) t :=
        smoothAt_const _
      exact smoothAt_planeEnd ((k firstUnit).add (smoothAt_id.smul (k secondAxis))) (k secondAxis)
    · unfold shearDown
      rw [zero_smul, add_zero]
      exact planeEnd_eq 1
    · intro v _ f
      refine ⟨-(v 1) / v 0, ?_⟩
      rw [shear_first, shear_second, mul_div_cancel₀ _ (f h).ne', neg_add_cancel]
      exact ⟨f h, rfl⟩
  · refine ⟨⟨rotationMatrix ∘ spin, fun t =>
      (spin_here t).smoothAt.comp_smoothMap (smoothAt_rotationMatrix _), ?_,
      fun _ => (PositiveDet.spinny _).bij,
      fun _ _ d => (h d).elim, ?_⟩⟩
    · simp [spin, rotationMatrix_one]
    · intro v n _
      obtain ⟨t, _, e⟩ := spin_bij.surjOn (mem_univ ((unitDirection v)⁻¹))
      have m : (rotationMatrix ∘ spin) t v = ‖v‖ • firstUnit := by
        have g := congrArg (rotationMatrix (spin t)) (rotationMatrix_pull v)
        erw [map_smul, ← ContinuousLinearMap.comp_apply, ← rotationMatrix_mul, e,
          inv_mul_cancel, rotationMatrix_one] at g
        rw [comp_apply, e]
        exact g.symm
      exact ⟨t, by rw [m]; simp [firstUnit, zip2_fst, zip2_snd, n]⟩

private lemma finite_extend {s k : Set Solid} (fs : s.Finite) (ck : IsClosed k)
    (d : Disjoint k s) (f : Solid → ℝ) :
    ∃ g : Solid → ℝ, (∀ x, SmoothAt ambientSpace R g x) ∧ EqOn g f s ∧
      ∀ x ∈ k, g =ᶠ[𝓝 x] 0 := by
  have : T2Space ambientSpace.X := inferInstanceAs (T2Space Solid)
  have : SecondCountableTopology ambientSpace.X := inferInstanceAs (SecondCountableTopology Solid)
  obtain ⟨b, sb, _, z, o⟩ := bump ambientSpace ck fs.isClosed d
  have n : ∀ x ∈ s, SmoothGermWithin ambientSpace R f s x := by
    intro x m
    refine ⟨fun _ => f x, smoothAt_const _, ?_⟩
    erw [isDiscrete_iff_nhdsWithin.mp fs.isDiscrete x m]
    exact (show f x = f x from rfl)
  obtain ⟨v, w, e⟩ := extend_vec ambientSpace (E := ℝ) R.atlas.dim fs.isClosed n
  change Solid → ℝ at v
  refine ⟨fun x => b x * v x, fun x => (sb x).mul (w x), ?_, ?_⟩
  · intro x m
    have i : b x = 1 := (o.filter_mono (nhds_le_nhdsSet m)).self_of_nhds
    change b x * v x = _
    rw [i, one_mul]
    exact e m
  · intro x m
    filter_upwards [z.filter_mono (nhds_le_nhdsSet m)] with y (hy : b y = 0)
    exact (congrArg (· * (v y : ℝ)) hy).trans (zero_mul _)

variable {J : Type} {p : J → Ends} {q : Ends} {c : J → Inset} {w : BarrelFrame}
variable {U : Set ℝ} {t : Band} {a : Prop}

private lemma exists_smooth_rotation (r : FreeSlice c U t) (h : SlotDiagram p q c w)
    (ph : h.Planar a)
    (u : TransverseSlice w t.val) (P : FrameMotion a) :
    ∃ f : Solid → ℝ, (∀ x, SmoothAt ambientSpace R f x) ∧
      (∀ x, axisCoord x ∉ U ∨ x ∈ rim → f =ᶠ[𝓝 x] 0) ∧
      ∀ x ∈ supportSlice w t.val,
        0 < P.map (f x) (w x Diagram.vertical) 0 ∧ P.map (f x) (w x Diagram.vertical) 1 = 0 := by
  choose! v hv using fun x (m : x ∈ supportSlice w t.val) =>
    P.normalizes_direction _ (u.vertical m) (ph.planarAt x (r.pearl_exteriorSupport h m)).upward
  have o := open_bore.inter (r.op.preimage continuous_axisCoord)
  obtain ⟨f, d, e, n⟩ := finite_extend (u.finite h.toTangle)
    o.isClosed_compl (disjoint_left.mpr (fun x b m => b (by
      have i : axisCoord x ∈ U := (show axisCoord x = t.val from m.2).symm ▸ r.mem
      exact ⟨⟨abs_lt.mpr (r.band i), inside_pearl h.toTangle m⟩, i⟩))) v
  refine ⟨f, d, fun x z => n x (fun k =>
    z.elim (fun a => a k.2) (fun a => a.2 k.1)), ?_⟩
  intro x m
  rw [e m]
  exact hv x m

lemma FreeSlice.exists_pause [Finite J] (r : FreeSlice c U t) (h : SlotDiagram p q c w)
    (ph : h.Planar a)
    (u : TransverseSlice w t.val) :
    ∃ v, ∃ k : SlotDiagram p q c v, k.Planar a ∧ TransfersEvaluation a h k ∧
      TangleCategory.support v = TangleCategory.support w ∧ TransverseSlice v t.val ∧ PlanarOnSlice v t.val := by
  obtain ⟨P⟩ := frameMotion a
  obtain ⟨f, d, n, e⟩ := exists_smooth_rotation r h ph u P
  let L (z : ℝ × Solid) := P.map (z.1 * f z.2)
  let v (s : ℝ) := adjust w (fun x => L (s, x))
  have g : SlotMotion p q (fun _ => c) v := by
    apply r.slotMotion h
    · intro x k
      filter_upwards [n x k] with y (hy : f y = 0) s
      change (P.map (s * f y)).comp (w y) = w y
      rw [hy, mul_zero, P.start]
      rfl
    · intro z b
      have m : SmoothAt (R.prod ambientSpace) planeEndSpace L z :=
        (smoothAt_fst.mul (smoothAt_snd.comp_smoothMap (d z.2))).comp_smoothMap (P.smooth _)
      exact adjust_frameRegularityAt (P := R) (M := ambientSpace) (s := univ) (z := z)
        (w := fun _ => w) (L := L) (fun _ _ => P.bijective _)
        trivial (h.regular _ b).family (fun _ => m.smoothGermWithin)
  have z : v 0 = w := by
    funext x
    change (P.map (0 * f x)).comp (w x) = w x
    rw [zero_mul, P.start]; rfl
  have m : TangleCategory.support (v 1) = TangleCategory.support w :=
    supp_adjust (M := ambientSpace) (w := w) (L := fun x => L (1, x)) (fun _ _ => P.bijective _)
  have b : (g.slotDiagram 1).exteriorSupport = h.exteriorSupport := by
    unfold SlotDiagram.exteriorSupport Tangle.support
    rw [m]
  have E x : v 1 x Diagram.vertical = P.map (f x) (w x Diagram.vertical) := by
    change P.map (1 * f x) (w x Diagram.vertical) = _
    rw [one_mul]
  refine ⟨_, g.slotDiagram 1, ⟨ph.clear, ?_⟩,
    fun k => g.quote h rfl z ((g.slotDiagram 1).reduce_id h b (fun _ _ _ => rfl)) k,
    m, ?_, ?_⟩
  · intro x i
    have j := ph.planarAt x (b.subset i)
    exact ⟨j.level, fun ha => by rw [E, P.first_coord_fixed _ _ ha]; exact j.upward ha⟩
  · intro y i k
    exact (P.bijective _).surjective.comp (u y i (m.subset k))
  · have a : supportSlice (v 1) t.val = supportSlice w t.val := by
      unfold supportSlice
      rw [m]
    intro x i
    rw [a] at i
    rw [E]
    exact ⟨(ph.planarAt x (r.pearl_exteriorSupport h i)).level, e x i⟩

lemma separating : AdmitsFreeSlice := by
  intro J _ p q c w a h ph U o n b f
  obtain ⟨x, k⟩ := n
  obtain ⟨y, u, v⟩ := ((haarAE_frequently (usual_transverseSlice h.toTangle) x).and_eventually
    (o.mem_nhds k)).exists
  let t : Band := ⟨y, b v⟩
  have r : FreeSlice c U t := ⟨o, v, b, f⟩
  obtain ⟨_, g, i, j, e, s, l⟩ := r.exists_pause h ph u
  obtain ⟨_, g', i', j', m, z⟩ := r.wait g i s l
  unfold Shoulder at m
  rw [e] at m
  exact ⟨t, v, _, g', i', fun K => j (j' K), m, z⟩

end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere.DiskSubstitution

theorem planarSubstitution : PlanarSubstitution :=
  planarSubstitution_of_rectangles separating narrow squared

end OAI.Geometry.ExoticSphere.DiskSubstitution
