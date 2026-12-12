import OAI.Geometry.ExoticSphere.DiskSubstitution.LayoutIsotopy
import OAI.Geometry.ExoticSphere.DiskSubstitution.SubstitutionCriterion

/-!
A transverse slice admits a collapse of the axial coordinate that makes the framing constant near
the cut.
-/

/-! ## Regular slices -/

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

/-- Include a y-z slice into space. -/
def slicePoint (t : ℝ) (y : Skein.Euclidean 2) : Solid :=
  ((t, y 0), y 1)

lemma slicePoint_yz (t y) : normalCoords (slicePoint t y) = y := zip2_eta _

lemma slicePoint_back {t} {x : Solid} (e : axisCoord x = t) :
    slicePoint t (normalCoords x) = x :=
  Prod.ext (Prod.ext e.symm rfl) rfl

lemma barrel_slicePoint (t : Band) {y : Skein.Euclidean 2} (m : ‖y‖ ≤ 1) :
    slicePoint t.val y ∈ barrel :=
  ⟨(abs_lt.mpr t.property).le, by rw [slicePoint_yz]; exact m⟩

lemma slicePoint_vertical : slicePoint 0 SignedDisk.vertical = vertical := by
  simp [slicePoint, SignedDisk.vertical, vertical]

lemma smooth_space (x) :
    SmoothAt (R.prod (TangleCategory.Euclidean 2)) ambientSpace (uncurry slicePoint) x := by
  have c y :
      LocalDiffeoAt ((TangleCategory.Euclidean 2).prod R) ambientSpace splitCoords.symm y := by
    obtain ⟨z, rfl⟩ := splitCoords.surjective y
    exact LocalDiffeoAt.of_left (positive_axisCoord.regular z)
      (Eventually.of_forall splitCoords.left_inv)
  exact (c _).smoothAt.comp (smoothAt_snd.pair smoothAt_fst)

lemma smooth_slicePoint (t y) :
    SmoothAt (TangleCategory.Euclidean 2) ambientSpace (slicePoint t) y :=
  (smooth_space (t, y)).slice

lemma d_space (x v) :
    derivAt (R.prod (TangleCategory.Euclidean 2)) ambientSpace (uncurry slicePoint) x v =
      slicePoint v.1 v.2 := by
  apply splitCoords.injective
  apply Prod.ext
  · change normalCoords _ = normalCoords _
    have h := (smoothAt_normalCoords _).d_comp (smooth_space x)
    erw [show normalCoords ∘ uncurry slicePoint = Prod.snd from funext fun _ => slicePoint_yz ..,
      d_snd] at h
    rw [slicePoint_yz, ← d_normalCoords (uncurry slicePoint x)]
    exact DFunLike.congr_fun h.symm v
  · change axisCoord _ = v.1
    have h := (smoothAt_axisCoord _).d_comp (smooth_space x)
    erw [show axisCoord ∘ uncurry slicePoint = Prod.fst from rfl, d_fst] at h
    rw [← d_axisCoord (uncurry slicePoint x)]
    exact DFunLike.congr_fun h.symm v

lemma d_slicePoint (t y v) :
    derivAt (TangleCategory.Euclidean 2) ambientSpace (slicePoint t) y v = slicePoint 0 v :=
  ((smooth_space (t, y)).d_slice v).trans (d_space ..)

def sliceFrame (w : BarrelFrame) (t : ℝ) : Frame (TangleCategory.Euclidean 2) :=
  pullFrame (TangleCategory.Euclidean 2) (slicePoint t) w

lemma sliceFrame_apply (w : BarrelFrame) (t y v) :
    sliceFrame w t y v = w (slicePoint t y) (slicePoint 0 v) :=
  congrArg _ (d_slicePoint ..)

def supportSlice (w : BarrelFrame) (t : ℝ) : Set Solid :=
  barrel ∩ TangleCategory.support w ∩ axisCoord ⁻¹' {t}

/-- Regular y-z slice throughout barrel. -/
def TransverseSlice (w : BarrelFrame) (t : ℝ) : Prop :=
  ∀ y, slicePoint t y ∈ barrel → slicePoint t y ∈ TangleCategory.support w → Surjective (sliceFrame w t y)

variable {q : Ends} {w : BarrelFrame}

lemma compact_supportSlice (h : Disk.Barrel.Tangle q w) (t) : IsCompact (supportSlice w t) :=
  h.compact_support.inter_right (isClosed_singleton.preimage continuous_axisCoord)

lemma inside_pearl {t x} (h : Disk.Barrel.Tangle q w) (m : x ∈ supportSlice w t) :
    ‖normalCoords x‖ < 1 :=
  m.1.1.2.lt_of_ne (fun e => m.1.2
    (((faces_iff.mpr h.boundaryGerm).side _ m.1.1 e).eq_of_nhds))

lemma usual_transverseSlice (h : Disk.Barrel.Tangle q w) :
    ∀ᶠ t in haarAE ℝ, TransverseSlice w t := by
  apply haarAE_patch (X := Skein.Euclidean 2)
  intro t y u
  push Not at u
  obtain ⟨f, s, m⟩ := h.regular _ u.1
  have : SecondCountableTopology (TangleCategory.Euclidean 2).X :=
    inferInstanceAs (SecondCountableTopology (Skein.Euclidean 2))
  refine ⟨_, (smooth_space (t, y)).continuous.eventually (s.near.and m),
    (haarAE_slice R.atlas.dim (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) (f ∘ uncurry slicePoint) 0).mono ?_⟩
  rintro t H y ⟨k, a, b⟩ _ n
  obtain ⟨sur, e⟩ := b n
  have E := k.d_comp (smooth_slicePoint t y)
  rw [sliceFrame, pullFrame_eq]
  erw [← e, ← E]
  apply H y (a.mpr n) (k.comp (B := ambientSpace) (f := uncurry slicePoint) (x := (t, y))
      (A := R.prod (TangleCategory.Euclidean 2)) (smooth_space _))
  erw [k.d_comp (B := ambientSpace) (f := uncurry slicePoint) (x := (t, y))
      (A := R.prod (TangleCategory.Euclidean 2)) (smooth_space _), e]
  refine sur.comp ?_
  exact fun v => ⟨(axisCoord v, normalCoords v), (d_space ..).trans (slicePoint_back rfl)⟩

namespace TransverseSlice

variable {t : ℝ} (g : TransverseSlice w t) {x : Solid} {y : Skein.Euclidean 2}
include g

lemma regularFrame (h : Disk.Barrel.Tangle q w) (m : slicePoint t y ∈ barrel) :
    RegularFrameAt (TangleCategory.Euclidean 2) (sliceFrame w t) y :=
  (h.regular _ m).pull (smooth_slicePoint ..) (g _ m)

lemma spot (m : slicePoint t y ∈ barrel) :
    y ∈ TangleCategory.support (sliceFrame w t) ↔ slicePoint t y ∈ TangleCategory.support w :=
  ⟨fun k n => k (by rw [sliceFrame, pullFrame_eq, n]; rfl), fun n => surjective_nonzero (g _ m n)⟩

lemma pearl (m : x ∈ supportSlice w t) : normalCoords x ∈ TangleCategory.support (sliceFrame w t) := by
  have e := slicePoint_back (show axisCoord x = t from m.2)
  exact (g.spot (e.symm ▸ m.1.1)).mpr (e.symm ▸ m.1.2)

lemma finite (h : Disk.Barrel.Tangle q w) : (supportSlice w t).Finite := by
  refine (compact_supportSlice h t).finite (isDiscrete_iff_nhdsWithin.mpr ?_)
  intro x m
  refine le_antisymm ?_ (fun _ u => mem_of_mem_nhdsWithin m u)
  have n := (g.regularFrame h ((slicePoint_back (x := x) m.2).symm ▸ m.1.1)).isolated (g.pearl m)
  intro u b
  apply mem_nhdsWithin_iff_eventually.mpr
  filter_upwards [continuous_normalCoords.continuousAt.eventually n] with y e k
  have d : y = x := (slicePoint_back (x := y) k.2).symm.trans
    ((congrArg (slicePoint t) (e (g.pearl k))).trans (slicePoint_back m.2))
  exact d.symm ▸ (show x ∈ u from b)

lemma vertical (m : x ∈ supportSlice w t) : w x Diagram.vertical ≠ 0 := by
  have e := slicePoint_back (show axisCoord x = t from m.2)
  have a := g _ (e.symm ▸ m.1.1) (e.symm ▸ m.1.2)
  have i : Injective (sliceFrame w t (normalCoords x)) :=
    LinearMap.injective_iff_surjective (f := (sliceFrame w t (normalCoords x)).toLinearMap)
      |>.mpr a
  intro n
  have u : SignedDisk.vertical = 0 := i (by
    rw [map_zero, sliceFrame_apply, e, slicePoint_vertical, n])
  exact absurd (congrArg (fun v : Skein.Euclidean 2 => v 1) u) (by simp [SignedDisk.vertical])

end TransverseSlice

def PlanarOnSlice (w : BarrelFrame) (t : ℝ) : Prop :=
  ∀ x ∈ supportSlice w t, x.2 = 0 ∧ 0 < w x vertical 0 ∧ w x vertical 1 = 0

lemma TransverseSlice.foot (t : Band) (g : TransverseSlice w t.val) (h : Disk.Barrel.Tangle q w)
    (r : PlanarOnSlice w t.val) :
    ∃ m : Disk.Barrel.Boundary, ∀ y : Skein.Euclidean 2, ‖y‖ < 1 → sliceFrame w t.val y =
      m.pointFrame y := by
  let v :=
    pullFrame Manifold.Collars.planeDisk.toOpenManifold Subtype.val (sliceFrame w t.val)
      (B := TangleCategory.Euclidean 2)
  have e (y : Manifold.Collars.DiskPoint) : v y = sliceFrame w t.val y.val := by
    rw [show v = pullFrame _ _ _ from rfl, pullFrame_eq, d_plate]; rfl
  have b (y : Manifold.Collars.DiskPoint) : slicePoint t.val y.val ∈ barrel :=
    barrel_slicePoint t (plate_iff.mp y.property).le
  have a y (n : y ∈ TangleCategory.support v) : slicePoint t.val y.val ∈ supportSlice w t.val :=
    ⟨⟨b y, (g.spot (b y)).mp (fun z => n ((e y).trans z))⟩, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Disk.Barrel.Boundary, m.config.w = v := by
    apply mouth_of
    · intro y
      have k :
          LocalDiffeoAt Manifold.Collars.planeDisk.toOpenManifold (TangleCategory.Euclidean 2)
            Subtype.val y :=
        positive_plate.regular y
      exact (g.regularFrame h (b y)).pull_submersion k.smoothAt k.bij.surjective
    · refine Set.Finite.isCompact ?_
      have i : Injective (fun y : Manifold.Collars.DiskPoint => slicePoint t.val y.val) :=
        fun _ _ u => Subtype.ext (by simpa only [slicePoint_yz] using congrArg normalCoords u)
      exact ((g.finite h).preimage i.injOn).subset (fun _ k => a _ k)
    · intro y n
      erw [e, sliceFrame_apply, slicePoint_vertical]
      exact r _ (a y n)
  refine ⟨m, fun y n => ?_⟩
  let x : Manifold.Collars.DiskPoint := ⟨y, plate_iff.mpr n⟩
  exact (e x).symm.trans ((congrFun hm x).symm.trans (m.pointFrame_val x).symm)

end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

/-! ## Gap-local changes of banding -/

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

variable {J : Type}

/-- Slot-free gap around an interior slice. -/
structure FreeSlice (c : J → Inset) (U : Set ℝ) (t : Band) : Prop where
  op : IsOpen U
  mem : t.val ∈ U
  band : U ⊆ Band
  free : ∀ j, ∀ x ∈ (c j).area, axisCoord x ∉ U

namespace FreeSlice

variable {c : J → Inset} {U : Set ℝ} {t : Band}
variable {p : J → Ends} {q : Ends} {w : BarrelFrame}
variable (r : FreeSlice c U t)
include r

lemma exterior_of {x} (h : axisCoord x ∈ U) : x ∈ exterior c :=
  exterior_iff.mpr fun j k => r.free j _ ((c j).subset_area k) h

lemma pearl_exteriorSupport (h : SlotDiagram p q c w) :
    supportSlice w t.val ⊆ h.exteriorSupport :=
  fun _ m => ⟨m.1, r.exterior_of ((show _ = t.val from m.2).symm ▸ r.mem)⟩

lemma slotMotion (h : SlotDiagram p q c w) {v : ℝ → BarrelFrame}
    (fix : ∀ x, axisCoord x ∉ U ∨ x ∈ rim →
      ∀ᶠ y in 𝓝 x, ∀ s, v s y = w y)
    (nice : ∀ z, z.2 ∈ barrel → RegularFamilyAt R ambientSpace univ v z) :
    SlotMotion p q (fun _ => c) v where
  maps _ := h.maps
  inside _ := h.inside
  disjoint _ := h.disjoint
  charts j s _ x b :=
    (((c j).regular b).smoothAt.comp (A := R.prod ambientSpace) (B := ambientSpace) (f := Prod.snd) (x := (s, x)) smoothAt_snd).smoothGermWithin
  regular z _ := nice z
  boundaryGerm := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x m
    exact ((fix x (.inr m)).and (h.boundaryGerm.eventuallyEq_on_rim m)).mono
      fun _ e s _ => (e.1 s).trans e.2
  hems j := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x m
    have e := fix ((c j).f x) (.inl (r.free j _ ⟨x, m.1, rfl⟩))
    exact ((((c j).regular m.1).continuous.eventually e).and
        ((h.hems j).eventuallyEq_on_rim m)).mono
      fun _ d s _ => (pullFrame_mono (d.1 s)).trans d.2

end FreeSlice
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
open scoped ContDiff

structure SliceCollapse (U : Set ℝ) (t : ℝ) where
  f : ℝ → ℝ → ℝ
  smooth (x) : SmoothAt (R.prod R) R (uncurry f) x
  start : f 0 = id
  final : ∀ᶠ x in 𝓝 t, f 1 x = t
  still : ∀ x, x ∉ U → ∀ᶠ y in 𝓝 x, ∀ s, f s y = y
  monotone (s) : Monotone (f s)
  deriv_pos_or_eq_target (s x) : 0 < deriv (f s) x ∨ f s x = t

namespace SliceCollapse

lemma make {U : Set ℝ} {t : ℝ} (u : U ∈ 𝓝 t) : Nonempty (SliceCollapse U t) := by
  obtain ⟨r, h, k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp u
  let p := Real.smoothTransition
  let c := 2 / r^2
  let g (x : ℝ) := c * ((x-t)*(x-t)) - 1
  let b (s x) := (1 - p s) + p s * p (g x)
  let f (s x) := t + (x-t) * b s x
  have z : p 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have o : p 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have d : 0 ≤ c := by dsimp [c]; positivity
  have cp : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff
  have n s : 0 ≤ p s := Real.smoothTransition.nonneg _
  have B s x : 0 ≤ b s x := add_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one s))
    (mul_nonneg (n s) (n _))
  have D s x : HasDerivAt (f s)
      (b s x + 2 * c * (x-t)^2 * p s * deriv p (g x)) x := by
    have r' := (hasDerivAt_id' x).sub_const t
    have g' := ((r'.mul r').const_mul c).sub_const 1
    have p' := ((cp.differentiable (by simp)) (g x)).hasDerivAt
    have b' := ((p'.comp x g').const_mul (p s)).const_add (1-p s)
    convert (r'.mul b').const_add t using 1 <;> try rfl
    change _ = 1 * b s x + _
    ring
  have le s x : b s x ≤ deriv (f s) x := by
    rw [(D s x).deriv]
    have n' := n s
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      Real.smoothTransition.monotone.deriv_nonneg)
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    have C (a : ℝ) : SmoothAt (R.prod R) R (fun _ => a) x := smoothAt_const _
    have st : SmoothAt (R.prod R) R (fun y : ℝ × ℝ => y.2 - t) x :=
      smoothAt_snd.sub (C t)
    have k' : SmoothAt (R.prod R) R (fun y => g y.2) x :=
      ((C c).mul (st.mul st)).sub (C 1)
    have a : ∀ y, SmoothAt R R p y := smoothAt_of_global cp.contMDiff
    have m : SmoothAt (R.prod R) R (fun y => p y.1) x :=
      (a x.1).comp smoothAt_fst
    exact (C t).add (st.mul (((C 1).sub m).add
      (m.mul ((a _).comp k'))))
  · funext x
    simp [f, b, z]
  · have : Continuous g := by unfold g; fun_prop
    filter_upwards [this.continuousAt (x := t)
      (gt_mem_nhds (show g t < 0 by simp [g]))] with x (e : g x < 0)
    simp [f, b, o, show p (g x) = 0 from Real.smoothTransition.zero_of_nonpos e.le]
  · intro x nx
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
      (show x ∉ Metric.closedBall t r from fun h => nx (k h))] with y
      (e : y ∉ Metric.closedBall t r) s
    rw [Metric.mem_closedBall, Real.dist_eq, not_le] at e
    have a := sq_le_sq.mpr ((abs_of_pos h).trans_le e.le)
    have c' : c * r^2 = 2 := div_mul_cancel₀ _ (by positivity)
    have hg : 1 ≤ g y := by
      unfold g; rw [← sq]
      linarith [mul_le_mul_of_nonneg_left a d]
    simp [f, b, show p (g y) = 1 from Real.smoothTransition.one_of_one_le hg]
  · exact fun s => monotone_of_deriv_nonneg (fun x => (D s x).differentiableAt)
      (fun x => (B s x).trans (le s x))
  · intro s x
    rcases (B s x).eq_or_lt with e|e
    · right; simp [f, e.symm]
    · left; exact e.trans_le (le s x)

variable {U : Set ℝ} {t : ℝ} (g : SliceCollapse U t) (s : ℝ)

lemma point (x) : SmoothAt R R (g.f s) x :=
  (g.smooth (s, x)).slice

lemma ct : Continuous (g.f s) :=
  continuous_iff_continuousAt.mpr fun x => (g.point s x).continuous

lemma fix {x} (h : x ∉ U) : g.f s x = x :=
  (g.still x h).self_of_nhds s

lemma maps : MapsTo (g.f s) U U := by
  intro x m; by_contra u
  have n := g.still (g.f s x) u
  rcases lt_trichotomy x (g.f s x) with a|a|a
  · obtain ⟨_, l, r, h⟩ := ((frequently_lt_nhds _).and_eventually
      (Eventually.and (lt_mem_nhds a) n)).exists
    exact l.not_ge ((g.monotone s r.le).trans_eq (h s))
  · exact u (a ▸ m)
  · obtain ⟨_, l, r, h⟩ := ((frequently_gt_nhds _).and_eventually
      (Eventually.and (gt_mem_nhds a) n)).exists
    exact l.not_ge ((h s).symm.trans_le (g.monotone s r.le))

lemma onto (b : U ⊆ Band) :
    SurjOn (g.f s) (Icc (-1) 1) (Icc (-1) 1) := by
  have k := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) (g.ct s).continuousOn
  rwa [g.fix s (fun m => (b m).1.false), g.fix s (fun m => (b m).2.false)] at k

end SliceCollapse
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

namespace SliceCollapse

section

variable {U : Set ℝ} {t : ℝ} (g : SliceCollapse U t)
variable {x : Solid}

abbrev pause (s : ℝ) := reparametrize (g.f s)

lemma smooth_pause (z) : SmoothAt (R.prod ambientSpace) ambientSpace (uncurry g.pause) z := by
  have a : SmoothAt (R.prod ambientSpace) (R.prod R)
      (fun y => (y.1, axisCoord y.2)) z :=
    smoothAt_fst.pair ((smoothAt_axisCoord _).comp smoothAt_snd)
  have b : SmoothAt (R.prod ambientSpace) (R.prod (TangleCategory.Euclidean 2))
      (fun y => (g.f y.1 (axisCoord y.2), normalCoords y.2)) z :=
    ((g.smooth _).comp a).pair ((smoothAt_normalCoords _).comp smoothAt_snd)
  exact (smooth_space _).comp b

lemma d_pause (s x v) :
    derivAt ambientSpace ambientSpace (g.pause s) x v =
      slicePoint (axisCoord v * deriv (g.f s) (axisCoord x)) (normalCoords v) := by
  have a := (g.point s _).comp (smoothAt_axisCoord x)
  have b := a.pair (smoothAt_normalCoords x)
  have e := (smooth_space _).d_comp b
  erw [a.d_pair (smoothAt_normalCoords x), (g.point s _).d_comp (smoothAt_axisCoord x), d_self] at e
  refine (DFunLike.congr_fun e v).trans ?_
  erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, d_space, d_axisCoord, d_normalCoords, fderiv_eq_smul_deriv (𝕜 := ℝ) (F := ℝ)]
  rfl

lemma d_slicePoint (s x y) :
    derivAt ambientSpace ambientSpace (g.pause s) x (slicePoint 0 y) = slicePoint 0 y := by
  rw [d_pause, slicePoint_yz, show axisCoord (slicePoint 0 y) = 0 from rfl, zero_mul]

lemma fixed (s) (h : axisCoord x ∉ U) : g.pause s x = x :=
  Prod.ext (Prod.ext (g.fix s h) rfl) rfl

lemma barrel_iff (s) (b : U ⊆ Band) :
    g.pause s x ∈ barrel ↔ x ∈ barrel := by
  by_cases k : axisCoord x ∈ U
  · have u := (abs_lt.mpr (b k)).le
    have v := (abs_lt.mpr (b (g.maps s k))).le
    exact ⟨fun h => ⟨u, h.2⟩, fun h => ⟨v, h.2⟩⟩
  rw [g.fixed s k]

def pullback (w : BarrelFrame) (s : ℝ) : BarrelFrame :=
  pullFrame ambientSpace (B := ambientSpace) (g.pause s) w

variable {w : BarrelFrame} {q : Ends}

lemma agreesOutside_zero (w) : g.pullback w 0 = w := by
  unfold pullback pause
  rw [g.start, show reparametrize id = id from rfl, pullFrame_id]

lemma agreesOutside_upward (w s x) : g.pullback w s x vertical = w (g.pause s x) vertical := by
  erw [pullback, pullFrame_eq, ContinuousLinearMap.comp_apply, ← slicePoint_vertical,
      SliceCollapse.d_slicePoint]

lemma fixed_agreesOutside (w) (h : axisCoord x ∉ U) :
    ∀ᶠ y in 𝓝 x, ∀ s, g.pullback w s y = w y := by
  have e := continuous_axisCoord.continuousAt.eventually (g.still _ h)
  filter_upwards [e.eventually_nhds] with y k s
  have d : g.pause s =ᶠ[𝓝 y] id :=
    k.mono fun _ a => Prod.ext (Prod.ext (a s) rfl) rfl
  exact (pullFrame_germ w d).trans (congrFun (pullFrame_id w) y)

variable (b : U ⊆ Band) (h : Disk.Barrel.Tangle q w) (u : TransverseSlice w t)
include b h u

lemma surj (s) (m : x ∈ barrel) (i : g.pause s x ∈ TangleCategory.support w) :
    Surjective (g.pullback w s x) := by
  have j := (g.barrel_iff s b).mpr m
  rcases g.deriv_pos_or_eq_target s (axisCoord x) with k|e
  · refine ((h.regular _ j).surjective i).comp (show Surjective
        (derivAt ambientSpace ambientSpace _ _) from ?_)
    intro v
    exact ⟨slicePoint (axisCoord v / deriv (g.f s) (axisCoord x)) (normalCoords v), by
      rw [d_pause, slicePoint_yz, show ∀ a y, axisCoord (slicePoint a y) = a from fun _ _ => rfl,
        div_mul_cancel₀ _ k.ne', slicePoint_back (x := v) rfl]⟩
  have E : g.pause s x = slicePoint t (normalCoords x) := Prod.ext (Prod.ext e rfl) rfl
  rw [E] at i j
  intro v
  obtain ⟨y, rfl⟩ := u _ j i v
  exact ⟨slicePoint 0 y, by erw [pullback,pullFrame_eq,ContinuousLinearMap.comp_apply,SliceCollapse.d_slicePoint,
    sliceFrame_apply, E]⟩

lemma support (s) (m : x ∈ barrel) :
    x ∈ TangleCategory.support (g.pullback w s) ↔ g.pause s x ∈ TangleCategory.support w :=
  ⟨fun k n => k (by rw [pullback, pullFrame_eq, n]; rfl),
   fun i => surjective_nonzero (g.surj b h u s m i)⟩

lemma regularFamily (z) (m : z.2 ∈ barrel) :
    RegularFamilyAt R ambientSpace univ (g.pullback w) z :=
  have n : RegularFamilyAt R ambientSpace univ (fun _ => w) («over» (uncurry g.pause) z) :=
    (h.regular _ ((g.barrel_iff z.1 b).mpr m)).family
  n.pull trivial (g.smooth_pause z).smoothGermWithin (g.surj b h u _ m)

end

variable {J : Type} {p : J → Ends} {c : J → Inset} {q : Ends} {w : BarrelFrame}
variable {U : Set ℝ} {t : Band} (g : SliceCollapse U t.val)
variable (r : FreeSlice c U t)
variable (h : SlotDiagram p q c w) (u : TransverseSlice w t.val)
include r

include h in
lemma boundary_fix (x) (m : x ∈ rim) :
    ∀ᶠ y in 𝓝 x, ∀ s, g.pullback w s y = w y := by
  by_cases k : axisCoord x ∉ U
  · exact g.fixed_agreesOutside w k
  push Not at k
  have l := abs_lt.mpr (r.band k)
  have e := m.1.2.antisymm (le_of_not_gt fun n => m.2 ⟨l, n⟩)
  have a : ∀ᶠ y in 𝓝 (normalCoords x), ∀ z ∈ Icc (-1) 1, w (slicePoint z y) = 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro z i
    have f : ‖normalCoords (slicePoint z (normalCoords x))‖ = 1 := by rw [slicePoint_yz,e]
    exact ((splitCoords.symm.continuous.continuousAt (x := (normalCoords x, z))).eventually
      ((faces_iff.mpr h.boundaryGerm).side (slicePoint z (normalCoords x)) ⟨abs_le.mpr i, f.le⟩ f))
  filter_upwards [continuous_axisCoord.continuousAt (r.op.mem_nhds k),
    continuous_normalCoords.continuousAt.eventually a] with y (d : axisCoord y ∈ U) n s
  have z : w (g.pause s y) = 0 :=
    n _ (Ioo_subset_Icc_self (r.band (g.maps s d)))
  have z' : w y = 0 := n _ (Ioo_subset_Icc_self (r.band d))
  rw [pullback, pullFrame_eq, z, z']; rfl

include h u

lemma slotMotion : SlotMotion p q (fun _ => c) (g.pullback w) :=
  r.slotMotion h (fun x => Or.rec (g.fixed_agreesOutside w) (g.boundary_fix r h x))
    (g.regularFamily r.band h.toTangle u)

variable (s : ℝ)

lemma exteriorSupport (x : Solid) :
    x ∈ ((g.slotMotion r h u).slotDiagram s).exteriorSupport ↔ g.pause s x ∈ h.exteriorSupport := by
  have m := g.barrel_iff (x := x) s r.band
  have d : x ∈ exterior c ↔ g.pause s x ∈ exterior c := by
    by_cases k : axisCoord x ∈ U
    · exact iff_of_true (r.exterior_of k) (r.exterior_of (g.maps s k))
    rw [g.fixed s k]
  constructor
  · exact fun ⟨⟨b, n⟩, a⟩ => ⟨⟨m.mpr b, (g.support r.band h.toTangle u s b).mp n⟩, d.mp a⟩
  · exact fun ⟨⟨b, n⟩, a⟩ =>
      ⟨⟨m.mp b, (g.support r.band h.toTangle u s (m.mp b)).mpr n⟩, d.mpr a⟩

lemma reduce : ((g.slotMotion r h u).slotDiagram s).ColorContraction h (g.pause s) where
  ct := (reparametrize.continuous (g.ct s)).continuousOn
  maps _ m := (g.exteriorSupport r h u s _).mp m
  surj := by
    intro y m
    obtain ⟨x, _, e⟩ := g.onto s r.band (abs_le.mp m.1.1.1)
    have E : g.pause s (slicePoint x (normalCoords y)) = y :=
      Prod.ext (Prod.ext e rfl) rfl
    exact ⟨_, (g.exteriorSupport r h u s _).mpr (E.symm ▸ m), E⟩
  seals a i := g.fixed s (fun k => by
    have n := r.band k
    cases a
    · exact (lt_irrefl (-1 : ℝ)) n.1
    · exact (lt_irrefl (1 : ℝ)) n.2)
  maps_endpoints j _ _ := g.fixed s (r.free j _ ⟨_, ((p j).endpoint_rim ..).1, rfl⟩)
  solid a _ m _ n e :=
    reparametrize.solid (l := -1) (r := 1) continuous_id (g.monotone s) (t := h.exteriorSupport)
      (fun x => ⟨fun k => ⟨abs_le.mp k.1.1.1, (g.exteriorSupport r h u s x).mp k⟩,
       fun k => (g.exteriorSupport r h u s x).mpr k.2⟩) a m n e

lemma shoulder : Shoulder U w (g.pullback w s) := by
  intro x m k
  refine ⟨_, (g.barrel_iff s r.band).mpr m,
    (g.support r.band h.toTangle u s m).mp k, rfl, ?_⟩
  by_cases d : axisCoord x ∈ U
  · exact .inr ⟨g.maps s d, d⟩
  · exact .inl (g.fix s d)

lemma planar {a} (ph : h.Planar a) : ((g.slotMotion r h u).slotDiagram s).Planar a where
  clear := ph.clear
  planarAt x m :=
    let k := ph.planarAt _ ((g.exteriorSupport r h u s x).mp m)
    ⟨k.level, fun ha => by rw [agreesOutside_upward]; exact k.upward ha⟩

lemma slice (l : PlanarOnSlice w t.val) :
    ∃ m, Slice (g.pullback w 1) t.val m := by
  obtain ⟨m, k⟩ := u.foot t h.toTangle l
  refine ⟨m, fun x b e => ?_⟩
  rcases b.2.eq_or_lt with n|n
  · exact ((faces_iff.mpr ((g.slotMotion r h u).slotDiagram 1).boundaryGerm).side x b n).trans
      (m.line_zero n.ge).symm
  have a : g.pause 1 =ᶠ[𝓝 x] slicePoint t.val ∘ normalCoords := by
    have f : ∀ᶠ y in 𝓝 (axisCoord x), g.f 1 y = t.val := e.symm ▸ g.final
    filter_upwards [continuous_axisCoord.continuousAt.eventually f] with y hy
    exact Prod.ext (Prod.ext hy rfl) rfl
  filter_upwards [continuous_normalCoords.norm.continuousAt (gt_mem_nhds n),
    a.eventually_nhds] with y d E
  exact (pullFrame_germ (A := ambientSpace) (x := y) (B := ambientSpace) (f := g.pause 1)
      (f' := slicePoint t.val ∘ normalCoords) w E).trans
    (((smoothAt_normalCoords y).pullFrame_comp (smooth_slicePoint ..) w).symm.trans (pullFrame_mono (k _ d)))

end SliceCollapse

lemma FreeSlice.wait {J : Type} [Finite J] {p : J → Ends} {q : Ends} {w : BarrelFrame} {c}
    {U : Set ℝ} {t : Band} (r : FreeSlice c U t)
    (h : SlotDiagram p q c w) {a} (ph : h.Planar a)
    (u : TransverseSlice w t.val) (l : PlanarOnSlice w t.val) :
    ∃ v, ∃ k : SlotDiagram p q c v, k.Planar a ∧ TransfersEvaluation a h k ∧
      Shoulder U w v ∧ ∃ m, Slice v t.val m := by
  obtain ⟨g⟩ := SliceCollapse.make (r.op.mem_nhds r.mem)
  exact ⟨_, (g.slotMotion r h u).slotDiagram 1, g.planar r h u 1 ph,
    fun z => (g.slotMotion r h u).quote h rfl (g.agreesOutside_zero w) (g.reduce r h u 1) z,
    g.shoulder r h u 1, g.slice r h u l⟩

end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
