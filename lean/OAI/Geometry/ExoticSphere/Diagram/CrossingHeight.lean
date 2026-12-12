import OAI.Geometry.ExoticSphere.Diagram.HeightAdjustment

/-!
The normalized crossing has a localized height bump separating the two projected arms.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

namespace CrossingNormalization

variable {M : OpenManifold 3}

def band (r : ℝ) : Set Solid := square (4*r) ×ˢ sides.cl

structure CrossingBump (o : Orientation.Field M) (z : Fin 3 → Ribbon M) where
  radius : ℝ
  radius_pos : 0 < radius
  rounding : ℝ → ℝ
  rounded : SmoothedAbs (radius/4) rounding
  branchHeight : Fin 3 → Bool → ℝ → ℝ
  smooth (i b) (t : ℝ) : |t| ≤ 4*radius → SmoothAt R R (branchHeight i b) t
  bound (i b) (t : ℝ) : |t| ≤ 4*radius → |branchHeight i b t| < 1
  level (i b t) : (i ≠ 1 ∨ (radius/4 ≤ |t| ∧ |t| ≤ 4*radius)) → branchHeight i b t = 0
  gap : branchHeight 1 false 0 < branchHeight 1 true 0
  chart : Solid → M.X
  positive : ∀ x ∈ band radius, Manifold.Orientation.PreservesOrientationAt spaceOrientation o chart x
  inj : InjOn chart (band radius)
  support_iff (i) : ∀ x ∈ band radius,
    chart x ∈ (z i).s ↔ ∃ b t, x = (lane rounding i b t, branchHeight i b t)
  up (i) : ∀ x ∈ band radius, chart x ∈ (z i).s → (z i).v (chart x) = derivAt ambientSpace M chart x Diagram.vertical
  off : ∀ x ∉ chart '' (square (radius/4) ×ˢ sides.cl), ConsistentFraming z x

def interval (s : Interval) : Manifold.Collars.IncreasingDiffeo where
  fn x := middle s + radius s*x
  smooth := by fun_prop
  speed x := by simpa using radius_pos s
  onto y := ⟨(y-middle s) / radius s, by field_simp [(radius_pos s).ne']; ring⟩

lemma interval_lo (s : Interval) : interval s (-1) = s.lo := by
  change middle s + radius s * -1 = _
  unfold middle radius; ring

lemma interval_hi (s : Interval) : interval s 1 = s.hi := by
  change middle s + radius s * 1 = _
  unfold middle radius; ring

lemma interval_zero (s : Interval) : interval s 0 = middle s := by
  change middle s + radius s * 0 = _
  ring

lemma interval_mem (s : Interval) (x) : interval s x ∈ s.cl ↔ x ∈ sides.cl := by
  unfold Interval.cl
  rw [← interval_lo, ← interval_hi, mem_Icc, (interval s).strict.le_iff_le,
      (interval s).strict.le_iff_le]
  exact Iff.rfl

namespace NormalizedTriple
open HeightAdjustment

variable {o : Orientation.Field M} {L : Fin 3 → Ribbon M} {w : CrossingArcs} {f : Solid → M.X}
variable (a : NormalizedTriple o L w f)

lemma mark {i x} (m : x ∈ w.trace i) :
    f (a.adjustPoint i x) ∈ (a.adjustedRibbons i).s :=
  ((a.adjustedCrossing i).support_iff _ (a.adjustPoint_block m)).mpr ⟨x, m, rfl⟩

lemma core_iff (i x) : (a.adjustPoint i x).1 ∈ a.core ↔ x.1 ∈ a.core := by
  refine ⟨fun m => by_contra (fun n => ?_), fun n => (a.within i).maps 1 n⟩
  rw [show (a.adjustPoint i x).1 = x.1 from (a.within i).fixed 1 n] at m
  exact n m

lemma fst_one (x) : (a.adjustPoint 1 x).1 = x.1 := by
  change (a.q 1).f 1 x.1 = x.1
  rw [a.one]
  rfl

lemma foot {i x} (m : x ∈ w.trace i) : (a.adjustPoint i x).1 ∈ a.target i := by
  rw [← a.final_image]; exact ⟨_, ⟨x, m, rfl⟩, rfl⟩

lemma from_target {i x} (m : x ∈ a.target i) :
    ∃ y ∈ w.trace i, (a.adjustPoint i y).1 = x := by
  rw [← a.final_image] at m
  obtain ⟨_, ⟨y, n, rfl⟩, rfl⟩ := m
  exact ⟨_, n, rfl⟩

lemma plate_flat {i x} (n : i ≠ 1 ∨ (a.adjustPoint i x).1 ∉ a.hole) :
    a.liftAt i x.1 = 1 := by
  by_cases e : i = 1
  · subst i
    rw [a.fst_one] at n
    exact a.down (n.resolve_left (not_not.mpr rfl))
  simp [liftAt, e]

lemma flat {i x} (m : (a.adjustPoint i x).1 ∈ a.core)
    (n : i ≠ 1 ∨ (a.adjustPoint i x).1 ∉ a.hole) :
    (a.adjustPoint i x).2 = middle w.prism.z := by
  have r : a.cutoff x.1 = 1 := a.cutoff_one ((a.core_iff i x).mp m)
  simp [adjustPoint, mix, factor, a.plate_flat n, r]

lemma uniform {i x} (b : x ∈ w.prism.block)
    (n : f x ∈ (a.adjustedRibbons i).s) (m : x.1 ∈ a.core) :
    (a.adjustedRibbons i).v (f x) = verticalVector f x (radius w.prism.z) := by
  obtain ⟨y, t, rfl⟩ := ((a.adjustedCrossing i).support_iff _ b).mp n
  obtain ⟨r, _, e⟩ := a.cast.up i y t
  have g : a.cutoff y.1 = 1 := a.cutoff_one ((a.core_iff i y).mp m)
  rw [(a.adjustedCrossing i).verticalVector_eq y t r e, g]
  simp [mix]

lemma consistentFraming_flat {x} (b : x ∈ w.prism.block) (m : x.1 ∈ a.core)
    (n : x.1 ∉ a.hole) : ConsistentFraming a.adjustedRibbons (f x) := by
  intro i h j
  obtain ⟨y, t, rfl⟩ := ((a.adjustedCrossing i).support_iff _ b).mp h
  have g := (a.off n j).mpr ((a.off n i).mp (a.foot t))
  obtain ⟨z, k, e⟩ := a.from_target g
  have p : a.adjustPoint j z = a.adjustPoint i y := by
    refine Prod.ext e ?_
    rw [a.flat m (Or.inr n)]
    exact a.flat (e ▸ m) (Or.inr (e ▸ n))
  have l := p ▸ a.mark k
  exact ⟨l, (a.uniform b h m).trans (a.uniform b l m).symm⟩

lemma outside {x : Solid} (n : x.1 ∉ a.core) (i) :
    a.adjustPoint i x = (x.1, mix (a.cutoff x.1) x.2 (middle w.prism.z)) := by
  have m : (a.adjustPoint i x).1 ∉ a.hole :=
    fun h => n ((a.core_iff i x).mp (a.enough (a.hole_in h)))

  simp [adjustPoint, (a.within i).fixed 1 n, factor, a.plate_flat (Or.inr m)]

lemma consistentFraming_out {x} (b : x ∈ w.prism.block) (n : x.1 ∉ a.core) :
    ConsistentFraming a.adjustedRibbons (f x) := by
  intro i h j
  obtain ⟨y, t, rfl⟩ := ((a.adjustedCrossing i).support_iff _ b).mp h
  have m := mt (a.core_iff i y).mpr n
  have u := a.proper.within i t
  obtain ⟨s, g⟩ := a.consistentFraming y u m i (a.cast.maps t) j
  have p := (a.cast.screen j _ u).mp s
  have e := (a.outside m j).trans (a.outside m i).symm
  obtain ⟨r, _, k⟩ := a.cast.up i y t
  refine ⟨e ▸ a.mark p, ?_⟩
  rw [(a.adjustedCrossing i).verticalVector_eq y t r k, ← e,
      (a.adjustedCrossing j).verticalVector_eq y p r (g.symm.trans k)]

lemma consistentFraming_ext {x} (n : x ∉ f '' w.prism.block) : ConsistentFraming a.adjustedRibbons x := by
  have v := (consistentFraming_near a.cast).filter_mono (nhds_le_nhdsSet
    (show x ∈ (f '' w.prism.center)ᶜ from fun h => n (image_mono w.prism.sub h)))
    |>.self_of_nhds
  intro i h j
  have m := ((a.adjustedCrossing i).off x n).1.mp h
  obtain ⟨t, e⟩ := v i m j
  exact ⟨((a.adjustedCrossing j).off x n).1.mpr t,
    (((a.adjustedCrossing i).off x n).2 m).trans (e.trans (((a.adjustedCrossing j).off x n).2 t).symm)⟩

def stage : Solid → Solid := Prod.map a.interpolatedChart (interval w.prism.z)

lemma stage_block {x} (m : x ∈ band a.radius) : a.stage x ∈ w.prism.block :=
  ⟨w.prism.floor_sub (a.floor_sq m.1), (interval_mem ..).mpr m.2⟩

lemma stage_core {x} (m : x ∈ band a.radius) : (a.stage x).1 ∈ a.core :=
  a.enough ⟨_, m.1, rfl⟩

lemma stage_pos {x} (m : x ∈ band a.radius) :
    Manifold.Orientation.PreservesOrientationAt spaceOrientation spaceOrientation a.stage x :=
  (a.pos_sq _ m.1).prod ((interval _).positive.pointwise _)

lemma consistentFraming_final {x} (n : x ∉ (f ∘ a.stage) '' (square (a.radius/4) ×ˢ sides.cl)) :
    ConsistentFraming a.adjustedRibbons x := by
  by_cases m : x ∈ f '' w.prism.block
  swap
  · exact a.consistentFraming_ext m
  obtain ⟨⟨y, z⟩, b, rfl⟩ := m
  by_cases c : y ∈ a.core
  swap
  · exact a.consistentFraming_out b c
  apply a.consistentFraming_flat b c
  rintro ⟨v, h, rfl⟩
  obtain ⟨u, rfl⟩ := (interval w.prism.z).onto z
  exact n ⟨(v, u), ⟨window_sub _ h, (interval_mem ..).mp b.2⟩, rfl⟩

lemma stage_v {i x} (m : x ∈ band a.radius) (k : f (a.stage x) ∈ (a.adjustedRibbons i).s) :
    (a.adjustedRibbons i).v (f (a.stage x)) = derivAt ambientSpace M (f ∘ a.stage) x vertical := by
  have b := a.stage_block m
  have s := LocalDiffeoAt.smoothAt (a.stage_pos m).regular

  rw [a.uniform b k (a.stage_core m), (a.cast.smoothAt b).d_comp s]
  change _ = derivAt ambientSpace M f _ (derivAt ambientSpace ambientSpace a.stage x
      Diagram.vertical)
  rw [vertical_affine s (c := a.interpolatedChart x.1) (b := middle _) (r := radius w.prism.z)
      (fun _ => rfl),
    map_smul]
  rfl

def hue (i : Fin 3) (b : Bool) (t : ℝ) :=
  if i = 1 then (interval w.prism.z).symm (a.adjustPoint 1 (a.arm b t)).2 else 0

lemma hue_s (i b) (t : ℝ) (m : |t| ≤ 4*a.radius) : SmoothAt R R (a.hue i b) t := by
  by_cases n : i = 1
  swap
  · unfold hue; simp only [ite_eq_right n]; exact smoothAt_const _
  subst i
  have s := a.smoothAt b (m.trans a.small.le)
  have p : SmoothAt R R (fun t => (a.adjustPoint 1 (a.arm b t)).2) t :=
    mix_smoothAt (s.fst.comp_smoothMap ((a.cutoff_s _).mul (a.plate_s 1 _))) s.snd (smoothAt_const _)
  exact p.comp_smoothMap ((interval _).symm.localDiffeoAt _).smoothAt

lemma hue_bound (i b) (t : ℝ) (m : |t| ≤ 4*a.radius) : |a.hue i b t| < 1 := by
  unfold hue
  split
  · apply abs_lt.mpr
    apply ((interval w.prism.z).maps_Ioo (interval_lo _) (interval_hi _) _).mp
    rw [(interval _).right]
    exact a.adjustPoint_height (a.trace_iff.mpr ⟨b, t, m.trans a.small.le, rfl⟩)
  norm_num

lemma arm_fst (b t) :
    (a.adjustPoint 1 (a.arm b t)).1 = a.interpolatedChart (lane a.rounding 1 b t) := by
  rw [a.fst_one]
  exact (a.exact_diagonal b t).symm

lemma level (i b) (t : ℝ) (m : i ≠ 1 ∨ (a.radius/4 ≤ |t| ∧ |t| ≤ 4*a.radius)) :
    a.hue i b t = 0 := by
  unfold hue
  split
  next n =>
    obtain ⟨l, k⟩ := m.resolve_left (not_not.mpr n)
    have p := a.rounded.lane_square 1 b a.scale.le k
    apply (interval w.prism.z).inj
    rw [(interval _).right, interval_zero]
    apply a.flat
    · rw [a.arm_fst]
      exact a.enough ⟨_, p, rfl⟩
    rw [a.arm_fst]
    exact Or.inr (mt (a.hole_iff p).mp (lane_dry _ _ _ l))
  rfl

lemma hue_gap : a.hue 1 false 0 < a.hue 1 true 0 := by
  have e (b) : (a.adjustPoint 1 (a.arm b 0)).2 = (a.arm b 0).2 := by
    have l : a.liftAt 1 (a.arm b 0).1 = 0 := by
      rw [show (a.arm b 0).1 = a.interpolatedChart 0 from (a.zero b).symm]
      exact a.high.eq_of_nhds
    simp [adjustPoint, mix, factor, l]
  apply (interval w.prism.z).symm.strict
  rw [e, e]
  exact a.gap

lemma arm_stage (b t) :
    a.adjustPoint 1 (a.arm b t) = a.stage (lane a.rounding 1 b t, a.hue 1 b t) :=
  Prod.ext (a.arm_fst b t) ((interval _).right _).symm

lemma support_iff (i) (x : Solid) (m : x ∈ band a.radius) :
    f (a.stage x) ∈ (a.adjustedRibbons i).s ↔ ∃ b t, x = (lane a.rounding i b t, a.hue i b t) := by
  rw [(a.adjustedCrossing i).support_iff _ (a.stage_block m)]
  constructor
  · rintro ⟨y, h, e⟩
    by_cases n : i = 1
    · subst i
      obtain ⟨b, t, p, rfl⟩ := a.trace_iff.mp h
      rw [a.arm_stage] at e
      exact ⟨b, t, Prod.ext (a.inj (Or.inl m.1) (Or.inr ⟨b, t,
        p, rfl⟩) (congrArg Prod.fst e.symm))
        ((interval _).inj (congrArg Prod.snd e.symm))⟩
    have l := a.foot h
    rw [e] at l
    obtain ⟨b, k⟩ := a.rounded.lane_of_style i ((a.read i m.1).mp l)
    refine ⟨b, _, Prod.ext k.symm ?_⟩
    apply (interval w.prism.z).inj
    rw [a.level _ _ _ (Or.inl n), interval_zero]
    change (a.stage x).2 = _
    rw [← e]
    exact a.flat (e ▸ a.stage_core m) (Or.inl n)
  rintro ⟨b, t, rfl⟩
  by_cases n : i = 1
  · subst i
    have l := track_le 1 (show lane a.rounding 1 b t ∈ _ from m.1)
    rw [lane_left ..] at l
    exact ⟨_, a.trace_iff.mpr ⟨b, t, l.trans a.small.le, rfl⟩, a.arm_stage b t⟩

  obtain ⟨y, h, e⟩ := a.from_target ((a.read i m.1).mpr (a.rounded.style_lane i b t))
  refine ⟨y, h, Prod.ext e ?_⟩
  have m' : (a.adjustPoint i y).1 ∈ a.core := by rw [e]; exact a.stage_core m
  rw [a.flat m' (Or.inl n), a.level _ _ _ (Or.inl n)]
  exact (interval_zero _).symm

def crossingBump : CrossingBump o a.adjustedRibbons where
  radius := a.radius
  radius_pos := a.radius_pos
  rounding := a.rounding
  rounded := a.rounded
  branchHeight := a.hue
  smooth := a.hue_s
  bound := a.hue_bound
  level := a.level
  gap := a.hue_gap
  chart := f ∘ a.stage
  positive _ m := (a.stage_pos m).comp (a.cast.positive _ (a.stage_block m))
  inj := by
    refine a.cast.inj.comp ?_ (fun _ => a.stage_block)
    intro x m y n e
    exact Prod.ext (a.inj (Or.inl m.1) (Or.inl n.1) (congrArg Prod.fst e))
      ((interval _).inj (congrArg Prod.snd e))
  support_iff := a.support_iff
  up _ _ := a.stage_v
  off _ := a.consistentFraming_final

end NormalizedTriple
end CrossingNormalization
end Diagram

end

end OAI.Geometry.ExoticSphere
