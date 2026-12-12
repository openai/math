import OAI.Geometry.Skein.SignedDisk.Generators.Folding
import OAI.Geometry.Skein.SignedDisk.Generators.PlanarIsotopy

/-!
Collared disks in a slab cap planar links with blackboard framing.
-/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing
open FramedFamily hiding ModelSpace
open FramedCurve Manifold.PlanarIsotopy

structure CircleCap where
  boundaryCurve : Set ℂ
  simpleClosed : SmoothJordanCurve boundaryCurve
  uniformization : Topology.Schoenflies.PlaneDiffeomorph
  normalizes_boundary : StraightensCurve uniformization boundaryCurve
  low : ℝ
  high : ℝ
  start : 1/2 ≤ low
  rising : low < high
  high_le_one : high ≤ 1

namespace CircleCap

variable (d : CircleCap)

def scaledTime (r : ℝ) := (r-d.low)/(d.high-d.low)

/-- Squared radius. -/
def radiusProfile (r : ℝ) := 1 - cut (d.scaledTime r) * d.scaledTime r

lemma radiusProfile_cd : ContDiff ℝ ∞ d.radiusProfile := by
  have : ContDiff ℝ ∞ cut :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold radiusProfile scaledTime
  fun_prop

lemma gap_pos : 0 < d.high-d.low := sub_pos.mpr d.rising

lemma radiusProfile_antitone : Antitone d.radiusProfile := by
  intro r s h
  have l : d.scaledTime r ≤ d.scaledTime s :=
    div_le_div_of_nonneg_right (by linarith) d.gap_pos.le

  unfold radiusProfile
  by_cases p : d.scaledTime s ≤ 1/4
  · rw [cut_left p, cut_left (l.trans p)]
    simp
  push Not at p
  nlinarith [cut_mono l,
    show 0 ≤ cut (d.scaledTime r) from Real.smoothTransition.nonneg _]

lemma radiusProfile_low {r} (h : r ≤ d.low) : d.radiusProfile r = 1 := by
  have l : d.scaledTime r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) d.gap_pos.le
  rw [radiusProfile, cut_left (by linarith), zero_mul, sub_zero]

lemma radiusProfile_zero : d.radiusProfile 0 = 1 :=
  d.radiusProfile_low (by linarith [d.start])

lemma radiusProfile_le (r) : d.radiusProfile r ≤ 1 := by
  rcases le_total r d.low with l|l
  · exact (d.radiusProfile_low l).le
  exact (d.radiusProfile_antitone l).trans_eq (d.radiusProfile_low le_rfl)

lemma scaledTime_high : d.scaledTime d.high = 1 := div_self d.gap_pos.ne'

lemma radiusProfile_high : d.radiusProfile d.high = 0 := by
  rw [radiusProfile, scaledTime_high, cut_right (by norm_num)]; norm_num

lemma radiusProfile_nonneg {r} : 0 ≤ d.radiusProfile r ↔ r ≤ d.high := by
  refine ⟨fun h => ?_, fun l => d.radiusProfile_high ▸ d.radiusProfile_antitone l⟩
  by_contra! l
  have p : 1 < d.scaledTime r := (lt_div_iff₀ d.gap_pos).mpr (by linarith)
  rw [radiusProfile, cut_right (by linarith)] at h
  linarith

lemma radiusProfile_pos {r} (h : r < d.high) : 0 < d.radiusProfile r := by
  have p : d.scaledTime r < 1 := (div_lt_iff₀ d.gap_pos).mpr (by linarith)

  unfold radiusProfile
  by_cases l : d.scaledTime r ≤ 1/4
  · rw [cut_left l]; simp
  push Not at l
  nlinarith [show cut (d.scaledTime r) ≤ 1 from Real.smoothTransition.le_one _]

def definingMap (x : SpaceTime) : TransversePlane :=
  (x.2.2.2, ‖d.uniformization (chart x.2)‖^2 - d.radiusProfile x.1)

lemma definingMap_cd : ContDiff ℝ ∞ d.definingMap := by
  have h : ContDiff ℝ ∞ d.uniformization := d.uniformization.contMDiff.contDiff
  exact (contDiff_snd.snd.snd).prodMk
    (((contDiff_norm_sq ℝ).comp (h.comp (chart_cd.comp contDiff_snd))).sub
      (d.radiusProfile_cd.comp contDiff_fst))

lemma definingMap_mem {x} :
    d.definingMap x = 0 ↔ x.2.2.2 = 0 ∧ ‖d.uniformization (chart x.2)‖^2 = d.radiusProfile x.1 := by
  rw [definingMap, Prod.ext_iff]; exact and_congr_right fun _ => sub_eq_zero

lemma definingMap_rank (x) (m : d.definingMap x = 0) :
    Surjective (fderiv ℝ d.definingMap x) := by
  obtain ⟨z, h⟩ := d.definingMap_mem.mp m
  rintro ⟨a, b⟩
  have l : x.1 ≤ d.high :=
    d.radiusProfile_nonneg.mp (h ▸ sq_nonneg _)
  have df := d.definingMap_cd.contDiffAt (x := x) |>.differentiableAt (by simp)
  rcases l.eq_or_lt with e|lt
  · let G (t : ℝ) : SpaceTime := (x.1 + (d.high-d.low)*(b*t), insertZ (chart x.2) (a*t))
    refine touch_curve' df (g := G) ?_ ?_ ?_

    · simp only [G, mul_zero, add_zero]
      exact Prod.ext rfl (inPlane_chart z)
    · unfold G insertZ; fun_prop
    have at0 : HasDerivAt (fun t : ℝ => (a*t, b*t)) (a, b) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul a).prodMk
        ((hasDerivAt_id' (0 : ℝ)).const_mul b))
    apply at0.congr_of_eventuallyEq
    have c : Continuous (fun t : ℝ => b*t) := by fun_prop
    filter_upwards [c.continuousAt (x := 0) |>.eventually
      (lt_mem_nhds (show -(1/2) < b*0 by linarith))] with t ht
    refine Prod.ext rfl ?_
    change ‖d.uniformization (chart x.2)‖^2 - d.radiusProfile (G t).1 = b*t
    have w : d.scaledTime (G t).1 = 1 + b*t := by
      unfold G scaledTime; dsimp only; rw [e]
      exact (div_eq_iff d.gap_pos.ne').mpr (by ring)
    change -(1/2) < b*t at ht
    rw [h, e, radiusProfile_high, radiusProfile, w, cut_right (by linarith)]
    ring
  let n := d.uniformization (chart x.2)
  let k := b/(2*d.radiusProfile x.1)
  let G (t : ℝ) : SpaceTime :=
    (x.1, insertZ (d.uniformization.symm ((1+k*t) • n)) (a*t))
  refine touch_curve' df (g := G) ?_ ?_ ?_
  · simp only [G, n, mul_zero, add_zero, one_smul, d.uniformization.symm_apply_apply]
    exact Prod.ext rfl (inPlane_chart z)

  · have dg : ContDiff ℝ ∞ G :=
      contDiff_const.prodMk (insertZ_cd.comp
        ((d.uniformization.symm.contMDiff.contDiff.comp (by fun_prop)).prodMk (by fun_prop)))
    exact dg.contDiffAt.differentiableAt (by simp)
  have eq : d.definingMap ∘ G = fun t : ℝ => (a*t, b*t + (k^2*d.radiusProfile x.1)*t^2) := by
    funext t
    refine Prod.ext rfl ?_
    change ‖d.uniformization (d.uniformization.symm ((1+k*t) • n))‖^2 - d.radiusProfile x.1 =
      b*t + (k^2*d.radiusProfile x.1)*t^2
    rw [d.uniformization.apply_symm_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show ‖n‖^2 = _ from h]
    have w : k*(2*d.radiusProfile x.1) = b :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (d.radiusProfile_pos lt).ne')
    linear_combination t*w
  rw [eq]
  simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul a).prodMk
    (((hasDerivAt_id' (0 : ℝ)).const_mul b).add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (k^2*d.radiusProfile x.1))))

def capFrame := zeroSetFrame d.definingMap

lemma capFrame_reg : RegularField d.capFrame :=
  regular_zeroSetFrame d.definingMap_cd d.definingMap_rank

lemma capFrame_mark {x} :
    x ∈ MovieMap.support d.capFrame ↔ x.2.2.2 = 0 ∧ ‖d.uniformization (chart x.2)‖^2 =
      d.radiusProfile x.1 :=
  (mark_zeroSetFrame (d.definingMap_rank x)).trans d.definingMap_mem

lemma capFrame_vertical {x} (m : x ∈ MovieMap.support d.capFrame) :
    d.capFrame x (0, 0, 0, 1) = (1, 0) := by
  have e := (mark_zeroSetFrame (d.definingMap_rank x)).mp m
  rw [capFrame, zeroSetFrame, ite_eq_left e]
  let g (t : ℝ) := x + t • ((0, 0, 0, 1) : SpaceTime)
  refine touch_curve (d.definingMap_cd.contDiffAt.differentiableAt (by simp))
    (g := g) (by simp [g]) _ ?_ ?_
  · simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const ((0, 0, 0, 1) :
            SpaceTime)).const_add x)
  have j : d.definingMap ∘ g = fun t => (t, 0) := by
    obtain ⟨z, h⟩ := d.capFrame_mark.mp m
    funext t
    simp [definingMap, g, z, chart] at *
    exact sub_eq_zero.mpr h
  rw [j]
  exact (hasDerivAt_id' _).prodMk (hasDerivAt_const ..)

open Metric

lemma capFrame_le_high {x} (m : x ∈ MovieMap.support d.capFrame) : x.1 ≤ d.high :=
  d.radiusProfile_nonneg.mp ((d.capFrame_mark.mp m).2 ▸ sq_nonneg _)

lemma capFrame_isle {x} (m : x ∈ MovieMap.support d.capFrame) :
    chart x.2 ∈ closedRegion d.boundaryCurve := by
  rw [d.normalizes_boundary.closedRegion_eq, mem_preimage, mem_closedBall_zero_iff]
  nlinarith [(d.capFrame_mark.mp m).2, d.radiusProfile_le x.1, sq_nonneg (‖d.uniformization (chart x.2)‖-1)]

lemma capFrame_start {x : SpaceTime} (l : x.1 ≤ d.low) :
    x ∈ MovieMap.support d.capFrame ↔ x.2 ∈ inPlane '' d.boundaryCurve := by
  rw [capFrame_mark, d.radiusProfile_low l, d.normalizes_boundary.curve]
  constructor
  · rintro ⟨z, h⟩
    exact ⟨chart x.2, mem_sphere_zero_iff_norm.mpr
        (by nlinarith [norm_nonneg (d.uniformization (chart x.2))]),
      inPlane_chart z⟩
  rintro ⟨v, m, e⟩
  rw [← e]
  exact ⟨rfl, by rw [show chart (inPlane v) = v from rfl, mem_sphere_zero_iff_norm.mp m]; simp⟩

/-- The closed disc. -/
def support : Set SpaceTime := MovieMap.support d.capFrame ∩ Prod.fst ⁻¹' Ici 0

lemma support_compact : IsCompact d.support :=
  (isCompact_Icc.prod (d.simpleClosed.compact_closedRegion.image
        inPlane_cd.continuous)).of_isClosed_subset
    (d.capFrame_reg.closed.inter (isClosed_Ici.preimage continuous_fst))
    (fun _ m => ⟨⟨m.2, d.capFrame_le_high m.1⟩,
      ⟨_, d.capFrame_isle m.1, inPlane_chart (d.capFrame_mark.mp m.1).1⟩⟩)

def toDisk (x : SpaceTime) : ℂ := (1-x.1/2) • d.uniformization (chart x.2)

def radiusSq (r : ℝ) := (1-r/2)^2 * d.radiusProfile r

lemma radiusSq_strict : StrictAntiOn d.radiusSq (Iic d.high) := by
  intro r _ s ls l
  have k := l.trans_le (show s ≤ d.high from ls)
  have p : 0 < 1 - s/2 := by linarith [d.high_le_one,(mem_Iic.mp ls)]
  exact calc
    _ ≤ (1-s/2)^2 * d.radiusProfile r :=
      mul_le_mul_of_nonneg_left (d.radiusProfile_antitone l.le) (sq_nonneg _)
    _ < _ := mul_lt_mul_of_pos_right (by nlinarith) (d.radiusProfile_pos k)

lemma radiusSq_eq {x} (m : x ∈ MovieMap.support d.capFrame) :
    d.radiusSq x.1 = ‖d.toDisk x‖^2 := by
  rw [toDisk, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, (d.capFrame_mark.mp m).2]
  rfl

lemma toDisk_bij : BijOn d.toDisk d.support (closedBall 0 1) := by
  have l : 0 ≤ d.high := by linarith [d.rising,d.start]
  have w : d.radiusSq 0 = 1 := by simp [radiusSq,radiusProfile_zero]
  have p {r} (m : r ≤ d.high) : 1 - r/2 ≠ 0 := by linarith [d.high_le_one]
  refine ⟨?_, ?_, ?_⟩
  · intro x mx
    have k := d.radiusSq_strict.antitoneOn (mem_Iic.mpr l)
      (mem_Iic.mpr (d.capFrame_le_high mx.1)) mx.2
    rw [w, d.radiusSq_eq mx.1] at k
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_nonneg (‖d.toDisk x‖-1)]

  · intro x mx y my e
    have r := d.radiusSq_strict.injOn (mem_Iic.mpr (d.capFrame_le_high mx.1))
      (mem_Iic.mpr (d.capFrame_le_high my.1))
      (by rw [d.radiusSq_eq mx.1, d.radiusSq_eq my.1, e])
    rw [toDisk, toDisk, r] at e
    have j := d.uniformization.injective
      (smul_right_injective ℂ (p (d.capFrame_le_high my.1)) e)
    refine Prod.ext r ?_
    exact (inPlane_chart (d.capFrame_mark.mp mx.1).1).symm.trans
      ((congrArg inPlane j).trans (inPlane_chart (d.capFrame_mark.mp my.1).1))
  intro z mz
  have g : Continuous d.radiusSq := by
    have := d.radiusProfile_cd.continuous
    unfold radiusSq; fun_prop
  have r : ‖z‖^2 ∈ Icc (d.radiusSq d.high) (d.radiusSq 0) := by
    rw [w, radiusSq, radiusProfile_high, mul_zero]
    exact ⟨sq_nonneg _, by nlinarith [mem_closedBall_zero_iff.mp mz, norm_nonneg z]⟩
  obtain ⟨t, mt, e⟩ := intermediate_value_Icc' l g.continuousOn r
  let x := (t, inPlane (d.uniformization.symm ((1-t/2)⁻¹ • z)))
  have a : d.uniformization (chart x.2) = (1-x.1/2)⁻¹ • z := d.uniformization.apply_symm_apply _
  refine ⟨x, ⟨d.capFrame_mark.mpr ⟨rfl, ?_⟩, mt.1⟩, ?_⟩
  · rw [a, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, ← e, radiusSq]
    exact inv_mul_cancel_left₀ (pow_ne_zero _ (p mt.2)) _

  rw [toDisk, a, smul_inv_smul₀ (p mt.2)]

def homeo : d.support ≃ₜ (closedBall (0 : ℂ) 1) := by
  haveI := isCompact_iff_compactSpace.mp d.support_compact
  refine Continuous.homeoOfEquivCompactToT2 (f := d.toDisk_bij.equiv _) ?_
  have c : Continuous d.toDisk := by
    have t := d.uniformization.continuous
    have := chart_cd.continuous
    unfold toDisk; fun_prop
  exact (c.comp continuous_subtype_val).subtype_mk _

lemma support_connected : IsConnected d.support := by
  have := isConnected_iff_connectedSpace.mp
    (isConnected_closedBall (x := (0 : ℂ)) zero_le_one)
  exact isConnected_iff_connectedSpace.mpr
    (d.homeo.symm.surjective.connectedSpace d.homeo.symm.continuous)

lemma exists_framed_cap (s : ConormalField Space) (h : RegularField s)
    (m : MovieMap.support s = inPlane '' d.boundaryCurve) (a : ∀ x ∈ MovieMap.support s,
        PositiveHorizontal (s x (0, 0, 1))) :
    ∃ t : ConormalField SpaceTime, RegularField t ∧ MovieMap.support t =
      MovieMap.support d.capFrame ∧
      ∀ x : SpaceTime, x.1 ≤ 1/8 → t x = productRegion s x := by
  let u := productRegion s
  let U : Set SpaceTime := Prod.fst ⁻¹' Iio (1/2)
  have o : IsOpen U := isOpen_Iio.preimage continuous_fst

  have mu (x : SpaceTime) : x ∈ MovieMap.support u ↔ x.2 ∈ MovieMap.support s :=
    (productRegion_holds s x.1).mem
  have e (x : SpaceTime) (mx : x ∈ U) :
      x ∈ MovieMap.support u ↔ x ∈ MovieMap.support d.capFrame := by
    rw [mu, m, d.capFrame_start (((show x.1 < 1/2 from mx).le).trans d.start)]
  have c : IsPreconnected (MovieMap.support u ∩ U) := by
    have : MovieMap.support u ∩ U = Iio ((1/2) : ℝ) ×ˢ (inPlane '' d.boundaryCurve) := by
      ext x; rw [mem_inter_iff, mu, m, and_comm]; rfl
    rw [this]
    exact isPreconnected_Iio.prod
      (d.simpleClosed.connected.image _ inPlane_cd.continuous.continuousOn).isPreconnected
  have g (x : SpaceTime) (mx : x ∈ MovieMap.support u ∩ U) :
      PositiveHorizontal (frameChange (u x) (d.capFrame x) (1, 0)) := by
    have r : PositiveHorizontal (u x (0, 0, 0, 1)) := a x.2 ((mu x).mp mx.1)
    have v : PositiveHorizontal (d.capFrame x (0, 0, 0, 1)) := by
      rw [d.capFrame_vertical ((e x mx.2).mp mx.1)]
      exact ⟨zero_lt_one, rfl⟩
    rw [(frameChange_of_open h.productRegion d.capFrame_reg o e mx).1] at v
    exact r.ray v
  let f (x : SpaceTime) := 2 * cut (2*x.1) - 1
  have df : ContDiff ℝ ∞ f := by
    have : ContDiff ℝ ∞ cut :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    unfold f; fun_prop

  have r (x) (n : x ∉ U) : ∀ᶠ y in 𝓝 x, f y = 1 := by
    change ¬ x.1 < 1/2 at n
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds
      (show 1/4 < x.1 by linarith))] with y hy
    change 1/4 < y.1 at hy
    unfold f; rw [cut_right (by linarith)]; norm_num
  obtain ⟨t, l, j, k⟩ := frameChange_blend h.productRegion d.capFrame_reg o e c g df r
  refine ⟨t, l, j, fun x hx => k x ?_⟩
  unfold f
  rw [cut_left (by linarith)]; norm_num

end CircleCap

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing
open FramedFamily hiding ModelSpace
open FramedCurve Manifold.PlanarIsotopy

section
variable {X I : Type} [TopologicalSpace X] [Finite I]

lemma counts_many [TopologicalSpace.MetrizableSpace X] (s : I → Set X)
    (k : ∀ i, IsCompact (s i)) (d : Pairwise fun i j => Disjoint (s i) (s j))
    (h : ∀ i, Topology.AlexanderSpanier.HasEuler (s i) 1) :
    Topology.AlexanderSpanier.HasEuler (⋃ i, s i) (Nat.card I) := by
  let := Fintype.ofFinite I
  have main (a : Finset I) : Topology.AlexanderSpanier.HasEuler (⋃ i ∈ a, s i) a.card := by
    induction a using Finset.induction_on with
    | empty =>
      rw [show (⋃ i ∈ (∅ : Finset I), s i) = ∅ by ext; simp, Finset.card_empty, Nat.cast_zero]
      exact Topology.AlexanderSpanier.hasEuler_empty
    | @insert i a m ih =>
      rw [Finset.card_insert_of_notMem m, Nat.cast_add, Nat.cast_one,
        Finset.set_biUnion_insert, union_comm]
      refine Topology.AlexanderSpanier.hasEuler_disjoint_union (a.finite_toSet.isCompact_biUnion
          (fun i _ => k i))
        (k i) ih (h i) ?_
      exact disjoint_iUnion_left.mpr fun j => disjoint_iUnion_left.mpr fun w =>
        d (by rintro rfl; contradiction)
  rw [show (⋃ i, s i) = ⋃ i ∈ (Finset.univ : Finset I), s i by ext; simp, Nat.card_eq_fintype_card]
  exact main Finset.univ

lemma colors_many (s : I → Set X)
    (k : ∀ i, IsClosed (s i)) (d : Pairwise fun i j => Disjoint (s i) (s j))
    (h : ∀ i, IsConnected (s i)) :
    Nat.card C((⋃ i, s i), Bool) = 2 ^ Nat.card I := by
  let S := ⋃ i, s i
  choose p m using fun i => (h i).nonempty
  let pt (i) : S := ⟨p i, mem_iUnion.mpr ⟨i, m i⟩⟩
  let eval (f : C(S, Bool)) (i) := f (pt i)
  have b : Bijective eval := by
    constructor
    · intro f g e
      ext x
      obtain ⟨i, mx⟩ := mem_iUnion.mp x.2
      have w (f : C(S, Bool)) : f x = eval f i := by
        let := isConnected_iff_connectedSpace.mp (h i)
        have c := isPreconnected_range (f.continuous.comp
          (continuous_inclusion (show s i ⊆ S from subset_iUnion s i)))
        exact c.subsingleton ⟨⟨_, mx⟩, rfl⟩ ⟨⟨_, m i⟩, rfl⟩
      rw [w f, w g, e]
    intro f
    let g (x : X) := decide (∃ i, x ∈ s i ∧ f i = true)
    have eq (i) (x : X) (mx : x ∈ s i) : g x = f i := by
      apply Bool.eq_iff_iff.mpr
      unfold g; rw [decide_eq_true_eq]
      refine ⟨?_, fun e => ⟨_, mx, e⟩⟩
      rintro ⟨j, n, e⟩
      have : i = j := by_contra fun ne => disjoint_left.mp (d ne) mx n
      exact this ▸ e

    have c : ContinuousOn g S := (locallyFinite_of_finite s).continuousOn_iUnion k
      (fun i => continuousOn_const.congr (eq i))
    exact ⟨⟨_, continuousOn_iff_continuous_domRestrict.mp c⟩, funext fun i => eq i _ (m i)⟩
  rw [Nat.card_congr (Equiv.ofBijective eval b), Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

end

/-- The bottom disc of marks in nonnegative depths. -/
def CapSupport (t : ConormalField SpaceTime) := MovieMap.support t ∩ Prod.fst ⁻¹' Ici 0

structure DiskFilling (s : ConormalField Space) (port : Set ℂ) (t : ConormalField SpaceTime)
    (n : ℕ) :
    Prop where
  regular : RegularField t
  collar : ∀ x : SpaceTime, x.1 ≤ 1/8 → t x = productRegion s x
  bound : ∀ x ∈ MovieMap.support t, x.1 ≤ 1 ∧ chart x.2 ∈ port ∧ x.2.2.2 = 0
  reach : ∀ x ∈ CapSupport t, ∃ K ⊆ CapSupport t, IsPreconnected K ∧ x ∈ K ∧ ∃ y ∈ K, y.1 = 0
  compact : IsCompact (CapSupport t)
  counts : Topology.AlexanderSpanier.HasEuler (CapSupport t) n
  colors : Nat.card C(MovieMap.support s, Bool) = 2 ^ n

variable {I : Type} [Finite I]

lemma exists_disjoint_circleCaps (S : I → Set ℂ)
    (h : ∀ i, SmoothJordanCurve (S i))
    (d : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∃ ds : I → CircleCap, (∀ i, (ds i).boundaryCurve = S i) ∧
      Pairwise fun i j => Disjoint (MovieMap.support (ds i).capFrame) (MovieMap.support (ds j).capFrame) := by
  let rankSet (i) := {k | closedRegion (S k) ⊆ closedRegion (S i)}
  let f (n : ℕ) : ℝ := 1 - 1/(n+2 : ℝ)
  have fm : StrictMono f := by
    intro a b l
    have lt : (a : ℝ) < b := by exact_mod_cast l
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
      (by linarith : (a : ℝ) + 2 < b + 2)) 1
  choose b buoy using fun i => (h i).straightensCurve
  let D (i : I) : CircleCap :=
    ⟨S i, h i, b i, buoy i, f (rankSet i).ncard, f ((rankSet i).ncard+1),

      (show (1 : ℝ)/2 ≤ f 0 by norm_num [f]).trans (fm.monotone (Nat.zero_le _)),
      fm (Nat.lt_succ_self _), sub_le_self _ (by positivity)⟩
  have sep (i j) (nest : closedRegion (S i) ⊆ innerRegion (S j)) :
      Disjoint (MovieMap.support (D i).capFrame) (MovieMap.support (D j).capFrame) := by
    have r : rankSet i ⊂ rankSet j := by
      constructor
      · intro k m
        exact fun _ z => (nest (m z)).1
      · intro le
        obtain ⟨z, m⟩ := (h j).connected.nonempty
        have w : closedRegion (S j) ⊆ closedRegion (S i) := le (show j ∈ rankSet j from Subset.rfl)
        exact (nest (w ((h j).subset_closedRegion m))).2 m
    have a : (D i).high ≤ (D j).low :=
      fm.monotone (ncard_lt_ncard r)
    refine disjoint_left.mpr fun x mx my => ?_
    have lt := ((D i).capFrame_le_high mx).trans a
    obtain ⟨z, mz, e⟩ := ((D j).capFrame_start lt).mp my
    have n := (nest ((D i).capFrame_isle mx)).2
    rw [← e] at n
    exact n mz
  refine ⟨D, fun _ => rfl, ?_⟩
  intro i j ne
  rcases (h i).disjoint_cases (h j) (d ne) with l|r|apart
  · exact sep i j l
  · exact (sep j i r).symm
  · exact disjoint_left.mpr fun _ mi mj =>
      disjoint_left.mp apart ((D i).capFrame_isle mi) ((D j).capFrame_isle mj)

lemma diskFilling_many {s : ConormalField Space}
    (reg : RegularField s)
    (a : ∀ x ∈ MovieMap.support s, PositiveHorizontal (s x (0, 0, 1)))
    {port : Set ℂ} (b : BoundedDomain port)
    (w : ∀ x ∈ MovieMap.support s, chart x ∈ port)
    (S : I → Set ℂ) (h : ∀ i, SmoothJordanCurve (S i))
    (d : Pairwise fun i j => Disjoint (S i) (S j))
    (u : MovieMap.support s = ⋃ i, inPlane '' S i) :
    ∃ t, DiskFilling s port t (Nat.card I) := by
  let K (i) := inPlane '' S i
  have k (i) : IsClosed (K i) := ((h i).compact.image inPlane_cd.continuous).isClosed
  have dis : Pairwise fun i j => Disjoint (K i) (K j) := by
    refine fun i j n => disjoint_left.mpr ?_
    rintro _ ⟨x, mx, rfl⟩ ⟨y, my, e⟩
    have : x = y := congrArg chart e.symm
    exact disjoint_left.mp (d n) mx (this ▸ my)
  have sub (i) : K i ⊆ MovieMap.support s := u.symm ▸ subset_iUnion K i
  let si (i) := (K i).indicator s
  have eq (i) : MovieMap.support s ∩ K i = K i := inter_eq_self_of_subset_right (sub i)
  have m (i) : MovieMap.support (si i) = K i := (mark_indicator _ _).trans (eq i)
  have rg (i) : RegularField (si i) := by
    refine regular_closed_cut reg ((eq i).symm ▸ k i) ?_
    have : MovieMap.support s \ K i = ⋃ j : {j // j ≠ i}, K j := by

      ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨mx, n⟩
        obtain ⟨j, mj⟩ := mem_iUnion.mp (u ▸ mx)
        exact ⟨⟨j, by rintro rfl; exact n mj⟩, mj⟩
      rintro ⟨⟨j, n⟩, mj⟩
      exact ⟨sub _ mj, disjoint_left.mp (dis n) mj⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun _ => k _
  obtain ⟨D, e, apart⟩ := exists_disjoint_circleCaps S h d
  have we (i) : MovieMap.support (si i) = inPlane '' (D i).boundaryCurve := by rw [e,m]
  have rise (i) (x) (mx : x ∈ MovieMap.support (si i)) : PositiveHorizontal (si i x (0, 0, 1)) := by
    rw [m] at mx
    unfold si; rw [indicator_of_mem mx]
    exact a x (sub i mx)
  choose ti tri tmi tci using fun i => (D i).exists_framed_cap (si i) (rg i) (we i) (rise i)
  obtain ⟨t, tr, tm, te⟩ := regular_family ti tri (by
    intro i j ne; rw [tmi, tmi]; exact apart ne)
  have tm' : MovieMap.support t = ⋃ i, MovieMap.support (D i).capFrame :=
    tm.trans (iUnion_congr tmi)
  have oval : CapSupport t = ⋃ i, (D i).support := by
    rw [CapSupport, tm', iUnion_inter]; rfl
  refine ⟨t, tr, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · rintro ⟨r, x⟩ l
    have tide (i) : (r, x) ∈ MovieMap.support (ti i) ↔ x ∈ K i := by
      rw [MovieMap.mem_support, tci i _ l, ← m]
      exact (productRegion_holds (si i) r).mem
    by_cases mx : x ∈ MovieMap.support s
    · obtain ⟨i, mi⟩ := mem_iUnion.mp (u ▸ mx)
      rw [te i ((tide i).mpr mi), tci i _ l]
      have : si i x = s x := indicator_of_mem mi _
      exact congrArg (fun L => L ∘L ContinuousLinearMap.snd ℝ ℝ Space) this
    have n : (r, x) ∉ MovieMap.support t := by
      rw [tm]
      intro j
      obtain ⟨i, mi⟩ := mem_iUnion.mp j
      exact mx (sub i ((tide i).mp mi))
    rw [off_support.mp n]
    exact (off_support.mp (mt (productRegion_holds s r).mem.mp mx)).symm
  · intro x mx
    rw [tm'] at mx
    obtain ⟨i, mi⟩ := mem_iUnion.mp mx
    refine ⟨((D i).capFrame_le_high mi).trans (D i).high_le_one, ?_, ((D i).capFrame_mark.mp mi).1⟩
    have l : (D i).boundaryCurve ⊆ port := by
      rw [e]
      intro z mz
      exact w _ (sub i ⟨z, mz, rfl⟩)
    have g :=
      (D i).simpleClosed.large_in_outerRegion b.preconnected_compl (compl_subset_compl.mpr l)
        b.complement_mem_cocompact
    by_contra n; exact g n ((D i).capFrame_isle mi)

  · rw [oval]; intro x mx
    obtain ⟨i, mi⟩ := mem_iUnion.mp mx
    obtain ⟨z, mz⟩ := (D i).simpleClosed.connected.nonempty
    have l : (0 : ℝ) ≤ (D i).low := by linarith [(D i).start]
    exact ⟨_, subset_iUnion _ i, (D i).support_connected.isPreconnected, mi,
      (0, inPlane z), ⟨((D i).capFrame_start l).mpr ⟨_, mz, rfl⟩, show (0 : ℝ) ≤ 0 from le_rfl⟩, rfl⟩
  · rw [oval]; exact isCompact_iUnion fun i => (D i).support_compact
  · rw [oval]
    refine counts_many _ (fun i => (D i).support_compact)
      (fun _ _ n => (apart n).mono inter_subset_left inter_subset_left) ?_
    intro i
    exact Topology.AlexanderSpanier.hasEuler_homeomorph (D i).homeo.symm
      (Topology.AlexanderSpanier.hasEuler_convex (isCompact_closedBall ..) (convex_closedBall ..)
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  · rw [u]
    exact colors_many K k dis fun i => (h i).connected.image _
      inPlane_cd.continuous.continuousOn

lemma diskFilling {s : ConormalField Space}
    (reg : RegularField s) (compact : IsCompact (MovieMap.support s))
    (z : ∀ x ∈ MovieMap.support s, x.2.2 = 0)
    (a : ∀ x ∈ MovieMap.support s, PositiveHorizontal (s x (0, 0, 1)))
    {port : Set ℂ} (b : BoundedDomain port)
    (w : ∀ x ∈ MovieMap.support s, chart x ∈ port) :
    ∃ t n, DiskFilling s port t n := by
  have e : inPlane ⁻¹' MovieMap.support s = chart '' MovieMap.support s := by
    ext x
    refine ⟨fun m => ⟨_, m, rfl⟩, ?_⟩
    rintro ⟨y, m, rfl⟩
    rwa [mem_preimage, inPlane_chart (z y m)]
  obtain ⟨R, f, h, d, m⟩ := smoothJordanCurves_of_curve
    (e.symm ▸ compact.image chart_cd.continuous : IsCompact (inPlane ⁻¹' MovieMap.support s))
    (fun _ => mid_inPlane reg z)
  let : Finite R := f
  have u : MovieMap.support s = ⋃ i : R, inPlane '' i.val := by
    rw [← image_iUnion, ← sUnion_eq_iUnion, m]
    exact Subset.antisymm (fun x mx => ⟨chart x,
      by rw [mem_preimage,inPlane_chart (z x mx)]; exact mx,
      inPlane_chart (z x mx)⟩)
      (image_preimage_subset _ _)
  obtain ⟨t, c⟩ := diskFilling_many reg a b w Subtype.val
    (fun i : R => h i.2)
    (fun i j n => d i.2 j.2 (mt Subtype.ext n)) u
  exact ⟨_, _, c⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators
