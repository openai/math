import OAI.Geometry.Skein.CylinderDecorations
import OAI.Geometry.Skein.TangentDirections
import OAI.Geometry.Skein.WeightedTangle.Basic

/-!
Smooth families of framed strands are built from a displacement profile that is constant outside a
bounded interval.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

abbrev FrameMap := Plane →L[ℝ] Plane

abbrev DiskManifold := Manifold.Collars.planeDisk.toOpenManifold

abbrev Spine := Cylinder.infiniteCylinder Manifold.Collars.planeDisk

abbrev FrameSpace := vec FrameMap

structure FramedPoint where
  y : Plane
  inPlate : y ∈ disk 2
  frame : FrameMap
  pos : 0 < frame.det

abbrev FramedPoint.pt (b : FramedPoint) : Manifold.Collars.DiskPoint := ⟨b.y, b.inPlate⟩

def tip (e : Bool) : ℝ := cond e 1 (-1)

def far (r : ℝ) (e : Bool) (x : ℝ) := cond e (r < x) (x < -r)

def InteriorRadius (r : ℝ) := 0 < r ∧ r < 1

def ConstantNearEnds {Z : Type} (f : ℝ → Z) (r : ℝ) :=
  ∀ e x, far r e x → f x = f (tip e)

structure Strand where
  framedPoint : ℝ → FramedPoint
  smooth_position : ContDiff ℝ ∞ (fun x => (framedPoint x).y)
  smooth : ContDiff ℝ ∞ (fun x => (framedPoint x).frame)
  constantNearEnds : ∃ r, InteriorRadius r ∧ ConstantNearEnds framedPoint r

variable {I : Type} {r x : ℝ} {e : Bool}

lemma far.nhds (h : far r e x) : ∀ᶠ y in 𝓝 x, far r e y := by
  cases e
  · exact gt_mem_nhds h
  · exact lt_mem_nhds h

lemma far.sub {r' : ℝ} (h : far r e x) (le : r' ≤ r) : far r' e x := by
  cases e
  · exact lt_of_lt_of_le h (neg_le_neg le)
  · exact lt_of_le_of_lt le h

lemma InteriorRadius.far (hr : InteriorRadius r) (e) : far r e (tip e) := by
  cases e; exact neg_lt_neg hr.2; exact hr.2

lemma ConstantNearEnds.sub {Z : Type} {f : ℝ → Z} {r' : ℝ} (t : ConstantNearEnds f r)
    (le : r ≤ r') :
    ConstantNearEnds f r' :=
  fun _ _ h => t _ _ (h.sub le)

lemma exists_uniform_radius [Finite I] {p : I → ℝ → Prop}
    (mono : ∀ i a b, a ≤ b → p i a → p i b) (hp : ∀ i, ∃ r, InteriorRadius r ∧ p i r) :
    ∃ r, InteriorRadius r ∧ ∀ i, p i r := by
  have d : ∀ᶠ r in 𝓝[<] (1 : ℝ), InteriorRadius r :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      self_mem_nhdsWithin
  apply (d.and _).exists
  apply eventually_all.mpr; intro i
  obtain ⟨r, dr, pr⟩ := hp i
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds dr.2)]
    with y hy
  exact mono _ r y hy.le pr

def FramedPoint.iso (b : FramedPoint) : Plane ≃L[ℝ] Plane :=
  (b.frame.toLinearMap.equivOfDetNeZero b.pos.ne').toContinuousLinearEquiv

lemma FramedPoint.bijective (b : FramedPoint) : Bijective b.frame :=
  b.iso.bijective

abbrev oval : TopologicalSpace.Opens Plane := ⟨disk 2, Metric.isOpen_ball⟩

lemma oval_here (x : Manifold.Collars.DiskPoint) :
    LocalDiffeoAt DiskManifold (TangleCategory.Euclidean 2) Subtype.val x :=
  localDiffeoAt_val (A := TangleCategory.Euclidean 2) oval x

lemma d_oval (x : Manifold.Collars.DiskPoint) :
    derivAt DiskManifold (TangleCategory.Euclidean 2) Subtype.val x = .id ℝ _ :=
  d_chart_self (A := DiskManifold) x

namespace Strand

variable (s : Strand)

abbrev position (x : ℝ) : Manifold.Collars.DiskPoint := (s.framedPoint x).pt

def slope (x : ℝ) : ℝ →L[ℝ] Plane := fderiv ℝ (fun z => (s.framedPoint z).y) x

lemma point (x : ℝ) : SmoothAt R (TangleCategory.Euclidean 2) (fun x => (s.framedPoint x).y) x :=
  smoothAt_id.post _ s.smooth_position (TangleCategory.Euclidean 2).atlas.dim

lemma position_smooth_position (x) : SmoothAt R DiskManifold s.position x :=
  recover_smoothAt (oval_here _) Subtype.val_injective (s.point x)

lemma position_d (x) : derivAt R DiskManifold s.position x = s.slope x := by
  have h := (oval_here _).smoothAt.d_comp (s.position_smooth_position x)
  rw [d_oval, ContinuousLinearMap.id_comp] at h
  exact h.symm.trans mfderiv_eq_fderiv

def definingMap (z : Manifold.Collars.DiskPoint × ℝ) : Plane :=
  (s.framedPoint z.2).frame (z.1.val - (s.framedPoint z.2).y)

lemma definingMap_zero (z : Manifold.Collars.DiskPoint × ℝ) :
    s.definingMap z = 0 ↔ z.1 = s.position z.2 := by
  unfold definingMap
  rw [map_eq_zero_iff _ (s.framedPoint z.2).bijective.1, sub_eq_zero]
  change z.1.val = (s.position z.2).val ↔ _
  exact Subtype.val_inj

abbrev jet (x : ℝ) : Plane × ℝ →L[ℝ] Plane :=
  (s.framedPoint x).frame.comp (.fst ℝ Plane ℝ - (s.slope x).comp (.snd ℝ Plane ℝ))

lemma jet_transverse (x : ℝ) (v : Plane) : s.jet x (v, 0) = (s.framedPoint x).frame v := by
  change (s.framedPoint x).frame (v - s.slope x 0) = _
  rw [map_zero, sub_zero]

lemma jet_surj (x : ℝ) : Surjective (s.jet x) := by
  intro v
  obtain ⟨u, rfl⟩ := (s.framedPoint x).bijective.2 v
  exact ⟨_, s.jet_transverse x u⟩

lemma jet_eq (x : ℝ) (h : SmoothAt Spine (TangleCategory.Euclidean 2) s.definingMap (s.position x,
        x)) :
    derivAt Spine (TangleCategory.Euclidean 2) s.definingMap (s.position x, x) = s.jet x := by
  apply ContinuousLinearMap.ext
  rintro ⟨v, t⟩
  change Plane at v
  change ℝ at t
  have tangent :
      derivAt Spine (TangleCategory.Euclidean 2) s.definingMap (s.position x, x) (s.slope x t, t) =
        0 := by
    have n := mapsTangent_id R x t
    have a := (((n.test (s.position_smooth_position x)).pair n).test h).congr
      (.of_forall fun y => (s.definingMap_zero (s.position y, y)).mpr rfl)
    have b := a.deriv_eq.symm
    rwa [position_d, d_const] at b
  change _ = (s.framedPoint x).frame (v - s.slope x t)
  have a := (oval_here (s.position x)).smoothAt
  have b :=
    smoothAt_const (B := TangleCategory.Euclidean 2) (s.framedPoint x).y (A := DiskManifold)
      (x := s.position x)
  have e := (a.sub b).d_post (s.framedPoint x).frame (TangleCategory.Euclidean 2).atlas.dim
  erw [a.d_sub b, d_const, d_oval, sub_zero] at e
  calc
    _ = derivAt Spine (TangleCategory.Euclidean 2) s.definingMap (s.position x, x) (v - s.slope x t, 0) := by
      rw [← sub_self t, ← Prod.mk_sub_mk, map_sub, tangent, sub_zero]
    _ = derivAt DiskManifold (TangleCategory.Euclidean 2) (fun y => s.definingMap (y, x)) (s.position x) (v - s.slope x t) :=
      (((mapsTangent_id DiskManifold _ _).pair (mapsTangent_const R x)).test h).deriv_eq.symm
    _ = _ := DFunLike.congr_fun e _

lemma slope_tail (h : ConstantNearEnds s.framedPoint r) (t : far r e x) : s.slope x = 0 := by
  have E : s.position =ᶠ[𝓝 x] fun _ => s.position (tip e) :=
    t.nhds.mono (fun _ a => congrArg FramedPoint.pt (h e _ a))
  erw [← position_d, d_congr E, d_const]

end Strand

variable {n : ℕ}

structure SmoothStrandFamily (A : OpenManifold n) (s : Set A.X) (f : A.X → Strand) : Prop where
  spot : ∀ z, z.1 ∈ s → SmoothGermWithin (A.prod R) (TangleCategory.Euclidean 2)
    (fun y => ((f y.1).framedPoint y.2).y) (Prod.fst ⁻¹' s) z
  frame : ∀ z, z.1 ∈ s → SmoothGermWithin (A.prod R) FrameSpace
    (fun y => ((f y.1).framedPoint y.2).frame) (Prod.fst ⁻¹' s) z
  constantNearEnds : ∃ r, InteriorRadius r ∧ ∀ p ∈ s, ConstantNearEnds (f p).framedPoint r

variable {A : OpenManifold n} {s : Set A.X} {f : A.X → Strand}

lemma SmoothStrandFamily.const (g : Strand) : SmoothStrandFamily A s (fun _ => g) where
  spot _ _ := ((g.point _).comp smoothAt_snd).smoothGermWithin
  frame _ _ := (smoothAt_snd.post _ g.smooth rfl).smoothGermWithin
  constantNearEnds := let ⟨_, d, t⟩ := g.constantNearEnds; ⟨_, d, fun _ _ => t⟩

lemma SmoothStrandFamily.nib (w : SmoothStrandFamily A s f) (z) (hz : z.1 ∈ s) :
    SmoothGermWithin (A.prod Spine) (TangleCategory.Euclidean 2) (fun y => (f y.1).definingMap y.2)
      (Prod.fst ⁻¹' s) z := by
  have h : SmoothGermWithin (A.prod Spine) (A.prod R) (fun y => (y.1, y.2.2)) (Prod.fst ⁻¹' s) z :=
    (smoothAt_fst.pair smoothAt_snd.snd).smoothGermWithin
  exact (((w.frame _ hz).comp h hz self_mem_nhdsWithin).prodVec
    (((oval_here _).smoothAt.comp smoothAt_snd.fst).smoothGermWithin.sub
      ((w.spot _ hz).comp h hz self_mem_nhdsWithin))).post
    _ (contDiff_fst.clm_apply contDiff_snd) (TangleCategory.Euclidean 2).atlas.dim

lemma SmoothStrandFamily.continuousOn_position (w : SmoothStrandFamily A s f) :
    ContinuousOn (fun z => (f z.1).position z.2) (Prod.fst ⁻¹' s) := by
  intro z hz
  apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  exact (w.spot z hz).continuous hz

lemma SmoothStrandFamily.range (w : SmoothStrandFamily A s f) (hs : IsCompact s) :
    ∃ K, IsCompact K ∧ ∀ p ∈ s, ∀ x, (f p).position x ∈ K := by
  refine ⟨_, (hs.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image_of_continuousOn
    (w.continuousOn_position.mono fun _ h => h.1), ?_⟩
  obtain ⟨r, d, t⟩ := w.constantNearEnds
  intro p hp x
  rcases lt_or_ge x (-1) with h|h
  · exact ⟨(p, -1), ⟨hp, le_rfl, by norm_num⟩,
      congrArg FramedPoint.pt (t p hp false x (h.trans (neg_lt_neg d.2))).symm⟩
  rcases lt_or_ge 1 x with j|j
  · exact ⟨(p, 1), ⟨hp, by norm_num, le_rfl⟩,
      congrArg FramedPoint.pt (t p hp true x (d.2.trans j)).symm⟩
  exact ⟨(p, x), ⟨hp, h, j⟩, rfl⟩

end

end OAI.Geometry.Skein.WeightedTangle.Crossing

/-! Exact shape of the crossing strands. -/

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

open Real (smoothTransition)

private def cutoffCorrection (x : ℝ) : ℝ :=
  smoothTransition (4*x-1) * (1/4 - x) + smoothTransition (4*x-2) / 4

def displacementProfile (x : ℝ) : ℝ := x + cutoffCorrection x - cutoffCorrection (-x)

def bump (x : ℝ) : ℝ := smoothTransition (2 - 32*x^2)

lemma displacementProfile_smooth : ContDiff ℝ ∞ displacementProfile := by
  have h : ContDiff ℝ ∞ cutoffCorrection :=
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)).add
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).div_const _)
  exact (contDiff_id.add h).sub (h.comp contDiff_id.neg)

lemma bump_smooth : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma displacementProfile_neg (x : ℝ) : displacementProfile (-x) = -displacementProfile x := by
  unfold displacementProfile; rw [neg_neg]; ring

variable {x : ℝ}

private lemma cutoffCorrection_zero (h : x ≤ 1/4) : cutoffCorrection x = 0 := by
  unfold cutoffCorrection
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma displacementProfile_id (h : |x| ≤ 1/4) : displacementProfile x = x := by
  rw [displacementProfile, cutoffCorrection_zero ((le_abs_self _).trans h),
      cutoffCorrection_zero ((neg_le_abs _).trans h)]
  ring

lemma displacementProfile_zero : displacementProfile 0 = 0 := displacementProfile_id (by norm_num)

lemma displacementProfile_far (h : 3/4 ≤ x) : displacementProfile x = 1/2 := by
  rw [displacementProfile, cutoffCorrection_zero (x := -x) (by linarith), cutoffCorrection,
    Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma displacementProfile_range (h : 0 < x) :
    0 < displacementProfile x ∧ displacementProfile x ≤ x ∧ displacementProfile x ≤ 1/2 := by
  by_cases s : x ≤ 1/4
  · rw [displacementProfile_id (by rwa [abs_of_pos h])]
    exact ⟨h, le_rfl, by linarith⟩
  rw [displacementProfile, cutoffCorrection_zero (x := -x) (by linarith), cutoffCorrection]
  by_cases m : x ≤ 1/2
  · rw [Real.smoothTransition.zero_of_nonpos (x := 4*x-2) (by linarith)]
    have p := Real.smoothTransition.nonneg (4*x-1)
    have q := Real.smoothTransition.le_one (4*x-1)
    have u : 0 ≤ x - 1/4 := by linarith
    constructor
    · nlinarith
    constructor <;> nlinarith
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    have p := Real.smoothTransition.nonneg (4*x-2)
    have q := Real.smoothTransition.le_one (4*x-2)
    constructor
    · linarith
    constructor <;> linarith

lemma displacementProfile_abs (x : ℝ) : |displacementProfile x| ≤ 1/2 := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [← abs_neg, ← displacementProfile_neg]
    have p := displacementProfile_range (neg_pos.mpr h)
    exact (abs_of_pos p.1).le.trans p.2.2
  · rw [displacementProfile_zero]; norm_num
  exact (abs_of_pos (displacementProfile_range h).1).le.trans (displacementProfile_range h).2.2

lemma displacementProfile_eq_zero : displacementProfile x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra n
    rcases lt_or_gt_of_ne n with k|k
    · have p := (displacementProfile_range (neg_pos.mpr k)).1
      rw [displacementProfile_neg, h, neg_zero] at p
      exact lt_irrefl _ p
    · exact (displacementProfile_range k).1.ne' h
  · rintro rfl; exact displacementProfile_zero

lemma bump_zero (h : 1/4 ≤ |x|) : bump x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs x, sq_nonneg (|x| - 1/4)]

lemma bump_one (h : |x| ≤ 1/8) : bump x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [(abs_le.mp h).1, (abs_le.mp h).2]

lemma bump_nonneg (x : ℝ) : 0 ≤ bump x :=
  Real.smoothTransition.nonneg _

lemma bump_le_one (x : ℝ) : bump x ≤ 1 :=
  Real.smoothTransition.le_one _

abbrev Offset := {e : ℝ // |e| ≤ 1/4}

def plus : Offset := ⟨1/4, by norm_num⟩

def minus : Offset := ⟨-(1/4), by norm_num⟩

def collision : Offset := ⟨0, by norm_num⟩

lemma plus_pos : 0 < plus.val := by norm_num [plus]

lemma minus_neg : minus.val < 0 := by norm_num [minus]

/-- The positive branch slopes are ±1/4 near 0. -/
def pos (e : ℝ) (i : Bool) (x : ℝ) : Plane :=
  cond i (pair (displacementProfile x / 4, 0)) (pair (-(displacementProfile x / 4), e*bump x))

lemma pos_smooth (i : Bool) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => pos z.1 i z.2) := by
  have y := (displacementProfile_smooth.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ))).div_const 4
  cases i
  · exact pair.contDiff.comp (y.neg.prodMk
      (contDiff_fst.mul (bump_smooth.comp contDiff_snd)))
  · exact pair.contDiff.comp (y.prodMk contDiff_const)

lemma pos_collision (e x : ℝ) :
    pos e false x = pos e true x ↔ x = 0 ∧ e = 0 := by
  change pair _ = pair _ ↔ _
  rw [pair.injective.eq_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b⟩
    obtain rfl : x = 0 := displacementProfile_eq_zero.mp (by linarith)
    rw [bump_one (by norm_num), mul_one] at b
    exact ⟨rfl, b⟩
  · rintro ⟨rfl, rfl⟩
    simp [displacementProfile_zero]

lemma pos_mem (e : Offset) (i : Bool) (x : ℝ) : pos e.val i x ∈ disk 2 := by
  suffices h : ∀ y z, |y| ≤ 1/8 → |z| ≤ 1/4 → pair (y,z) ∈ disk 2 by
    have y : |displacementProfile x / 4| ≤ 1/8 := by rw [abs_div,abs_of_pos (show (0:ℝ)<4 by norm_num)]; linarith [displacementProfile_abs x]
    cases i
    · apply h _ _ ((abs_neg _).le.trans y)
      rw [abs_mul, abs_of_nonneg (bump_nonneg x)]
      simpa using mul_le_mul e.prop (bump_le_one x) (bump_nonneg x)
        (by norm_num : (0 : ℝ) ≤ 1/4)
    · exact h _ _ y (by norm_num)
  intro y z hy hz
  change dist _ _ < 1
  rw [dist_zero_right]
  have E := EuclideanSpace.norm_sq_eq (pair (y, z))
  rw [Fin.sum_univ_two, pair_fst, pair_snd, Real.norm_eq_abs, Real.norm_eq_abs] at E
  nlinarith [abs_nonneg y, abs_nonneg z]

def footprint (t i : Bool) : Plane :=
  pair (if i = t then 1/8 else -(1/8), 0)

lemma interiorRadius_shape : InteriorRadius (3/4) := ⟨by norm_num, by norm_num⟩

lemma pos_far (e : ℝ) (i t : Bool) (x : ℝ) (h : far (3/4) t x) :
    pos e i x = footprint t i := by
  cases t
  · have h : x < -(3/4) := h
    have l' : displacementProfile x = -(1/2) := by
      have a := displacementProfile_far (x := -x) (by linarith)
      rw [displacementProfile_neg] at a
      linarith
    have b := bump_zero (x := x) (by linarith [neg_le_abs x])
    cases i <;> norm_num [pos, footprint, l', b]
  · have h : 3/4 < x := h
    have b := bump_zero (x := x) (by linarith [le_abs_self x])
    cases i <;> norm_num [pos, footprint, displacementProfile_far h.le, b]

lemma pos_tip (e : ℝ) (i t : Bool) :
    pos e i (tip t) = footprint t i :=
  pos_far e i t _ (interiorRadius_shape.far t)

end

end OAI.Geometry.Skein.WeightedTangle.Crossing
