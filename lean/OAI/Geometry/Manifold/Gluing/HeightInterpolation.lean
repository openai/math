import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.Geometry.Manifold.Gluing.HeightDerivatives

/-!
Interpolating along diagonal rays gives a compactly supported change of octant coordinates that
matches the two rounding heights near the boundary.
-/

namespace OAI.Geometry.Manifold.Gluing.OctantHeights

open Function Set Filter _root_.Topology Metric MeasureTheory intervalIntegral _root_.Manifold
open scoped NNReal ContDiff
noncomputable section

open Rounding
namespace WidthControl
variable (T : WidthControl)

lemma positive : 0 < T.s := zero_lt_one.trans T.one_lt

lemma threshold_pos : 0 < 1 / (2*T.s^2) := by positivity [(T.positive)]

abbrev threshold : ℝ := 1 / (2*T.s^2)

lemma threshold_lt_one : T.threshold < 1 :=
  (div_lt_one (by positivity [T.positive])).mpr (by nlinarith [T.one_lt])

private lemma one_sub_threshold_pos : 0 < 1 - T.threshold := by linarith [T.threshold_lt_one]

def cutoff (x : ℝ) := Real.smoothTransition ((x-T.threshold)/(1-T.threshold))

theorem smooth_cutoff : ContDiff ℝ ∞ T.cutoff := by unfold cutoff; fun_prop

def ψ (x : ℝ) := ∫ u in 0..x, T.cutoff u

lemma hasDerivAt_integral (x : ℝ) : HasDerivAt T.ψ (T.cutoff x) x :=
  integral_hasDerivAt_right (T.smooth_cutoff.continuous.intervalIntegrable ..)
  (T.smooth_cutoff.continuous.stronglyMeasurableAtFilter ..) T.smooth_cutoff.continuous.continuousAt

private theorem smooth_integral : ContDiff ℝ ∞ T.ψ := by
 rw [contDiff_infty_iff_deriv]; refine ⟨fun x => (T.hasDerivAt_integral x).differentiableAt, ?_⟩
 rw [funext fun x => (T.hasDerivAt_integral x).deriv]; exact T.smooth_cutoff

lemma integral_zero {x : ℝ} (h : x ≤ T.threshold) (k : 0 ≤ x) : T.ψ x = 0 :=
 (integral_congr (a := 0) (b := x) (μ := volume) (g := fun _ : ℝ => (0 : ℝ))
     (fun _ hu => Real.smoothTransition.zero_of_nonpos (by
  rw [uIcc_of_le k] at hu; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((mem_Icc.mp hu).2.trans h)) T.one_sub_threshold_pos.le))).trans (by simp)

private lemma integral_affine {x : ℝ} (h : 1 ≤ x) : T.ψ x = T.ψ 1 + x - 1 := by
 have L : ∫ u in 1..x, T.cutoff u = x-1 := calc
    _ = ∫ _u : ℝ in 1..x, (1 : ℝ) := integral_congr fun y hy => (Real.smoothTransition.one_of_one_le ((one_le_div T.one_sub_threshold_pos).2 (by rw [uIcc_of_le h] at hy; exact sub_le_sub_right (mem_Icc.mp hy).1 _)))
    _ = _ := by simp
 have w :=
   integral_add_adjacent_intervals (μ := volume) (T.smooth_cutoff.continuous.intervalIntegrable 0 1)
     (T.smooth_cutoff.continuous.intervalIntegrable 1 x)
 unfold ψ; rw [← w, L]; ring

lemma monotone_integral : Monotone T.ψ :=
  monotone_of_deriv_nonneg (T.smooth_integral.differentiable (by simp))
    (fun x => ((T.hasDerivAt_integral x).deriv).symm ▸ Real.smoothTransition.nonneg _)

lemma monotone_sub_integral : Monotone fun x => x-T.ψ x := by
 let f : ℝ→ℝ := fun x => x-T.ψ x
 have h (x) : HasDerivAt f (1-T.cutoff x) x := (hasDerivAt_id x).sub (T.hasDerivAt_integral x)
 exact monotone_of_deriv_nonneg (fun x => (h x).differentiableAt) fun x => ((h x).deriv).symm ▸
   sub_nonneg.mpr (Real.smoothTransition.le_one _)

def mix (l r : ℝ) := l-T.ψ l + T.ψ r

lemma smooth_mix : ContDiff ℝ ∞ (Function.uncurry T.mix) :=
  (contDiff_fst.sub (T.smooth_integral.comp contDiff_fst)).add (T.smooth_integral.comp contDiff_snd)

lemma mix_nonnegative {l r} (h : 0 ≤ l) (k : 0 ≤ r) : 0 ≤ T.mix l r := by
 unfold mix; have u := (add_le_add (T.monotone_sub_integral h) (T.monotone_integral k)); change _ -_ + _ ≤ _ at u; simpa only [ψ, intervalIntegral.integral_same, sub_zero, zero_add] using u

lemma mix_lo {l r} (lh : l ≤ T.threshold) (h : 0 ≤ l) (rh : r ≤ T.threshold) (k : 0 ≤ r) :
    T.mix l r = l := by
  unfold mix; rw [integral_zero _ lh h, integral_zero _ rh k]; ring

lemma mix_hi {l r} (lh : 1 ≤ l) (rh : 1 ≤ r) : T.mix l r = r := by
  unfold mix; rw [integral_affine _ lh, integral_affine _ rh]; ring

lemma mix_deriv_pos {l r : ℝ→ℝ} {x u v : ℝ} (L : HasDerivAt l u x) (R : HasDerivAt r v x)
    (h : 0 < u) (k : 0 < v) (z : l x ≤ T.s^2 * r x) :
 ∃ w : ℝ, 0 < w ∧ HasDerivAt (fun t => T.mix (l t) (r t)) w x := by
 refine ⟨_, ?_, (L.sub ((T.hasDerivAt_integral _).comp x L)).add
     ((T.hasDerivAt_integral _).comp x R)⟩
 rw [show u-T.cutoff (l x)*u = (1-T.cutoff (l x))*u by ring]
 by_cases P : 1 ≤ l x
 · have m : T.threshold < r x := by
     apply lt_of_mul_lt_mul_left (a := T.s^2) _ (by positivity)
     rw [show T.s^2*T.threshold = (1/2 : ℝ) from by dsimp [threshold]; field_simp [T.positive.ne']]; linarith
   exact add_pos_of_nonneg_of_pos
     (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) h.le)
     (mul_pos (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr m) T.one_sub_threshold_pos)) k)
 exact add_pos_of_pos_of_nonneg
   (mul_pos (sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one ((div_lt_one T.one_sub_threshold_pos).2 (sub_lt_sub_right (lt_of_not_ge P) _)))) h)
   (mul_nonneg (Real.smoothTransition.nonneg _) k.le)

end WidthControl

end

end OAI.Geometry.Manifold.Gluing.OctantHeights

namespace OAI.Geometry.Manifold.Gluing.OctantHeights

open Function Set Filter _root_.Topology TopologicalSpace Prod _root_.Manifold
open scoped ContDiff NNReal
noncomputable section

open Rounding

lemma left_nonneg (x : Octant) : 0 ≤ leftHeight x := ((roundLeft x).2.2).2

lemma right_nonneg (x : Octant) : 0 ≤ rightHeight x := ((roundRight x).2.2).2

def valTriple (x : Octant) : Triple := (x.1, x.2.1, x.2.2)

def project : Triple → Octant := Prod.map Real.toNNReal (Prod.map Real.toNNReal Real.toNNReal)

lemma project_valTriple x : project (valTriple x) = x := by
 change (Real.toNNReal _, Real.toNNReal _, Real.toNNReal _) = _; simp

private lemma val_toNNReal (x : ℝ) (h : 0 < x) : (↑(Real.toNNReal x) : ℝ) = x :=
  Real.coe_toNNReal _ h.le

lemma valTriple_project {x : Triple} (h : Positive x) : valTriple (project x) = x :=
  Prod.ext (val_toNNReal _ h.1) (Prod.ext (val_toNNReal _ h.2.1) (val_toNNReal _ h.2.2))

lemma isEmbedding_valTriple : IsEmbedding valTriple := by
 exact NNReal.isEmbedding_coe.prodMap (NNReal.isEmbedding_coe.prodMap NNReal.isEmbedding_coe)

lemma valTriple_injective : Injective valTriple := HasLeftInverse.injective ⟨_, project_valTriple⟩

lemma isOpen_positive : IsOpen {x | Positive x} :=
 ((isOpen_lt continuous_const continuous_fst).inter
     ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
       (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))))

lemma left_pos_iff {x : Octant} : 0 < leftHeight x ↔ Positive (valTriple x) := by
 change 0 < (roundLeft x).2.2.val ↔ _; rw [roundLeft_apply]; change 0 < (roundQuadrant ..).2 ↔ _
 rw [roundQuadrant_pos_iff, roundQuadrant_pos_iff]; exact and_assoc

lemma right_pos_iff {x : Octant} : 0 < rightHeight x ↔ Positive (valTriple x) := by
 change 0 < (roundRight x).2.2.val ↔ _; rw [roundRight_apply]; change 0 < (roundQuadrant ..).2 ↔ _
 rw [roundQuadrant_pos_iff, roundQuadrant_pos_iff]; rfl

lemma min_pos_iff {x : Octant} : 0 < minCoord x ↔ Positive (valTriple x) := by
 dsimp [minCoord, Positive]; simp [valTriple]

lemma left_valTriple {x : Octant} (h : Positive (valTriple x)) :
    leftReal (valTriple x) = leftHeight x := by
 unfold leftHeight; rw [roundLeft_apply]; change height (height (x.1 : ℝ) x.2.1) (x.2.2) = _
 rw [height_eq_snd _ _ h.1 h.2.1, height_eq_snd _ _ ((roundQuadrant_pos_iff (x.1, x.2.1)).2
       ⟨h.1, h.2.1⟩) h.2.2]

lemma right_valTriple {x : Octant} (h : Positive (valTriple x)) :
    rightReal (valTriple x) = rightHeight x := by
 unfold rightHeight; rw [roundRight_apply]; change height (x.1 : ℝ) (height x.2.1 x.2.2) = _
 rw [height_eq_snd _ _ h.2.1 h.2.2, height_eq_snd _ _ h.1 ((roundQuadrant_pos_iff _).2
       ⟨h.2.1, h.2.2⟩)]

private lemma smooth_height {x : ℝ × ℝ} (h : 0 < x.1) (j : 0 < x.2) :
    ContDiffAt ℝ ∞ (Function.uncurry height) x :=
 contDiffAt_snd.comp x (polarMap_smooth x h j)

private lemma height_pos {x y : ℝ} (h : 0 < x) (j : 0 < y) : 0 < height x y :=
  (polarMap_spec h j).vpos

lemma smooth_left {x : Triple} (h : Positive x) : ContDiffAt ℝ ∞ leftReal x := by
 change ContDiffAt ℝ ∞ (Function.uncurry height ∘ (fun p : Triple => (height p.1 p.2.1, p.2.2))) x
 exact (smooth_height (x := (height (x.1) x.2.1, x.2.2)) (height_pos h.1 h.2.1) h.2.2).comp x
   (((smooth_height (x := (x.1, x.2.1)) h.1 h.2.1).comp x (contDiffAt_fst.prodMk
         (contDiffAt_fst.comp x contDiffAt_snd))).prodMk (contDiffAt_snd.comp x contDiffAt_snd))

lemma smooth_right {x : Triple} (h : Positive x) : ContDiffAt ℝ ∞ rightReal x := by
 change ContDiffAt ℝ ∞ (Function.uncurry height ∘ (fun p : Triple => (p.1, height p.2.1 p.2.2))) x
 exact (smooth_height (x := (x.1, height x.2.1 x.2.2)) h.1 (height_pos h.2.1 h.2.2)).comp x
   (contDiffAt_fst.prodMk ((smooth_height h.2.1 h.2.2).comp x contDiffAt_snd))

structure HeightFunction where
 height : Octant→ℝ≥0
 cont : Continuous height
 realHeight : Triple→ℝ
 zero (x) : height x = 0 ↔ ¬ Positive (valTriple x)
 realHeight_eq {x} : Positive (valTriple x) → realHeight (valTriple x) = height x
 slope : PositiveDiagDeriv realHeight
 smooth {x} (h : Positive x) : ContDiffAt ℝ ∞ realHeight x
 unbounded (A : ℝ) : ∃b : ℝ, ∀x, b ≤ minCoord x → A ≤ height x

namespace WidthControl
variable (T : WidthControl) (V : IncreasingHeights)

def right : HeightFunction where
 height x := (roundRight x).2.2
 cont := continuous_snd.comp (continuous_snd.comp roundRight.continuous)
 realHeight := rightReal
 zero x := by
   have h : 0 < ((roundRight x).2.2) ↔ Positive (valTriple x) := right_pos_iff ; refine ⟨fun e p => (h.mpr p).ne' e, fun e => le_antisymm (le_of_not_gt (fun p => e (h.mp p))) zero_le⟩
 realHeight_eq h := right_valTriple h
 slope := V.right
 smooth h := smooth_right h
 unbounded y := ⟨T.s*y, fun x k => by
   apply le_of_mul_le_mul_left _ T.positive
   exact k.trans (T.right_lower x)⟩

def mixedHeight (x : Octant) : ℝ≥0 :=
  ⟨T.mix (leftHeight x) (rightHeight x), T.mix_nonnegative (left_nonneg _) (right_nonneg _)⟩

def mixedReal (x : Triple) : ℝ := T.mix (leftReal x) (rightReal x)

include V in
lemma increasing_mixed : PositiveDiagDeriv T.mixedReal := by
 intro x h
 obtain ⟨p, m, k⟩ := V.left _ h; obtain ⟨q, d, g⟩ := V.right _ h
 have ν : leftReal x ≤ T.s^2*rightReal x := by
   rw [← valTriple_project h, left_valTriple (by rwa [valTriple_project h]), right_valTriple (by rwa [valTriple_project h])];
   calc
     _ ≤ _ := T.left_upper (project x)
     _ ≤ T.s * (T.s * rightHeight (project x)) := mul_le_mul_of_nonneg_left (T.right_lower _) T.positive.le
     _ = _ := by ring
 have L : x + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = x := add_zero x
 exact T.mix_deriv_pos k g m d (by simpa only [L] using ν)

lemma mixedHeight_eq_zero (x : Octant) : T.mixedHeight x = 0 ↔ ¬ Positive (valTriple x) := by
 rcases em (Positive (valTriple x)) with h|h
 · have H := left_pos_iff.mpr h; have K := right_pos_iff.mpr h
   have a := T.monotone_sub_integral (min_le_left (leftHeight x) T.threshold : min (leftHeight x) T.threshold ≤ leftHeight x); have b := T.monotone_integral K.le
   have c : 0 < min (leftHeight x) T.threshold := by positivity [T.threshold_pos]
   change min (leftHeight x) T.threshold - _ ≤ leftHeight x- T.ψ (leftHeight x) at a
   rw [T.integral_zero (min_le_right ..) c.le, sub_zero] at a
   refine iff_of_false ?_ (fun y => y h)
   apply ne_of_gt (lt_of_lt_of_le (α := ℝ≥0) ?_ le_rfl)
   change 0 < leftHeight x - _ + _
   exact add_pos_of_pos_of_nonneg (c.trans_le a) (by simpa [ψ] using b)
 have k := right_nonneg x
 have j := left_nonneg x
 rw [iff_true_intro h, iff_true]
 apply NNReal.eq
 change T.mix (leftHeight x) (rightHeight x) = 0
 rw [le_antisymm (le_of_not_gt (fun t => h (right_pos_iff.mp t))) k,
      le_antisymm (le_of_not_gt (fun t => h (left_pos_iff.mp t))) j, T.mix_lo] <;> positivity [T.threshold_pos]

private lemma heights_match {x} (h : Positive (valTriple x)) :
    T.mixedReal (valTriple x) = T.mixedHeight x := by
  unfold mixedReal; rw [left_valTriple h, right_valTriple h]; rfl

lemma both_hi {y : ℝ} (_h : 1 ≤ y) (x : Octant) (m : T.s*y ≤ minCoord x) :
    y ≤ leftHeight x ∧ y ≤ rightHeight x := by
 constructor
 · exact le_of_mul_le_mul_left (m.trans (T.left_lower x)) T.positive
 exact le_of_mul_le_mul_left (m.trans (T.right_lower x)) T.positive

def mixedFunction : HeightFunction where
 height := T.mixedHeight
 cont := by
   refine Continuous.subtype_mk ?_ _
   exact T.smooth_mix.continuous.comp (continuous_leftHeight.prodMk continuous_rightHeight)
 realHeight := T.mixedReal
 slope := T.increasing_mixed V
 zero := T.mixedHeight_eq_zero
 realHeight_eq := T.heights_match
 smooth {x} h := by
   change ContDiffAt ℝ ∞ (Function.uncurry T.mix ∘ fun v => (leftReal v, rightReal v)) x
   exact T.smooth_mix.contDiffAt.comp x ((smooth_left h).prodMk (smooth_right h))
 unbounded u := by
   let a := max u 1
   refine ⟨T.s*a, fun x h => ?_⟩
   have p : 1 ≤ a := le_max_right ..
   obtain ⟨k, d⟩ := T.both_hi p x h
   change u ≤ T.mix _ _
   rw [T.mix_hi (p.trans k) (p.trans d)]
   exact (le_max_left u 1).trans d

end WidthControl

end

end OAI.Geometry.Manifold.Gluing.OctantHeights

/-! ## Along-ray continuous adjustment of two bends -/

namespace OAI.Geometry.Manifold.Gluing.OctantHeights

open Function Set Filter _root_.Topology TopologicalSpace Prod _root_.Manifold
open scoped ContDiff NNReal
noncomputable section

open Rounding

abbrev Plane := ℝ × ℝ

abbrev DiagonalCoords := Plane × ℝ≥0

def differences (x : Octant) : Plane := ((x.1 : ℝ)-(x.2.2 : ℝ), (x.2.1 : ℝ)-(x.2.2 : ℝ))

lemma continuous_differences : Continuous differences := by unfold differences; fun_prop

@[fun_prop] lemma continuous_min : Continuous minCoord := by unfold minCoord; fun_prop

private lemma min_nonneg (x : Octant) : 0 ≤ minCoord x :=
  le_min x.1.property (le_min x.2.1.property x.2.2.property)

private def toDiagonal (x : Octant) : DiagonalCoords := (differences x, ⟨minCoord x, min_nonneg x⟩)

private lemma continuous_toDiagonal : Continuous toDiagonal :=
  continuous_differences.prodMk (continuous_min.subtype_mk _)

def offset (x : Plane) : ℝ := min x.1 (min x.2 0)

@[fun_prop] lemma continuous_offset : Continuous offset := by unfold offset; fun_prop

private lemma offset_le_fst (x : Plane) : offset x ≤ x.1 := min_le_left ..

private lemma offset_le_snd (x : Plane) : offset x ≤ x.2 := (min_le_right ..).trans (min_le_left ..)

private lemma offset_nonpos (x : Plane) : offset x ≤ 0 := (min_le_right ..).trans (min_le_right ..)

def fromDiagonalReal (x : DiagonalCoords) : Triple :=
  (x.1.1-offset x.1+ x.2, x.1.2-offset x.1+ x.2, x.2-offset x.1)

lemma continuous_fromDiagonalReal : Continuous fromDiagonalReal := by
  unfold fromDiagonalReal; fun_prop

private def fromDiagonal (x : DiagonalCoords) : Octant :=
 (⟨(fromDiagonalReal x).1, by change 0 ≤ x.1.1-offset x.1+x.2; exact add_nonneg (sub_nonneg.mpr (offset_le_fst x.1)) x.2.property⟩,
  ⟨(fromDiagonalReal x).2.1, by change 0 ≤ x.1.2-offset x.1+x.2; exact add_nonneg (sub_nonneg.mpr (offset_le_snd x.1)) x.2.property⟩,
  ⟨(fromDiagonalReal x).2.2,by change 0 ≤ (x.2:ℝ)-offset x.1; exact sub_nonneg.mpr ((offset_nonpos x.1).trans x.2.property)⟩)

lemma val_fromDiagonal (x) : valTriple (fromDiagonal x) = fromDiagonalReal x := rfl

private lemma continuous_fromDiagonal : Continuous fromDiagonal :=
  isEmbedding_valTriple.isInducing.continuous_iff.mpr continuous_fromDiagonalReal

private lemma differences_fromDiagonal (x) : differences (fromDiagonal x) = x.1 :=
  Prod.ext (show x.1.1-offset x.1+ _ - (_-offset x.1) = _ by ring)
    (show x.1.2-offset x.1+_-(_-offset x.1) = _ by ring)

private lemma min_add (a b c s : ℝ) : min a (min b c) + s = min (a+s) (min (b+s) (c+s)) := by
  rw [min_add_add_right, min_add_add_right]

lemma min_fromDiagonal (x) : minCoord (fromDiagonal x) = x.2 := by
 change min (x.1.1-offset x.1+ x.2) (min (x.1.2-offset x.1+ x.2) ((x.2 : ℝ)-offset x.1)) = _

 rw [show (x.2 : ℝ)-offset x.1 = (0-offset x.1)+(x.2 : ℝ) by ring, ← min_add]
 simp only [sub_eq_add_neg]; rw [← min_add]
 erw [add_neg_cancel, zero_add]

private lemma toDiagonal_fromDiagonal (x : DiagonalCoords) : toDiagonal (fromDiagonal x) = x :=
  Prod.ext (differences_fromDiagonal x) (NNReal.eq (min_fromDiagonal x))

lemma toDiagonal_injective : Injective toDiagonal := by
 intro x y e
 have k := congrArg (fun u : DiagonalCoords => u.1.1) e
 have l := congrArg (fun u : DiagonalCoords => u.1.2) e
 have m := congrArg (fun u : DiagonalCoords => (u.2 : ℝ)) e
 change (x.1 : ℝ)-x.2.2 = (y.1 : ℝ)-y.2.2 at k
 change (x.2.1 : ℝ)-x.2.2 = (y.2.1 : ℝ)-y.2.2 at l
 let a : ℝ := (x.2.2 : ℝ)-(y.2.2 : ℝ)
 have r : valTriple x = (valTriple y)+(a, a, a) := Prod.ext (show (x.1 : ℝ) = (y.1 : ℝ)+a from by dsimp[a]; linarith) (Prod.ext
   (show (x.2.1:ℝ)=(y.2.1:ℝ)+a from by dsimp[a]; linarith) (show (x.2.2:ℝ)=(y.2.2:ℝ)+a from by dsimp[a]; ring))
 have z : minCoord x = minCoord y+a := by
   change min (valTriple x).1 (min (valTriple x).2.1 (valTriple x).2.2) = _
   rw [r]; exact (min_add ..).symm
 replace z : a=0 := by linarith [(show minCoord x=minCoord y from m)]
 rw [z] at r
 exact valTriple_injective
   (by rwa [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : Triple) from rfl, add_zero] at r)

def diagonalEquiv : Octant ≃ₜ DiagonalCoords where
 toFun := toDiagonal
 invFun := fromDiagonal
 left_inv _x := toDiagonal_injective (toDiagonal_fromDiagonal _)
 right_inv := toDiagonal_fromDiagonal
 continuous_toFun := continuous_toDiagonal
 continuous_invFun := continuous_fromDiagonal

namespace HeightFunction
variable (C : HeightFunction)

def diagonalHeight (x : DiagonalCoords) : ℝ≥0 := C.height (fromDiagonal x)

lemma continuous_diagonalHeight : Continuous C.diagonalHeight := C.cont.comp continuous_fromDiagonal

lemma diagonalHeight_zero (p : Plane) : C.diagonalHeight (p, 0) = 0 := C.zero _ |>.mpr (by
 rw [← min_pos_iff, min_fromDiagonal]; exact lt_irrefl (0 : ℝ))

private def realDiagonal (p : Plane) (s : ℝ) : ℝ := C.diagonalHeight (p, Real.toNNReal s)

private lemma deriv_pos (p : Plane) {s : ℝ} (h : 0 < s) : 0 < deriv (C.realDiagonal p) s := by
 let y : Octant := fromDiagonal (p, Real.toNNReal s)
 have k : Positive (valTriple y) := min_pos_iff.mp (by dsimp only [y]; rw [min_fromDiagonal]; exact Real.toNNReal_pos.mpr h)
 obtain ⟨w, a, e⟩ := C.slope _ k
 have B (t : ℝ) (ht : 0 < t) :
     valTriple (fromDiagonal (p, Real.toNNReal t)) = valTriple y + (t-s, t-s, t-s) := by
   dsimp only [y]; rw [val_fromDiagonal, val_fromDiagonal]
   ext <;> dsimp[fromDiagonalReal] <;> rw [max_eq_left ht.le, max_eq_left h.le] <;> ring
 have m : HasDerivAt (C.realDiagonal p) w s := by
   have l :=
     HasDerivAt.comp (h := fun x => x-s) s (show HasDerivAt _ w (s-s) from (sub_self s).symm ▸ e)
       ((hasDerivAt_id s).sub_const s)

   rw [mul_one] at l
   refine l.congr_of_eventuallyEq ?_
   filter_upwards [Ioi_mem_nhds h] with x hx
   have q : Positive (valTriple (fromDiagonal (p, Real.toNNReal x))) := min_pos_iff.mp (by rw [min_fromDiagonal]; exact Real.toNNReal_pos.mpr hx)
   exact (C.realHeight_eq q).symm.trans (congrArg C.realHeight (B x hx))
 rw [m.deriv]; exact a

lemma strictMono_height (p : Plane) : StrictMono (fun x : ℝ≥0 => C.diagonalHeight (p, x)) := by
 have S := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
   ((NNReal.continuous_coe.comp (C.continuous_diagonalHeight.comp (continuous_const.prodMk continuous_real_toNNReal)) : Continuous (C.realDiagonal p)).continuousOn)
   (fun x h => C.deriv_pos p (show 0 < x from (show x ∈ Ioi _ by rwa [interior_Ici] at h)))
 intro x y h
 change (C.diagonalHeight _ : ℝ) < _; have G := (S (a := x.val) (b := y.val) x.property y.property h); change ((C.diagonalHeight (p, Real.toNNReal (x : ℝ))) : ℝ) < C.diagonalHeight (p, Real.toNNReal (y : ℝ)) at G; rwa [Real.toNNReal_coe, Real.toNNReal_coe] at G

lemma height_surjective (p : Plane) : Surjective (fun x : ℝ≥0 => C.diagonalHeight (p, x)) := by
 intro x
 obtain ⟨b, B⟩ := C.unbounded x
 let t := Real.toNNReal b
 refine intermediate_value_univ 0 t (C.continuous_diagonalHeight.comp
     (continuous_const.prodMk continuous_id)) ?_
 exact ⟨by change C.diagonalHeight (p, 0) ≤ x; rw [C.diagonalHeight_zero]; exact zero_le, B _ (by rw [min_fromDiagonal]; exact Real.le_coe_toNNReal b)⟩

def reparam (x : DiagonalCoords) : DiagonalCoords := (x.1, C.diagonalHeight x)

lemma continuous_reparam : Continuous C.reparam := continuous_fst.prodMk C.continuous_diagonalHeight

lemma reparam_bijective : Bijective C.reparam := by
 constructor
 · rintro ⟨p, x⟩ ⟨q, y⟩ e
   obtain rfl := (Prod.mk.inj (show (p, C.diagonalHeight _) = (q, C.diagonalHeight _) from e)).1
   exact Prod.ext rfl ((C.strictMono_height p).injective (congrArg Prod.snd e))
 rintro ⟨p, x⟩; obtain ⟨u, h⟩ := C.height_surjective p x; exact ⟨(p, u), Prod.ext rfl h⟩

lemma isProperMap_reparam : IsProperMap C.reparam := by
 apply isProperMap_iff_isCompact_preimage.mpr
 refine ⟨C.continuous_reparam, fun s hs => ?_⟩
 obtain ⟨u, h⟩ := (hs.image continuous_snd).bddAbove
 obtain ⟨m, d⟩ := C.unbounded (u+1 : ℝ)
 exact ((hs.image continuous_fst).prod (isCompact_Icc (a := (0 : ℝ≥0))
       (b := Real.toNNReal m))).of_isClosed_subset (hs.isClosed.preimage C.continuous_reparam) (by
   rintro ⟨p, x⟩ e; refine ⟨⟨C.reparam (p, x), e, rfl⟩, zero_le, ?_⟩
   by_contra! l
   have k := d (fromDiagonal (p, x)) (by rw [min_fromDiagonal]; exact (Real.le_coe_toNNReal m).trans (show (Real.toNNReal m : ℝ) ≤ x from l.le))
   change (u : ℝ)+1 ≤ C.diagonalHeight (p, x) at k
   exact (not_le.mpr (by simp)) ((le_trans k (show (C.diagonalHeight (p, x) : ℝ) ≤
           u from h (mem_image_of_mem Prod.snd (show C.reparam (p, x) ∈ s from e)))))
 )

def heightEquiv : Octant≃ₜDiagonalCoords :=
  diagonalEquiv.trans ((Equiv.ofBijective _ C.reparam_bijective).toHomeomorphOfContinuousClosed
      C.continuous_reparam C.isProperMap_reparam.isClosedMap)

lemma heightEquiv_apply (x) : C.heightEquiv x = (differences x, C.height x) :=
  Prod.ext rfl (congrArg C.height (diagonalEquiv.symm_apply_apply x))

lemma heightEquiv_pos_iff (x) : 0 < (C.heightEquiv x).2 ↔ Positive (valTriple x) := by
  rw [C.heightEquiv_apply]; change 0 < C.height x ↔ _; rw [pos_iff_ne_zero, ne_eq, C.zero, not_not]

end HeightFunction

end

end OAI.Geometry.Manifold.Gluing.OctantHeights

namespace OAI.Geometry.Manifold.Gluing.OctantHeights

open Function Set _root_.Topology TopologicalSpace _root_.Manifold Prod Filter
open scoped ContDiff NNReal
noncomputable section

open Rounding

abbrev octantAtlas := rayAtlas.prod (rayAtlas.prod rayAtlas)

abbrev halfSpaceAtlas := realLine.prod (realLine.prod rayAtlas)

abbrev OpenOctant := (positiveRay × positiveRay × positiveRay : Type)

abbrev OpenHalfSpace := (ℝ × ℝ × positiveRay : Type)

abbrev includeHalfSpace (u : OpenHalfSpace) : DiagonalCoords :=
  ((u.1, u.2.1), ⟨u.2.2.val, u.2.2.property.le⟩)

lemma positive_includeInterior (x : OpenOctant) : Positive (valTriple (includeInterior x)) :=
  ⟨x.1.property, x.2.1.property, x.2.2.property⟩

lemma includeHalfSpace_injective : Injective includeHalfSpace := by
  rintro ⟨x, y, u⟩ ⟨r, s, v⟩ e; exact Prod.ext (congrArg (fun z : DiagonalCoords => z.1.1) e) (Prod.ext (congrArg (fun z : DiagonalCoords => z.1.2) e) (Subtype.ext (congrArg (fun z : DiagonalCoords => (z.2 : ℝ)) e)))

lemma mem_range_includeInterior (x : Octant) (h : Positive (valTriple x)) :
    x ∈ range includeInterior :=
  ⟨(⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2⟩), rfl⟩

lemma includeInterior_injective : Injective includeInterior := by
 rintro ⟨x, y, z⟩ ⟨u, v, w⟩ e
 exact Prod.ext (Subtype.ext (congrArg (Prod.fst ∘ valTriple) e))
   (Prod.ext (Subtype.ext (congrArg (fun x => (valTriple x).2.1) e))
     (Subtype.ext (congrArg (fun x => (valTriple x).2.2) e)))

namespace HeightFunction
variable (C : HeightFunction)
-- Diagonal affine map `ℝ^3 → ℝ^3`.
abbrev replaceHeight (x : Triple) (i : Triple) := (x.1-x.2.2, x.2.1-x.2.2, i.1)

def realCoords (x : Triple) := replaceHeight x ((C.realHeight x), 0, 0)

private lemma smooth_realCoords (x) (h : Positive x) : ContDiffAt ℝ ∞ C.realCoords x :=
 (contDiffAt_fst.sub (contDiffAt_snd.comp x contDiffAt_snd)).prodMk
   (((contDiffAt_fst.comp x contDiffAt_snd).sub (contDiffAt_snd.comp x contDiffAt_snd)).prodMk
       (C.smooth h))

private def diagonalMap : ℝ →L[ℝ] Triple :=
  ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ ℝ) ( (ContinuousLinearMap.id ℝ ℝ).prod
      (ContinuousLinearMap.id ℝ ℝ))

private lemma fderiv_diag_pos (x) (h : Positive x) : 0 < (fderiv ℝ C.realHeight x (1, 1, 1)) := by
 obtain ⟨p, v, l⟩ := C.slope x h
 have T :=
   ((C.smooth h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
   ((diagonalMap.hasFDerivAt.hasDerivAt).const_add x) (show x = x + diagonalMap 0 from by simp)
 have e := l.unique T
 change p = fderiv ℝ C.realHeight x (1, 1, 1) at e
 rw [← e]
 exact v

private abbrev Endomorphism := Triple →L[ℝ] Triple

private lemma fderiv_bijective (x : Triple) (h : Positive x) :
    Function.Bijective (fderiv ℝ C.realCoords x) := by
 -- Compute formula derivative then kernel.
 let D := fderiv ℝ C.realHeight x
 have v (t : Triple) : fderiv ℝ C.realCoords x t = (t.1-t.2.2, t.2.1-t.2.2, D t) := by
   erw [(((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub ((hasFDerivAt_snd (p := x.2)).comp x
           (hasFDerivAt_snd (p := x)))).prodMk
         (((((hasFDerivAt_fst (p := x.2)).comp x (hasFDerivAt_snd (p := x))).sub
           ((hasFDerivAt_snd (p := x.2)).comp x (hasFDerivAt_snd (p := x)))).prodMk
           ((C.smooth h).differentiableAt (by simp)).hasFDerivAt))).fderiv]
   rfl
 have H : Injective (fderiv ℝ C.realCoords x) := by
   intro y z e
   rw [← sub_eq_zero]
   replace e := show fderiv ℝ C.realCoords x (y-z) = 0 from map_sub .. |>.trans (sub_eq_zero.mpr e)
   generalize hb : y-z = b at *
   obtain ⟨t, u, s⟩ := b
   rw [v] at e
   have st : t = s := sub_eq_zero.mp (congrArg Prod.fst e)
   subst t
   have uu : u = s := sub_eq_zero.mp (congrArg (Prod.fst ∘ Prod.snd) e)
   subst u
   have p : D (s, s, s) = 0 := congrArg (Prod.snd ∘ Prod.snd) e
   rw [show (s, s, s) = s • ((1, 1, 1) : Triple) from by simp] at p
   obtain rfl : s = 0 :=
     (mul_eq_zero.mp ((map_smul D s ((1, 1, 1) : Triple)).symm.trans p)).resolve_right
       (fderiv_diag_pos C _ h).ne'
   rfl
 exact ⟨H, LinearMap.surjective_of_injective (f := (fderiv ℝ C.realCoords x).toLinearMap) H⟩

private abbrev tripleAtlas : SmoothStructure Triple 3 :=
  SmoothStructure.self Triple (by simp [Triple, Module.finrank_prod])

private lemma realCoords_local (x : Triple) (h : Positive x) :
    tripleAtlas.LocalDiffeoAt tripleAtlas C.realCoords x := by
 let D (x : Triple) (h : Positive x) : Triple ≃L[ℝ] Triple :=
   (LinearEquiv.ofBijective (fderiv ℝ C.realCoords x).toLinearMap
       (C.fderiv_bijective x h)).toContinuousLinearEquiv
 have de (x : Triple) (h : Positive x) : HasFDerivAt C.realCoords (D x h : Endomorphism) x :=
   ((C.smooth_realCoords x h).differentiableAt (by simp)).hasFDerivAt
 let Ω := (C.smooth_realCoords x h).toOpenPartialHomeomorph _ (de x h) (by simp)
 have e : x∈Ω.source := ContDiffAt.mem_toOpenPartialHomeomorph_source ..
 let V := Ω.restrOpen {x| Positive x} isOpen_positive
 have k {z} (hz : z ∈ V.source) : Positive z := hz.2
 have u : ContDiffOn ℝ ∞ V V.source := fun z hz => (C.smooth_realCoords z (k hz)).contDiffWithinAt
 have v : ContDiffOn ℝ ∞ V.symm V.target := fun z hz =>
   (V.contDiffAt_symm hz (de _ (k (V.map_target hz))) (C.smooth_realCoords _ (k (V.map_target hz)))).contDiffWithinAt
 exact ⟨{__ := V, contMDiffOn_toFun := u.contMDiffOn, contMDiffOn_invFun := v.contMDiffOn}, ⟨e, h⟩, fun _ _ => rfl⟩

private lemma triple_id_local :
    (realLine.prod (realLine.prod realLine)).LocalDiffeo tripleAtlas id := by

 let E : (realLine.prod (realLine.prod realLine)).Diffeo tripleAtlas := {
   toEquiv := Equiv.refl _
   contMDiff_toFun := by
     change ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, Triple) ∞ (fun x : Triple => x)
     apply (contMDiff_prod_module_iff _).2
     refine ⟨contMDiff_fst, ?_⟩
     apply (contMDiff_prod_module_iff _).2

     exact ⟨contMDiff_fst.comp contMDiff_snd, contMDiff_snd.comp contMDiff_snd⟩
   contMDiff_invFun := by
     change ContMDiff 𝓘(ℝ, Triple) ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) ∞ (fun x : Triple => x)
     refine ContMDiff.prodMk ?_ (ContMDiff.prodMk ?_ ?_)
     exacts [ContDiff.contMDiff contDiff_fst, ContDiff.contMDiff (contDiff_fst.comp contDiff_snd), ContDiff.contMDiff (contDiff_snd.comp contDiff_snd)]
 }
 exact E.isLocalDiffeomorph

abbrev innerVal (x : OpenOctant) : Triple := (x.1.val, x.2.1.val, x.2.2.val)

lemma innerVal_local : octantAtlas.LocalDiffeo tripleAtlas innerVal :=
 SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
     (SmoothStructure.localDiffeoAt_inclusion positiveRay) (SmoothStructure.LocalDiffeo.prod
       (SmoothStructure.localDiffeoAt_inclusion positiveRay)
       (SmoothStructure.localDiffeoAt_inclusion positiveRay))) triple_id_local

lemma halfSpaceVal_local :
    halfSpaceAtlas.LocalDiffeo tripleAtlas (fun x : OpenHalfSpace => (x.1, x.2.1, x.2.2.val)) :=
 SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod realLine.id_local
     (SmoothStructure.LocalDiffeo.prod realLine.id_local
       (SmoothStructure.localDiffeoAt_inclusion positiveRay))) triple_id_local

def innerCoords (x : OpenOctant) : OpenHalfSpace :=
 ((C.heightEquiv (includeInterior x)).1.1, (C.heightEquiv (includeInterior x)).1.2,
   ⟨(C.heightEquiv (includeInterior x)).2, (C.heightEquiv_pos_iff (includeInterior x)).2 (positive_includeInterior _)⟩)

lemma map_innerCoords (x) :
    includeHalfSpace (C.innerCoords x) = C.heightEquiv (includeInterior x) := rfl

lemma val_innerCoords (x) :
    (fun y : OpenHalfSpace => (y.1, y.2.1, y.2.2.val)) (C.innerCoords x) =
      C.realCoords (valTriple (includeInterior x)) := by
 refine Prod.ext (congrArg (fun y : DiagonalCoords => y.1.1) (C.heightEquiv_apply
       (includeInterior x))) ?_
 refine Prod.ext (congrArg (fun y : DiagonalCoords => y.1.2) (C.heightEquiv_apply
       (includeInterior x))) ?_
 change ((C.heightEquiv (includeInterior x)).2 : ℝ) = _
 rw [C.heightEquiv_apply]; exact (C.realHeight_eq (positive_includeInterior x)).symm

def innerDiffeo : octantAtlas.Diffeo halfSpaceAtlas := by
 refine IsLocalDiffeomorph.diffeomorphOfBijective (f := C.innerCoords) ?_ ⟨?_, ?_⟩
 · intro x
   refine SmoothStructure.cancel_left (A := octantAtlas) (halfSpaceVal_local (C.innerCoords x))
     (f := C.innerCoords) ?_ ?_
   · intro u v h; exact Prod.ext (congrArg (fun u : Triple => u.1) h)
       (Prod.ext (congrArg (fun u : Triple => u.2.1) h) (Subtype.ext (congrArg (fun u : Triple => u.2.2) h)))
   erw [show (fun y : OpenHalfSpace => (y.1, y.2.1, y.2.2.val)) ∘ C.innerCoords =
       _ from (funext (C.val_innerCoords) : _ = C.realCoords ∘ innerVal)]
   exact SmoothStructure.LocalDiffeoAt.comp (innerVal_local x) (C.realCoords_local
       (valTriple (includeInterior x)) (positive_includeInterior x))
 · intro x y h
   exact includeInterior_injective (C.heightEquiv.injective ((C.map_innerCoords x).symm.trans
         ((congrArg includeHalfSpace h).trans (C.map_innerCoords y))))
 intro x
 obtain ⟨y, e⟩ := C.heightEquiv.surjective (includeHalfSpace x)
 obtain ⟨x', rfl⟩ :=
   mem_range_includeInterior y ((C.heightEquiv_pos_iff y).1 (e.symm ▸ x.2.2.property))
 exact ⟨x', includeHalfSpace_injective ((C.map_innerCoords x').trans e)⟩

end HeightFunction

end

end OAI.Geometry.Manifold.Gluing.OctantHeights

namespace OAI.Geometry.Manifold.Gluing.OctantHeights

open Function Set _root_.Topology TopologicalSpace _root_.Manifold Prod Filter Homeomorph
open scoped ContDiff NNReal
noncomputable section

open Rounding
namespace WidthControl
variable (T : WidthControl) (G : IncreasingHeights)

def correction := (T.mixedFunction G).heightEquiv.trans (T.right G).heightEquiv.symm

def innerCorrection : octantAtlas.Diffeo octantAtlas :=
  (T.mixedFunction G).innerDiffeo.trans (T.right G).innerDiffeo.symm

lemma map_innerCorrection (x) :
    T.correction G (includeInterior x) = includeInterior (T.innerCorrection G x) := by
 apply (T.right G).heightEquiv.injective
 rw [show (T.right G).heightEquiv (T.correction G _) =
     _ from (T.right G).heightEquiv.apply_symm_apply _]
 change (T.mixedFunction G).heightEquiv _ = _
 rw [← HeightFunction.map_innerCoords, ←HeightFunction.map_innerCoords]
 exact congrArg includeHalfSpace ((T.right G).innerDiffeo.apply_symm_apply _).symm

private lemma correction_fixed (x : Octant) (h : T.mixedHeight x = (roundRight x).2.2) :
    T.correction G x = x := by
 apply (T.right G).heightEquiv.injective
 change (T.right G).heightEquiv ((T.right G).heightEquiv.symm _) = _ ; rw [(T.right G).heightEquiv.apply_symm_apply]
 exact ((T.mixedFunction G).heightEquiv_apply x).trans
   ((Prod.ext rfl h : (differences x, T.mixedHeight x) = (differences x,
         (T.right G).height x)).trans ((T.right G).heightEquiv_apply x).symm)

def σ : ℝ≥0 := ⟨T.threshold / T.s^2, by positivity [T.threshold_pos, T.positive]⟩

theorem radius_pos : 0 < T.σ := by
  change 0 < T.threshold / T.s^2; positivity [T.threshold_pos, T.positive]

private theorem radius_le_threshold : (T.σ : ℝ) ≤ T.threshold := by
 change T.threshold /_ ≤ _
 apply div_le_self T.threshold_pos.le
 nlinarith [T.one_lt]

theorem right_corrected (x : Octant) : (roundRight (T.correction G x)).2.2 = T.mixedHeight x := by
 change (T.right G).height (T.correction G x) = _
 exact congrArg Prod.snd (((T.right G).heightEquiv_apply (T.correction G x)).symm.trans
     (((T.right G).heightEquiv.apply_symm_apply _).trans ((T.mixedFunction G).heightEquiv_apply x)))

theorem matches_near (x : Octant) (hx : (roundLeft x).2.2 ≤ T.σ) :
    T.mixedHeight x = (roundLeft x).2.2 := by
 apply NNReal.eq; change T.mix _ _ = _
 have k : leftHeight x ≤ T.σ := by unfold leftHeight; exact_mod_cast hx
 refine T.mix_lo (k.trans T.radius_le_threshold) (left_nonneg _) ?_ (right_nonneg _)
 calc
   rightHeight x ≤ T.s*minCoord x := T.right_upper x
   _ ≤ T.s*(T.s*(T.σ : ℝ)) := ?_
   _ = T.threshold := ?_
 · gcongr; exacts [T.positive.le, (T.left_lower x).trans (mul_le_mul_of_nonneg_left k T.positive.le)]
 change _*(T.s*(T.threshold / T.s^2)) = _
 field_simp [T.positive.ne']

theorem matches_beyond (x : Octant) (hx : T.σ ≤ (roundLeft x).2.2) : T.σ ≤ T.mixedHeight x := by
 have l := T.monotone_sub_integral (show (T.σ : ℝ) ≤ leftHeight x from hx)
 have k := T.monotone_integral (right_nonneg x)
 change _ - _ ≤ leftHeight x-T.ψ (leftHeight x) at l
 rw [T.integral_zero T.radius_le_threshold ((show _ from NNReal.coe_nonneg T.σ) : (0 : ℝ) ≤ T.σ),
     sub_zero] at l
 change (T.σ : ℝ) ≤ leftHeight x-T.ψ (leftHeight x)+ _
 exact l.trans (le_add_of_nonneg_right (by simpa [ψ] using k))

private theorem bounded_support :
    ∃ M : ℝ≥0, ∀x : Octant, M < maxCoord x → T.correction G x = x := by
 obtain ⟨m, w⟩ := T.agree T.s T.positive
 refine ⟨m, fun x hm => ?_⟩
 apply T.correction_fixed G
 apply NNReal.eq
 change T.mix _ _ = rightHeight x
 rcases le_total (minCoord x) T.s with h|h
 · rw [mix, w x h hm.le]; ring
 apply T.mix_hi
 all_goals
   apply le_of_mul_le_mul_left _ T.positive
   rw [mul_one]; first| exact h.trans (T.right_lower x)|exact h.trans (T.left_lower x)

def heightMatch : HeightMatch where
 homeomorph := T.correction G
 ε := T.σ
 positive := T.radius_pos
 matches_near x h := (T.right_corrected G x).trans (T.matches_near x h)
 bounded_support := T.bounded_support G
 fixes_boundary x h := T.correction_fixed G x <| ( ((T.mixedFunction G).zero x).2 (fun k=> (left_pos_iff.mpr k).ne' (by unfold leftHeight; exact_mod_cast h)): T.mixedHeight x=0) |>.trans <| Eq.symm <| ((T.right G).zero x).2 (fun k=> (left_pos_iff.mpr k).ne' (by unfold leftHeight; exact_mod_cast h))
 beyond x h := (T.right_corrected G x).symm ▸ (T.matches_beyond x h)
 lift := T.innerCorrection G
 map_lift x := T.map_innerCorrection G x

end WidthControl

end

end OAI.Geometry.Manifold.Gluing.OctantHeights
