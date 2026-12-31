module

public import Mathlib.Topology.MetricSpace.Contracting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Seed.Formula
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Holo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Weighted contraction

On [d, 4], clip the metric trials k, l in the Volterra formulas to keep them
bounded and k away from zero. We are then dealing with a globally contractive
problem after weighting by exp(B²x) for large fixed B (uniform in energy
laws of bounded charge). On the ray integral, the quadratic lag near the
observation and a compensating kernel factor give the needed decay. Clipping
does not affect holomorphicity where inactive; we will use this for analytic
dependence.

Primary interior upgrade (PRS I.B/C).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Function
open scoped Topology FastInstances FastInstances.Normed

open scoped RealArith
open Sphere Sphere.Shooting

/-! ## Pairs of controlled values -/

/-- Both values bounded by C, difference controlled on scale d. -/
structure PairBound (C d : ℝ) (x y : ℂ) : Prop where
  nn : 0 ≤ d
  left : ‖x‖ ≤ C
  right : ‖y‖ ≤ C
  diff : ‖x-y‖ ≤ C*d

namespace PairBound

variable {C D d : ℝ} {x y u v : ℂ}

lemma nonneg (h : PairBound C d x y) : 0 ≤ C :=
  (norm_nonneg _).trans h.left

lemma mono (h : PairBound C d x y) (hle : C ≤ D) : PairBound D d x y :=
  ⟨h.nn, h.left.trans hle, h.right.trans hle,
    h.diff.trans (mul_le_mul_of_nonneg_right hle h.nn)⟩

lemma same (hd : 0 ≤ d) (hx : ‖x‖ ≤ C) : PairBound C d x x :=
  ⟨hd, hx, hx, by rw [sub_self, norm_zero]; exact mul_nonneg ((norm_nonneg _).trans hx) hd⟩

lemma const (hd : 0 ≤ d) : PairBound ‖x‖ d x x := same hd le_rfl

lemma add (h : PairBound C d x y) (g : PairBound D d u v) :
    PairBound (C+D) d (x+u) (y+v) := by
  refine ⟨h.nn, norm_add_le_of_le h.left g.left, norm_add_le_of_le h.right g.right, ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact norm_add_le_of_le h.diff g.diff

lemma neg (h : PairBound C d x y) : PairBound C d (-x) (-y) := by
  refine ⟨h.nn, (norm_neg _).trans_le h.left, (norm_neg _).trans_le h.right, ?_⟩
  rw [neg_sub_neg, norm_sub_rev]
  exact h.diff

lemma sub (h : PairBound C d x y) (g : PairBound D d u v) :
    PairBound (C+D) d (x-u) (y-v) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma mul (h : PairBound C d x y) (g : PairBound D d u v) :
    PairBound (2*(C*D)) d (x*u) (y*v) := by
  have b : C*D ≤ 2*(C*D) := by rarith [h.nonneg*g.nonneg]
  refine ⟨h.nn, (norm_mul_le_of_le h.left g.left).trans b,
    (norm_mul_le_of_le h.right g.right).trans b, ?_⟩
  rw [show x*u-y*v = (x-y)*u + y*(u-v) by rw [sub_mul, mul_sub]; abel]
  exact (norm_add_le_of_le (norm_mul_le_of_le h.diff g.left)
    (norm_mul_le_of_le h.right g.diff)).trans_eq (by rarith)

lemma sq (h : PairBound C d x y) :
    PairBound (2*(C*C)) d (x^2) (y^2) := by simpa only [pow_two] using h.mul h

lemma exp (h : PairBound C d x y) :
    PairBound (max (Real.exp C) (Real.exp C * C)) d (Complex.exp x) (Complex.exp y) := by
  have b (z : ℂ) (hz : ‖z‖ ≤ C) : ‖Complex.exp z‖ ≤ Real.exp C := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)
  refine ⟨h.nn, le_max_of_le_left (b _ h.left), le_max_of_le_left (b _ h.right), ?_⟩
  have a := (convex_closedBall (0:ℂ) C).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => b z (mem_closedBall_zero_iff.mp hz))
    (mem_closedBall_zero_iff.mpr h.right) (mem_closedBall_zero_iff.mpr h.left)
  refine (a.trans (mul_le_mul_of_nonneg_left h.diff (Real.exp_pos _).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) h.nn

lemma inv (h : PairBound C d x y) {b : ℝ} (hb : 0 < b) (hx : b ≤ ‖x‖) (hy : b ≤ ‖y‖) :
    PairBound (max b⁻¹ (C*b⁻¹*b⁻¹)) d x⁻¹ y⁻¹ := by
  have ax := (norm_inv x).trans_le (inv_anti₀ hb hx)
  have ay := (norm_inv y).trans_le (inv_anti₀ hb hy)
  refine ⟨h.nn, le_max_of_le_left ax, le_max_of_le_left ay, ?_⟩
  rw [inv_sub_inv' (norm_pos_iff.mp (hb.trans_le hx)) (norm_pos_iff.mp (hb.trans_le hy))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) h.nn)
  exact (norm_mul_le_of_le (norm_mul_le_of_le ax ((norm_sub_rev ..).trans_le h.diff))
    ay).trans_eq (by rarith)

open intervalIntegral

private lemma integral_le {f : ℝ → ℂ} (h : ∀ t ∈ unit, ‖f t‖ ≤ C) :
    ‖∫ t in (0:ℝ)..1, f t‖ ≤ C := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one]
  exact fun t ht => h t (Ioc_subset_Icc_self ht)

lemma integral {f g : ℝ → ℂ} (cf : ContinuousOn f unit) (cg : ContinuousOn g unit)
    (h : ∀ t ∈ unit, PairBound C d (f t) (g t)) :
    PairBound C d (∫ t in (0:ℝ)..1, f t) (∫ t in (0:ℝ)..1, g t) := by
  refine ⟨(h _ (left_mem_Icc.mpr zero_le_one)).nn,
    integral_le (fun t ht => (h t ht).left), integral_le (fun t ht => (h t ht).right), ?_⟩
  rw [← intervalIntegral.integral_sub (cf.intervalIntegrable_of_Icc zero_le_one)
    (cg.intervalIntegrable_of_Icc zero_le_one)]
  exact integral_le (fun t ht => (h t ht).diff)

lemma law {m : Law} {f g : ℝ → ℂ} (cf : ContinuousOn f stage) (cg : ContinuousOn g stage)
    (h : ∀ t ∈ stage, PairBound C d (f t) (g t)) (hm : charge m ≤ D) :
    PairBound (D*C) d (testLaw m f) (testLaw m g) := by
  refine mono ?_ (mul_le_mul_of_nonneg_right hm (h _ stage_sqrt).nonneg)
  refine ⟨(h _ stage_sqrt).nn, testLaw_le _ (fun _ ht => (h _ ht).left),
    testLaw_le _ (fun _ ht => (h _ ht).right), ?_⟩
  rw [testLaw_sub m cf cg, mul_assoc]
  exact testLaw_le _ (fun _ ht => (h _ ht).diff)

end PairBound

/-! ## Weight -/

def weight (B x : ℝ) := Real.exp (B^2*x)

def cost (B M x : ℝ) := (weight B x)⁻¹ * M

variable {B M x y : ℝ}

lemma weight_pos : 0 < weight B x := Real.exp_pos _

lemma cost_nn (h : 0 ≤ M) : 0 ≤ cost B M x :=
  mul_nonneg (inv_pos.mpr weight_pos).le h

lemma weight_cost : weight B x * cost B M x = M :=
  mul_inv_cancel_left₀ weight_pos.ne' _

/-- A lag gains one power in the difference estimate, provided the kernel factor
vanishes to half order or better. -/
lemma earn {u : ℝ} (hB : 0 < B) (hM : 0 ≤ M) (h : u^2 ≤ 8*(y-x)) :
    |u| * cost B M y ≤ 4 * (cost B M x / B) := by
  have hs : |u| * B ≤ 4 * Real.exp (B^2 * (y-x)) := by
    rarith [Real.add_one_le_exp (B^2*(y-x)), sq_nonneg (|u| * B-1), sq_abs u * B^2, h*sq_nonneg B]
  have e : Real.exp (B^2*(y-x)) * cost B M y = cost B M x := by
    rw [cost, weight, ← Real.exp_neg, ← mul_assoc, ← Real.exp_add,
      show B^2*(y-x) + -(B^2*y) = -(B^2*x) by rarith, Real.exp_neg]
    rfl
  rw [← mul_div_assoc, le_div_iff₀ hB]
  rarith [hs * cost_nn (B := B) (x := y) hM, e]

lemma PairBound.gain {a u D C : ℝ} {z w : ℂ} (h : PairBound C (cost B M y) z w)
    (hB : 0 < B) (hM : 0 ≤ M) (hlag : u^2 ≤ 8*(y-x)) (hu : |u| ≤ 4)
    (hD : 0 ≤ D) (ha : |a| ≤ D * |u|) :
    PairBound ((D*4)*C) (cost B M x / B) (a*z) (a*w) := by
  have p : ‖(a : ℂ)‖ ≤ D * |u| := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have q := p.trans (mul_le_mul_of_nonneg_left hu hD)
  refine ⟨div_nonneg (cost_nn hM) hB.le, norm_mul_le_of_le q h.left, norm_mul_le_of_le q h.right, ?_⟩
  rw [← mul_sub]
  refine (norm_mul_le_of_le p h.diff).trans ?_
  rarith [earn hB hM hlag * mul_nonneg hD h.nonneg]

/-! ## Clipped trial -/

namespace Clip

def cap (h t : ℝ) := max (min t h) (-10)
def rect (h : ℝ) (z : ℂ) : ℂ := ⟨cap h z.re, cap 1 z.im⟩
def inside (h : ℝ) := {z : ℂ | z.re ∈ Ioo (-10) h ∧ z.im ∈ Ioo (-10) 1}

lemma diff (h : ℝ) (z w : ℂ) : ‖rect h z - rect h w‖ ≤ 2*‖z-w‖ := by
  have p (h t u : ℝ) : |cap h t - cap h u| ≤ |t-u| := by
    simpa [Real.dist_eq, cap] using
      ((LipschitzWith.id.min_const h).max_const (-10)).dist_le_mul t u
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans <| add_le_add
    ((p _ _ _).trans (Complex.abs_re_le_norm (z-w))) ((p _ _ _).trans (Complex.abs_im_le_norm (z-w)))

lemma cont (h : ℝ) : Continuous (rect h) := by
  have l : LipschitzWith 2 (rect h) :=
    LipschitzWith.of_dist_le_mul (fun z w => by simpa [dist_eq_norm] using diff h z w)
  exact l.continuous

lemma open_inside (h : ℝ) : IsOpen (inside h) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

lemma fix {h : ℝ} {z : ℂ} (hz : z ∈ inside h) : rect h z = z := by
  rw [rect, cap, cap, min_eq_left hz.1.2.le, min_eq_left hz.2.2.le,
    max_eq_left hz.1.1.le, max_eq_left hz.2.1.le]

lemma bound {h d : ℝ} {z w : ℂ} (hh : h ≤ 1) (hd : ‖z-w‖ ≤ d) :
    PairBound 20 d (rect h z) (rect h w) := by
  have p (a t : ℝ) (ha : a ≤ 1) : |cap a t| ≤ 10 :=
    abs_le.mpr ⟨le_max_right .., max_le ((min_le_right ..).trans (ha.trans (by rarith))) (by rarith)⟩
  have q (z : ℂ) : ‖rect h z‖ ≤ 20 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans <|
      (add_le_add (p _ _ hh) (p _ _ le_rfl)).trans_eq (by rarith)
  have d0 := (norm_nonneg _).trans hd
  exact ⟨d0, q _, q _, (diff h z w).trans (by rarith [hd, d0])⟩

lemma lower {b : ℝ} (hb : b ≤ 1) (z : ℂ) : b ≤ ‖rect (-b) z‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  refine le_trans ?_ (neg_le_abs _)
  exact le_neg.mpr (max_le (min_le_right ..) (by rarith [hb]))

end Clip

-- Explicit scaling factors to continue trials to all x ≥ d in a way
-- respecting the exterior (x ≥ 4) closed-form vacuum values.

def size (x : ℝ) := √(1 + 2 * max x 4)
def scaleK (x : ℝ) := size x / 3
def scaleL (x : ℝ) := 4 / (1 + size x)

lemma size_pos (x : ℝ) : 0 < size x :=
  Real.sqrt_pos.mpr (by rarith [le_max_right x 4])

lemma cont_size : Continuous size :=
  (continuous_const.add (continuous_const.mul (continuous_id.max continuous_const))).sqrt

lemma cont_scaleK : Continuous scaleK := cont_size.div_const _
lemma cont_scaleL : Continuous scaleL :=
  continuous_const.div (continuous_const.add cont_size) (fun x => (add_pos one_pos (size_pos x)).ne')

lemma scaleK_pos (x : ℝ) : 0 < scaleK x := div_pos (size_pos x) (by rarith)

lemma scale_one (h : x ≤ 4) : scaleK x = 1 ∧ scaleL x = 1 := by
  have : size x = 3 := by
    rw [size, max_eq_right h, show (1:ℝ)+2*4 = 3^2 by rarith, Real.sqrt_sq (by rarith)]
  rw [scaleK, scaleL, this]
  norm_num

structure Frame where
  d : ℝ
  pos : 0 < d
  small : d ≤ 1
  b : ℝ
  bpos : 0 < b
  ble : b ≤ 1

namespace Frame

variable (s : Frame)

abbrev seg := Icc s.d 4
abbrev Path := C(s.seg, Vec)

lemma xp (hx : x ∈ s.seg) : 0 < x := s.pos.trans_le hx.1
lemma le : s.d ≤ 4 := s.small.trans (by rarith)

def pt := projIcc _ _ s.le

def clip (v : Vec) := (Clip.rect (-s.b) v.1, Clip.rect 1 v.2)
def openBox := Clip.inside (-s.b) ×ˢ Clip.inside 1

def raw (B : ℝ) (v : s.Path) (x : s.seg) : Vec :=
  (weight B x)⁻¹ • v x

def trial (B : ℝ) (v : s.Path) (x : ℝ) : Vec :=
  let z := s.clip (s.raw B v (s.pt x))
  (scaleK x * z.1, scaleL x * z.2)

lemma cont_weight (B : ℝ) : Continuous (weight B) :=
  (continuous_const.mul continuous_id).rexp

lemma cont_iweight (B : ℝ) : Continuous (fun x => (weight B x)⁻¹) :=
  (cont_weight _).inv₀ (fun _ => weight_pos.ne')

lemma cont_clip : Continuous s.clip :=
  ((Clip.cont _).comp continuous_fst).prodMk ((Clip.cont _).comp continuous_snd)

lemma clear (v : s.Path) (B : ℝ) : Clear (s.trial B v) := by
  have r : Continuous (s.raw B v) :=
    ((cont_iweight _).comp continuous_subtype_val).smul v.continuous
  have c := s.cont_clip.comp (r.comp (show Continuous s.pt from continuous_projIcc))
  refine ⟨((Complex.continuous_ofReal.comp cont_scaleK).mul c.fst).prodMk
    ((Complex.continuous_ofReal.comp cont_scaleL).mul c.snd), fun x => ?_⟩
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (scaleK_pos x).ne')
    (norm_pos_iff.mp (s.bpos.trans_le (Clip.lower s.ble _)))

lemma trial_seg (v : s.Path) (hx : x ∈ s.seg) :
    s.trial B v x = s.clip (s.raw B v ⟨x, hx⟩) := by
  obtain ⟨ek, el⟩ := scale_one hx.2
  simp [trial, pt, projIcc_of_mem _ hx, ek, el]

lemma raw_diff (v w : s.Path) (x : s.seg) :
    ‖s.raw B v x - s.raw B w x‖ ≤ cost B ‖v-w‖ x := by
  rw [raw, raw, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr weight_pos.le)]
  exact mul_le_mul_of_nonneg_left ((v-w).norm_coe_le_norm x) (inv_nonneg.mpr weight_pos.le)

/-- Comparison on input trials, recording also the k nonvanishing needed
for the Volterra estimates. -/
structure Compared (B M : ℝ) (f g : Trail) : Prop where
  pos : 0 < B
  nn : 0 ≤ M
  cf : Clear f
  cg : Clear g
  k : ∀ x ∈ s.seg, PairBound 20 (cost B M x) (f x).1 (g x).1
  l : ∀ x ∈ s.seg, PairBound 20 (cost B M x) (f x).2 (g x).2
  lower : ∀ x ∈ s.seg, s.b ≤ ‖(f x).1‖ ∧ s.b ≤ ‖(g x).1‖

lemma compared (hB : 0 < B) (v w : s.Path) :
    s.Compared B ‖v-w‖ (s.trial B v) (s.trial B w) := by
  refine ⟨hB, norm_nonneg _, s.clear .., s.clear .., ?_, ?_, ?_⟩
  all_goals intro x hx; rw [s.trial_seg _ hx, s.trial_seg _ hx]
  · exact Clip.bound (by rarith [s.bpos]) ((le_max_left ..).trans (s.raw_diff v w _))
  · exact Clip.bound le_rfl ((le_max_right ..).trans (s.raw_diff v w _))
  · exact ⟨Clip.lower s.ble _, Clip.lower s.ble _⟩

/-! ## Gain through the formulas -/

variable {f g : Trail}

-- Uniform constant doesn't depend on B > 0 or compared trials.
-- In proving such estimates below, we give the bound and have Lean
-- fill in the constant (so swap goals after refining the existential).

def Gains (F : Trail → ℝ → ℂ) :=
  ∃ C, ∀ {B M : ℝ} {f g : Trail} {x : ℝ}, s.Compared B M f g → x ∈ s.seg →
    PairBound C (cost B M x / B) (F f x) (F g x)

lemma Compared.inv {s : Frame} (h : s.Compared B M f g) (hx : x ∈ s.seg) :
    PairBound (max s.b⁻¹ (20*s.b⁻¹*s.b⁻¹)) (cost B M x) (f x).1⁻¹ (g x).1⁻¹ :=
  (h.k x hx).inv s.bpos (h.lower x hx).1 (h.lower x hx).2

lemma Compared.scale_nn {s : Frame} (h : s.Compared B M f g) : 0 ≤ cost B M x / B :=
  div_nonneg (cost_nn h.nn) h.pos.le

lemma bound_x (hx : x ∈ s.seg) : ‖(x : ℂ)‖ ≤ 4 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (s.xp hx).le]
  exact hx.2

lemma primitive_gain {F : Trail → ℝ → ℂ} {b : ℂ}
    (cf : ∀ {f}, Clear f → ContinuousOn (F f) univ)
    (est : ∃ C, ∀ {B M : ℝ} {f g : Trail} {x : ℝ}, s.Compared B M f g → x ∈ s.seg →
      PairBound C (cost B M x) (F f x) (F g x)) :
    s.Gains (fun f => primitive b (F f)) := by
  obtain ⟨C, est⟩ := est
  refine ⟨‖b‖+(2*4)*C, ?_⟩
  intro B M f g x h hx
  refine (PairBound.const h.scale_nn).add (.integral (cont_kernel (cf h.cf)).continuousOn
    (cont_kernel (cf h.cg)).continuousOn (fun t ht => ?_))
  have hp : past x t ∈ s.seg :=
    ⟨past_lower s.le hx.1 ht, by unfold past; rarith [hx.2 * tsq ht]⟩
  have m := mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg t)
  have u : 0 ≤ (4-x)*t := mul_nonneg (sub_nonneg.mpr hx.2) ht.1
  refine (est h hp).gain (u := (4-x)*t) h.pos h.nn ?_ ?_ (by rarith) ?_
  · unfold past
    rarith [m*s.xp hx, m]
  · rw [abs_of_nonneg u]
    rarith [ht.1 * s.xp hx, ht.2]
  · rw [abs_of_nonneg u]
    exact abs_le.mpr ⟨by rarith, by rarith [u]⟩

lemma combo_gain : s.Gains combo := by
  refine s.primitive_gain (fun h => h.hol.dh.row top_mem) ?_
  refine' ⟨_, _⟩; swap
  intro B M f g x h hx
  have l := h.l x hx
  have G := ((PairBound.const (x := 2) l.nn).mul l).mul ((PairBound.const (x := 1) l.nn).add
    ((PairBound.same l.nn (s.bound_x hx)).mul l))
  exact ((PairBound.const l.nn).sub ((PairBound.const l.nn).mul G)).mul (h.inv hx)

lemma radius_gain : s.Gains radius := by
  refine s.primitive_gain (fun h => h.hol.dr.row top_mem) ?_
  refine' ⟨_, _⟩; swap
  intro B M f g x h hx
  exact (h.l x hx).neg.mul (h.inv hx)

/-- Quantities needed along both branch tests, including the zero speed used
below the trigger. -/
lemma ray_bounds {e t : ℝ} (hx : x ∈ s.seg) (he : e ∈ stage) (j : Bool) (ht : t ∈ unit) :
    let u := speed j x e
    rayX x u t ∈ s.seg ∧ (u*t)^2 ≤ 8*(rayX x u t - x) ∧ |u*t| ≤ 4 ∧
      |coeff e u t| ≤ (4/s.d) * |u*t| := by
  rcases le_total (e^2) (2*x) with h|h
  · rw [speed_zero j h]
    simpa [rayX, coeff] using hx
  let u := speed j x e
  have a : u^2 = e^2 - 2*x := speed_sq j h
  have b : e^2 ≤ 4 := (pow_le_pow_left₀ (stage_pos he).le he.2 2).trans_eq (by rarith)
  have c : s.d ≤ 2*(e+u) := by
    rarith [hx.1, a, sq_nonneg (e+u), he.2*(speed_live j (s.xp hx) (stage_pos he)).2]
  refine ⟨⟨hx.1.trans (rayX_ge ht), ?_⟩, ?_, ?_, ?_⟩
  · unfold rayX
    rarith [a, b, sq_nonneg (u*(1-t^2))]
  · rarith [rayX_gain (x := x) (u := u) ht, sq_nonneg (u*t)]
  · have hu : |u| ≤ 2 :=
      le_of_sq_le_sq (by rw [sq_abs]; rarith [a, b, s.xp hx]) (by rarith)
    rw [abs_mul, abs_of_nonneg ht.1]
    rarith [hu*ht.1, ht.2]
  · have p : s.d ≤ 2*e := by rarith [s.small, he.1]
    have z : s.d ≤ 2*rayZ e u t := by
      unfold rayZ; rarith [p*sq_nonneg t, c*tsq ht]
    have zp : 0 < rayZ e u t := by rarith [z, s.pos]
    rw [coeff, abs_div, abs_of_pos zp, show -(2*t*u) = - (2*(u*t)) by rarith, abs_neg, abs_mul,
      abs_of_pos (by rarith : (0:ℝ)<2), div_mul_eq_mul_div, div_le_div_iff₀ zp s.pos]
    rarith [z*abs_nonneg (u*t)]

lemma test_gain :
    ∃ C, ∀ {B M : ℝ} {f g : Trail} {x e : ℝ} (j : Bool), s.Compared B M f g →
      x ∈ s.seg → e ∈ stage → PairBound C (cost B M x / B) (test f j x e) (test g j x e) := by
  refine' ⟨_, _⟩; swap
  intro B M f g x e j h hx he
  have q := speed_live j (s.xp hx) (stage_pos he)
  unfold test factor
  exact (PairBound.integral (h.cf.clock q) (h.cg.clock q) (fun t ht =>
    let a := s.ray_bounds hx he j ht
    (h.inv a.1).gain h.pos h.nn a.2.1 a.2.2.1
      (div_nonneg (by rarith) s.pos.le) a.2.2.2)).exp.sq

lemma flux_gain (R : ℝ) :
    ∃ C, ∀ {B M : ℝ} {f g : Trail} {x : ℝ} {m : Law}, s.Compared B M f g →
      x ∈ s.seg → charge m ≤ R → PairBound C (cost B M x / B) (flux m f x) (flux m g x) := by
  obtain ⟨_, t⟩ := s.test_gain
  obtain ⟨_, r⟩ := s.radius_gain
  refine' ⟨_, _⟩; swap
  intro B M f g x m h hx hm
  have q := s.xp hx
  exact (r h hx).exp.sq.mul (.law (h.cf.gap q) (h.cg.gap q)
    (fun e he => (t true h hx he).sub (t false h hx he)) hm)

private lemma combine {C D d : ℝ} {a b a' b' : ℂ}
    (h : PairBound C d a a') (k : PairBound D d b b') :
    ‖(a, b)-(a', b')‖ ≤ max C D * d :=
  max_le (h.mono (le_max_left ..)).diff (k.mono (le_max_right ..)).diff

lemma update_gain (R : ℝ) :
    ∃ C, ∀ {B M : ℝ} {f g : Trail} {x : ℝ} {m : Law} {c : ℂ}, s.Compared B M f g →
      x ∈ s.seg → charge m ≤ R → ‖c‖ ≤ R →
      ‖update m c f x - update m c g x‖ ≤ C * (cost B M x / B) := by
  obtain ⟨_, n⟩ := s.flux_gain R
  obtain ⟨_, q⟩ := s.combo_gain
  refine' ⟨_, _⟩; swap
  intro B M f g x m c h hx hm hc
  have nn := h.scale_nn (x := x)
  have d : ‖(((4*x)⁻¹ : ℝ) : ℂ)‖ ≤ s.d⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by rarith [s.xp hx]))]
    exact inv_anti₀ s.pos (by rarith [hx.1, s.pos])
  have a := q h hx
  have b := (PairBound.same nn hc).mul (n h hx hm)
  have l := (PairBound.same nn d).mul ((a.add (PairBound.const (x := 1) nn)).sub b)
  exact combine (a.sub (((PairBound.const (x := 6) nn).mul
    (PairBound.same nn (s.bound_x hx))).mul l)) l

/-! ## Solver -/

/-- The Picard map on weighted trials. -/
def step (B : ℝ) (m : Law) (c : ℂ) (v : s.Path) : s.Path :=
  ⟨fun x => weight B x • update m c (s.trial B v) x,
    ((cont_weight _).comp continuous_subtype_val).smul
      ((((s.clear v B).hol.update m (differentiableOn_const c)).row top_mem).comp_continuous
        continuous_subtype_val (fun x => s.xp x.prop))⟩

lemma contraction (R : ℝ) :
    ∃ B, ∀ {m : Law} {c : ℂ}, charge m ≤ R → ‖c‖ ≤ R →
      ContractingWith (1/2) (s.step B m c) := by
  obtain ⟨C, q⟩ := s.update_gain R
  obtain ⟨B, hB, hC⟩ : ∃ B : ℝ, 0 < B ∧ C ≤ B/2 :=
    ⟨1 + max 0 (2*C), by rarith [le_max_left 0 (2*C)], by rarith [le_max_right 0 (2*C)]⟩
  refine ⟨B, fun {m c} hm hc => ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun v w => ?_)⟩⟩
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  simp only [ContinuousMap.sub_apply, step, ContinuousMap.coe_mk, ← smul_sub, norm_smul,
    Real.norm_of_nonneg weight_pos.le]
  refine (mul_le_mul_of_nonneg_left (q (s.compared hB v w) x.prop hm hc) weight_pos.le).trans ?_
  rw [mul_left_comm, ← mul_div_assoc, weight_cost, ← mul_div_assoc, div_le_iff₀ hB]
  rarith [hC * norm_nonneg (v-w)]

/-! ## Holomorphic dependence -/

def safe (B : ℝ) := {v : s.Path | ∀ x, s.raw B v x ∈ s.openBox}

lemma clip_id {z : Vec} (h : z ∈ s.openBox) : s.clip z = z :=
  Prod.ext (Clip.fix h.1) (Clip.fix h.2)

lemma raw_cont (B : ℝ) : Continuous (uncurry (s.raw B)) :=
  ((cont_iweight B).comp (continuous_subtype_val.comp continuous_snd)).smul
    (continuous_fst.eval continuous_snd)

lemma safe_open (B : ℝ) : IsOpen (s.safe B) := by
  have o : IsOpen s.openBox := (Clip.open_inside _).prod (Clip.open_inside _)
  refine isOpen_iff_mem_nhds.mpr (fun v hv => ?_)
  have e : ∀ᶠ w in 𝓝 v, ∀ x ∈ univ, s.raw B w x ∈ s.openBox :=
    ev_compact isCompact_univ (fun x _ => (s.raw_cont B).continuousAt (o.mem_nhds (hv x)))
  exact e.mono (fun _ h x => h x trivial)

variable {A : Domain}

lemma trial_hol {v : ℂ → s.Path} (hd : DifferentiableOn ℂ v A)
    (hs : MapsTo v A (s.safe B)) :
    Hol A (fun a => s.trial B (v a)) := by
  have h : Fam A univ (fun a x => s.clip (s.raw B (v a) x)) := by
    constructor
    · have t : ContinuousOn (fun p : ℂ × s.seg => (v p.1, p.2)) ((A : Set ℂ) ×ˢ univ) :=
        (hd.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd
      have c := s.cont_clip.comp_continuousOn ((s.raw_cont B).comp_continuousOn t)
      exact c
    · intro x _
      have d : DifferentiableOn ℂ (fun a => s.raw B (v a) x) A := by
        have t := (ContinuousMap.evalCLM ℂ (M := Vec) x).differentiable.comp_differentiableOn hd
        have h := t.const_smul ((weight B x)⁻¹)
        exact h
      exact d.congr (fun _ ha => s.clip_id (hs ha x))
  have e := h.eval (show ContinuousOn s.pt univ from continuous_projIcc.continuousOn)
  exact ⟨((Fam.real cont_scaleK.continuousOn).mul e.fst).prod
    ((Fam.real cont_scaleL.continuousOn).mul e.snd), fun _ _ => (s.clear ..).ne⟩

lemma step_diff (m : Law) {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c A)
    {v : ℂ → s.Path} (hd : DifferentiableOn ℂ v A) (hs : MapsTo v A (s.safe B)) :
    DifferentiableOn ℂ (fun a => s.step B m (c a) (v a)) A := by
  have u := (s.trial_hol hd hs).update m hc
  have t := u.comp (show ContinuousOn (Subtype.val : s.seg → ℝ) univ from
    continuous_subtype_val.continuousOn) (fun x _ => s.xp x.prop)
  refine Holo.of_uncurry A.isOpen ?_ ?_
  · have c := ((cont_weight B).comp (continuous_subtype_val.comp continuous_snd)).continuousOn.smul t.cont
    exact c
  · intro x
    have d := (t.diff x trivial).const_smul (weight B x)
    exact d

open Metric

/-- Local holomorphic continuation by Picard iteration. Only need
holomorphicity on a safe open set; locally all the iterates stay inside it. -/
private lemma iterate_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : ℂ → E → E) {a : ℂ} {s : Set E} (o : IsOpen s)
    (contract : ∀ᶠ z in 𝓝 a, ContractingWith (1/2) (F z))
    (step : ∀ (A : Domain) (v : ℂ → E), DifferentiableOn ℂ v A → MapsTo v A s →
      DifferentiableOn ℂ (fun z => F z (v z)) A)
    {v : E} (hv : v ∈ s) (fix : F a v = v) :
    ∃ A : Domain, a ∈ A ∧ ∃ w : ℂ → E, DifferentiableOn ℂ w A ∧ MapsTo w A s ∧
      ∀ z ∈ A, ∀ t, F z t = t → t = w z := by
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hv)
  have h := step ⊤ (fun _ => v) (differentiableOn_const _) (fun _ _ => hv)
  have ca := h.continuousOn.continuousAt (show ((⊤ : Domain) : Set ℂ) ∈ 𝓝 a from univ_mem)
  have ev : ∀ᶠ z in 𝓝 a, dist (F z v) v < r/2 := by
    nth_rw 2 [← fix]
    exact ca (ball_mem_nhds _ (half_pos hr))
  obtain ⟨U, hU, u, au⟩ := _root_.mem_nhds_iff.mp (contract.and ev)
  have map (z : ℂ) (hz : z ∈ U) : MapsTo (F z) (closedBall v r) (closedBall v r) := by
    intro x hx
    obtain ⟨hf, d⟩ := hU hz
    have b := hf.2.dist_le_mul x v
    push_cast at b
    exact (dist_triangle _ (F z v) _).trans (by rarith [d, b, mem_closedBall.mp hx])
  let g (n : ℕ) (z : ℂ) := (F z)^[n] v
  have ball (n) (z) (hz : z ∈ U) : g n z ∈ closedBall v r :=
    (map z hz).iterate n (mem_closedBall_self hr.le)
  let w (z : ℂ) := limUnder atTop (fun n => g n z)
  have eq (z : ℂ) (hz : z ∈ U) : w z = (hU hz).1.fixedPoint (F z) :=
    ((hU hz).1.tendsto_iterate_fixedPoint v).limUnder_eq
  have lim (z : ℂ) (hz : z ∈ U) : Tendsto (fun n => g n z) atTop (𝓝 (w z)) := by
    rw [eq z hz]; exact (hU hz).1.tendsto_iterate_fixedPoint v
  have hd (n : ℕ) : DifferentiableOn ℂ (g n) U := by
    induction n with
    | zero => exact differentiableOn_const v
    | succ n ih =>
      exact (step ⟨U, u⟩ (g n) ih (fun _ hz => sub (ball n _ hz))).congr
        (fun z _ => iterate_succ_apply' ..)
  refine ⟨⟨U, u⟩, au, w, ?_, fun z hz => sub (isClosed_closedBall.mem_of_tendsto (lim z hz)
    (Eventually.of_forall (fun n => ball n _ hz))), ?_⟩
  · intro z hz
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (u.mem_nhds hz)
    refine (Holo.at_of_tendsto (M := r + ‖v‖) hδ (Eventually.of_forall (fun n => (hd n).mono hb))
      (Eventually.of_forall (fun n y hy => ?_)) (fun y hy => lim y (hb hy))).differentiableWithinAt
    have p := dist_triangle (g n y) v 0
    rw [dist_zero_right, dist_zero_right] at p
    exact p.trans (add_le_add (ball n _ (hb hy)) le_rfl)
  · intro z hz t ht
    rw [eq z hz]
    exact (hU hz).1.fixedPoint_unique ht

lemma local_trial {a : ℂ} {m : Law} {v : s.Path}
    (contract : ∀ᶠ z in 𝓝 a, ContractingWith (1/2) (s.step B m (z^4)))
    (hv : v ∈ s.safe B) (fix : s.step B m (a^4) v = v) :
    ∃ A : Domain, a ∈ A ∧ ∃ g, Hol A g ∧
      ∀ z ∈ A, ∀ w, s.step B m (z^4) w = w → s.trial B w = g z := by
  obtain ⟨A, ha, w, d, hs, e⟩ := iterate_local _ (s.safe_open B) contract
    (fun _ _ du su => s.step_diff m (differentiableOn_id.pow 4) du su) hv fix
  exact ⟨A, ha, _, s.trial_hol d hs, fun z hz _ h => congrArg _ (e z hz _ h)⟩

end Frame

/-! ## Feeding in the actual shots -/

variable {d b : ℝ}

namespace Run

variable (r : Run)

lemma cy : ContinuousOn r.y (Ici 0) :=
  fun _ hx => r.ok.yin_tendsto hx tendsto_const_nhds continuousWithinAt_id
    self_mem_nhdsWithin

lemma ck : ContinuousOn (fun x => (r.atX x).k) (Ici 0) :=
  fun _ hx => (r.run hx).dk.continuousAt.tendsto.comp (r.cy _ hx)

lemma cl : ContinuousOn (fun x => (r.atX x).l) (Ici 0) :=
  fun _ hx => (r.run hx).cl.tendsto.comp (r.cy _ hx)

lemma cvec : ContinuousOn r.vec (Ici 0) :=
  (Complex.continuous_ofReal.comp_continuousOn r.ck).prodMk
    (Complex.continuous_ofReal.comp_continuousOn r.cl)

def Guard (b : ℝ) := ∀ y ∈ Icc (-4) (r.L.c r.p), (r.P y).k < -b

lemma guard : ∃ b > 0, b ≤ 1 ∧ r.Guard b := by
  obtain ⟨y, hy, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr r.ok.inbound.lt.le)
    (f := fun y => (r.P y).k) (fun _ hy => (r.ok.run hy.2).dk.continuousAt.continuousWithinAt)
  obtain ⟨b, hb, b'⟩ := exists_between (lt_min one_pos (neg_pos.mpr (r.ok.point hy.2).k))
  obtain ⟨u, v⟩ := lt_min_iff.mp b'
  exact ⟨b, hb, u.le, fun _ hz => (h hz).trans_lt (by rarith [v])⟩

lemma Guard.mono {r : Run} (h : r.Guard b) {a : ℝ} (ha : a ≤ b) : r.Guard a :=
  fun y hy => (h y hy).trans_le (neg_le_neg ha)

lemma Guard.atX {r : Run} (h : r.Guard b) (hx : x ∈ Icc 0 4) : (r.atX x).k < -b :=
  h _ (r.seg hx)

lemma Guard.ev {r : Run} (h : r.Guard b) :
    ∀ᶠ p in 𝓝 r.p, ∃ hp : r.L.Success p, Run.Guard ⟨r.L, p, hp⟩ b := by
  have e : ∀ᶠ p in 𝓝 r.p, ∀ y ∈ Icc (-4) (r.L.c p), (r.L.incoming p y).k < -b :=
    ev_Icc continuousAt_const r.ok.cd.continuousAt r.ok.inbound.lt.le
      (fun y hy => (r.ok.low hy.2).k (gt_mem_nhds (h y hy)))
  exact (r.ok.ev.and e).mono (fun _ z => ⟨z.1, z.2⟩)

lemma outer (hx : 4 ≤ x) :
    (r.atX x).k = scaleK x * (r.atX 4).k ∧
    (r.atX x).l = scaleL x * (r.atX 4).l := by
  have ss : size x ^ 2 = 1+2*x := by
    rw [size, max_eq_left hx, Real.sq_sqrt (by rarith [hx])]
  have lo : 3 ≤ size x := le_of_sq_le_sq (by rarith [ss, hx]) (size_pos x).le
  let y := -(1+size x)
  have hy : y ≤ -4 := by unfold y; rarith [lo]
  have c := r.ok.core hy
  have eq := r.ok.yin_q (hy.trans r.ok.inbound.lt.le)
  rw [c.q, show -(-(y^2 + 2*y)/2) = x by unfold y; rarith [ss]] at eq
  rw [r.core.k, r.core.l, atX, Run.y, P, eq, c.k, c.l, scaleK, scaleL]
  unfold y
  constructor
  · rarith
  · rw [neg_div_neg_eq, div_eq_mul_inv, div_eq_mul_inv]
    rarith

end Run

namespace Frame

variable (s : Frame) {r : Run}

def encode (B : ℝ) (r : Run) : s.Path :=
  ⟨fun x => weight B x • r.vec x,
    ((cont_weight _).comp continuous_subtype_val).smul
      (r.cvec.comp_continuous continuous_subtype_val (fun x => (s.xp x.prop).le))⟩

lemma raw_encode (x : s.seg) : s.raw B (s.encode B r) x = r.vec x :=
  inv_smul_smul₀ weight_pos.ne' _

variable (h : r.Guard s.b)
include h

lemma encode_safe : s.encode B r ∈ s.safe B := by
  intro x
  have hx : (x:ℝ) ∈ Icc 0 4 := ⟨(s.xp x.prop).le, x.prop.2⟩
  have i := r.inside hx
  have im : (0:ℝ) ∈ Ioo (-10) 1 := ⟨by rarith, one_pos⟩
  rw [s.raw_encode]
  exact ⟨⟨⟨(by rarith : (-10:ℝ) < -5).trans_le i.k_lower, h.atX hx⟩, im⟩,
    ⟨⟨(by rarith : (-10:ℝ) < 0).trans i.l, i.l_upper.trans_lt (by rarith)⟩, im⟩⟩

lemma tracks : Tracks r s.d (s.trial B (s.encode B r)) := by
  refine ⟨s.pos, s.small, s.clear .., fun x hx => ?_⟩
  rcases le_total x 4 with x4|x4
  · rw [s.trial_seg _ ⟨hx, x4⟩, s.clip_id (s.encode_safe h _), s.raw_encode]
  rw [trial, s.clip_id (s.encode_safe h _), s.raw_encode, pt, projIcc_of_right_le _ x4]
  obtain ⟨k, l⟩ := r.outer x4
  simp [Run.vec, k, l]

lemma encode_fixed : s.step B (some r.p) 1 (s.encode B r) = s.encode B r :=
  ContinuousMap.ext (fun x =>
    congrArg (weight B x • ·) ((s.tracks h).update x.prop))

lemma encode_scaled {v m a : ℝ} (hp : r.p = (v, m*a)) :
    s.step B (some (v, m)) ((a:ℂ)^4) (s.encode B r) = s.encode B r :=
  ContinuousMap.ext (fun x =>
    congrArg (weight B x • ·) ((update_scale ..).trans (by
      rw [← hp]; exact (s.tracks h).update x.prop)))

end Frame

/-- Local analytic trail, continuing the varying successful metric trials
on x ≥ d. -/
lemma analytic_trial {L : Launch} {v m a d : ℝ} (h : L.Success (v, m*a))
    (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ (A : Domain) (g : ℂ → Trail), (a : ℂ) ∈ A ∧ Hol A g ∧
      ∀ᶠ z : ℝ in 𝓝 a, ∃ hz : L.Success (v, m*z),
        Tracks ⟨L, (v, m*z), hz⟩ d (g z) := by
  let r : Run := ⟨_, _, h⟩
  obtain ⟨b, bp, b1, hg⟩ := r.guard
  let s : Frame := ⟨d, hd, hd', b, bp, b1⟩
  obtain ⟨R, hR⟩ := exists_gt (max (charge (some (v, m))) ‖(a:ℂ)^4‖)
  obtain ⟨q, q'⟩ := max_lt_iff.mp hR
  obtain ⟨B, c⟩ := s.contraction R
  have e : ∀ᶠ z in 𝓝 (a:ℂ), ContractingWith (1/2) (s.step B (some (v, m)) (z^4)) :=
    ((continuousAt_id.pow 4).norm.eventually (eventually_le_nhds q')).mono
      (fun _ hz => c q.le hz)
  obtain ⟨A, ha, g, hol, eq⟩ :=
    s.local_trial e (s.encode_safe hg) (s.encode_scaled hg rfl)
  refine ⟨A, g, ha, hol, ?_⟩
  have cp : Tendsto (fun z => (v, m*z)) (𝓝 a) (𝓝 r.p) :=
    tendsto_const_nhds.prodMk_nhds (continuousAt_id.const_mul _)
  filter_upwards [Complex.continuous_ofReal.continuousAt (A.isOpen.mem_nhds ha),
    cp.eventually hg.ev] with z hz u
  obtain ⟨hz', bnd⟩ := u
  refine ⟨hz', ?_⟩
  rw [← eq z hz _ (s.encode_scaled bnd rfl)]
  exact s.tracks bnd

/-! ## Uniqueness across launches -/

namespace Run

variable {r u : Run}

lemma same (p : r.p = u.p) (hx : 0 < x) : r.y x = u.y x ∧ r.atX x = u.atX x := by
  obtain ⟨a, ap, a1, ga⟩ := r.guard
  obtain ⟨b, bp, -, gb⟩ := u.guard
  let s : Frame := ⟨min x 1, lt_min hx one_pos, min_le_right ..,
    min a b, lt_min ap bp, (min_le_left ..).trans a1⟩
  have f : r.Guard s.b := ga.mono (min_le_left ..)
  have g : u.Guard s.b := gb.mono (min_le_right ..)
  obtain ⟨B, c⟩ := s.contraction (max (charge (some r.p)) ‖(1:ℂ)‖)
  have k := c (le_max_left ..) (le_max_right ..)
  have e : s.encode B r = s.encode B u :=
    (k.fixedPoint_unique (s.encode_fixed f)).trans (k.fixedPoint_unique
      (by rw [p]; exact s.encode_fixed g)).symm
  have t := s.tracks (B := B) f
  rw [e] at t
  have v := s.tracks (B := B) g
  have d : s.d ≤ x := min_le_left ..
  have h := (t.eqn _ d).symm.trans (v.eqn _ d)
  simp only [vec, Prod.mk.injEq, Complex.ofReal_inj] at h
  refine ⟨Complex.ofReal_injective ((t.time d).symm.trans (v.time d)), Point.ext
    ((r.q hx.le).trans (u.q hx.le).symm) h.1
    (Complex.ofReal_injective ((t.radius d).symm.trans (v.radius d))) h.2 ?_⟩
  funext z
  rcases le_or_gt z 0 with hz|hz
  · rw [(r.point hx.le).good.nonpos hz, (u.point hx.le).good.nonpos hz]
  · apply Complex.ofReal_injective
    rw [t.gas d hz, v.gas d hz, p]

private lemma endpoint {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (h : ∀ x, 0 < x → f x = g x) : f 0 = g 0 := by
  have a := (hf 0 self_mem_Ici).mono Ioi_subset_Ici_self
  have b := (hg 0 self_mem_Ici).mono Ioi_subset_Ici_self
  exact tendsto_nhds_unique (a.tendsto.congr' <| show ∀ᶠ x in 𝓝[>] (0:ℝ), f x = g x from
    eventually_mem_nhdsWithin.mono h) b

lemma end_k (r : Run) : (r.atX 0).k = - r.L.κ r.p := by
  rw [atX, y, r.ok.yin_zero, P, r.ok.peak_eq, Launch.κ, neg_neg]

lemma unique (p : r.p = u.p) :
    r.L.c r.p = u.L.c u.p ∧ r.L.κ r.p = u.L.κ u.p ∧
      ∀ y, y < r.L.c r.p → r.P y = u.P y := by
  rw [← r.ok.yin_zero, ← u.ok.yin_zero, ← neg_inj (a := r.L.κ _),
    ← r.end_k, ← u.end_k]
  refine ⟨endpoint r.cy u.cy (fun _ hx => (same p hx).1),
    endpoint r.ck u.ck (fun _ hx => congrArg _ (same p hx).2), ?_⟩
  rw [r.ok.yin_zero]
  intro y hy
  obtain ⟨eq, pt⟩ := same p (neg_pos.mpr (r.ok.q_neg hy))
  unfold atX at pt
  rwa [← eq, Run.y, r.ok.yin_q hy.le] at pt

end Run

theorem unique {L J : Launch} {p : Plane} (hL : L.Success p) (hJ : J.Success p) :
    L.c p = J.c p ∧ L.κ p = J.κ p ∧
    ∀ y, y < L.c p → L.incoming p y = J.incoming p y :=
  Run.unique (r := ⟨_, _, hL⟩) (u := ⟨_, _, hJ⟩) rfl

/-! ## Thin-pulse limit -/

namespace Frame
open SmoothBranching.Extensions

variable (s : Frame)

lemma step_limit (v : s.Path) {p : ℕ → Plane}
    (hw : Tendsto (fun n => Primary.scale (p n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => charge (some (p n))) atTop (𝓝 b)) :
    Tendsto (fun n => s.step B (some (p n)) 1 v) atTop (𝓝 (s.step B none b v)) := by
  have h (x : s.seg) : Tendsto (fun z => s.step B (some (p z.1)) 1 v z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (s.step B none b v x)) := by
    have hx : Tendsto (fun z : ℕ × s.seg => (z.2:ℝ)) (atTop ×ˢ 𝓝 x) (𝓝 (x:ℝ)) :=
      (continuous_subtype_val.tendsto x).comp tendsto_snd
    have tn : Tendsto (fun z : ℕ × s.seg => z.1) (atTop ×ˢ 𝓝 x) atTop := tendsto_fst
    have w := hw.comp tn
    have c := hb.comp tn
    simp only [comp_def] at w c
    have u := update_limit (p := fun z : ℕ × s.seg => p z.1) (b := b) (s.clear v B) (s.xp x.prop) hx w c
    have g := (((cont_weight B).tendsto _).comp hx).smul u
    exact g
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K k U u hU
  have e : ∀ᶠ n in atTop, ∀ x ∈ K, s.step B (some (p n)) 1 v x ∈ U :=
    k.eventually_all (fun x hx => h x (u.mem_nhds (hU hx)))
  exact e.mono (fun _ hn x hx => hn x hx)

/-- H converges at d along concentrating shots of asymptotic charge b
and respecting the speed guard. Compare to the atom solver by testing the
shot solver on the fixed atom-solution trail and using `step_limit`;
no equicontinuity in x of the varying shots needed as input. -/
lemma H_limit (b : ℝ) :
    ∃ z : ℝ, ∀ r : ℕ → Run,
      Tendsto (fun n => Primary.scale (r n).p) atTop (𝓝 0) →
      Tendsto (fun n => charge (some (r n).p)) atTop (𝓝 b) →
      (∀ᶠ n in atTop, (r n).Guard s.b) →
      Tendsto (fun n => (r n).H s.d) atTop (𝓝 z) := by
  obtain ⟨R, hR⟩ := exists_gt (max 1 |b|)
  obtain ⟨one, bm⟩ := max_lt_iff.mp hR
  obtain ⟨B, c⟩ := s.contraction R
  have atom : ContractingWith (1/2) (s.step B none b) :=
    c one.le (by simpa using bm.le)
  let v := atom.fixedPoint _
  let x : s.seg := ⟨s.d, le_rfl, s.le⟩
  let read (w : s.Path) := (s.raw B w x).1.re + 6*s.d*(s.raw B w x).2.re
  refine ⟨read v, fun r hw hb hr => ?_⟩
  let m (n : ℕ) := some (r n).p
  have t : Tendsto (fun n => s.step B (m n) 1 v) atTop (𝓝 v) := by
    have t := s.step_limit (B := B) (p := fun n => (r n).p) v hw hb
    rwa [show s.step B none b v = v from atom.fixedPoint_isFixedPt] at t
  have sol : Tendsto (fun n => s.encode B (r n)) atTop (𝓝 v) := by
    have e := t.dist (tendsto_const_nhds (x := v)) |>.div_const (1-↑(1/2 : NNReal))
    rw [dist_self, zero_div] at e
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ e
    filter_upwards [hr, hb.eventually (eventually_le_nhds ((le_abs_self b).trans_lt bm))]
      with n hn hm
    have k := (c (m := m n) (c := 1) hm (by rw [norm_one]; exact one.le)).dist_inequality
      (s.encode B (r n)) v
    rwa [s.encode_fixed hn, dist_self, zero_add, dist_comm v] at k
  have cLaw : Continuous read := by
    have f := (s.raw_cont B).comp (continuous_id.prodMk (continuous_const (y := x)))
    exact (Complex.continuous_re.comp f.fst).add
      (continuous_const.mul (Complex.continuous_re.comp f.snd))
  refine ((cLaw.tendsto v).comp sol).congr (fun n => ?_)
  simp only [comp_apply, read, s.raw_encode, Run.vec, Complex.ofReal_re]
  exact ((r n).H_eq s.pos.le).symm

/-- H(0) = −κ is then close to H(d), uniformly under a common guard. -/
lemma rate_error (r : Run) (h : r.Guard s.b) :
    s.b * |r.H s.d + r.L.κ r.p| ≤ 2*s.d := by
  have c : ContinuousOn r.H (Ici 0) :=
    (r.ck.add ((continuousOn_const.mul continuousOn_id).mul r.cl)).congr
      (fun x hx => r.H_eq hx)
  obtain ⟨v, e, w⟩ := mean_value r.H (fun v => s.b * |v| ≤ 2) s.pos
    (c.mono Icc_subset_Ici_self) (fun x hx => ⟨_, r.dH hx.1, by
      have a : x ∈ Icc 0 4 := ⟨hx.1.le, hx.2.le.trans s.le⟩
      have i := r.inside a
      have gp : 0 ≤ (r.atX x).G :=
        mul_nonneg (by rarith [i.l]) i.positive.p.le
      rw [abs_mul, abs_inv, abs_of_neg i.k, ← mul_assoc, ← div_eq_mul_inv,
        div_le_iff₀ (neg_pos.mpr i.k)]
      have j : |1-3*(r.atX x).G| ≤ 2 := abs_le.mpr ⟨by rarith [i.G], by rarith [gp]⟩
      rarith [j*s.bpos, h.atX a]⟩)
  rw [r.H_eq (x := 0) le_rfl, r.end_k] at e
  have : r.H s.d + r.L.κ r.p = v * s.d := by rarith [e]
  rw [this, abs_mul, abs_of_pos s.pos, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right w s.pos.le

end Frame

variable {L : Launch} {p q : ℕ → Plane} {k k' : ℝ}

def Thin.run (h : Thin L p b k) (n : ℕ) : Run := ⟨L, p n, h.success n⟩

lemma Thin.guard (h : Thin L p b k) :
    ∀ᶠ n in atTop, (h.run n).Guard (k/200) := by
  filter_upwards [h.width.eventually (eventually_le_nhds h.positive),
    h.rate.eventually (eventually_gt_nhds (half_lt_self h.positive))]
    with n hn hk
  intro y hy
  change (L.incoming (p n) y).k < _
  change y ∈ Icc (-4) (L.c (p n)) at hy
  have u := h.success n
  have size := u.size (by rarith [hn, hk])
  rw [Launch.κ, ← u.peak_eq] at hk
  rarith [hk, u.inbound.speed size hy, (u.point hy.2).V]

lemma Frame.rate_test (s : Frame) (L : Launch) (b : ℝ) :
    ∃ z : ℝ, ∀ {p : ℕ → Plane} {k : ℝ}, Thin L p b k → s.b ≤ k/200 →
      s.b * |z+k| ≤ 2*s.d := by
  obtain ⟨z, t⟩ := s.H_limit b
  refine ⟨z, ?_⟩
  intro p k h hk
  have g := h.guard.mono (fun _ hn => hn.mono hk)
  have u := t h.run h.width h.charge g
  exact le_of_tendsto (((u.add h.rate).abs).const_mul s.b)
    (g.mono (fun _ hn => s.rate_error _ hn))

theorem limit (h : Thin L p b k) (g : Thin L q b k') : k = k' := by
  obtain ⟨a, ap, al, ak, ak'⟩ : ∃ a > 0, a ≤ 1 ∧ a ≤ k/200 ∧ a ≤ k'/200 :=
    ⟨_, lt_min one_pos (lt_min (div_pos h.positive (by rarith))
        (div_pos g.positive (by rarith))), min_le_left ..,
      (min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans (min_le_right ..)⟩
  by_contra hn
  obtain ⟨d, dp, dl⟩ := exists_between (lt_min one_pos
    (div_pos (mul_pos ap (abs_pos.mpr (sub_ne_zero.mpr hn))) (by rarith : (0:ℝ) < 4)))
  obtain ⟨d1, dd⟩ := lt_min_iff.mp dl
  let s : Frame := ⟨d, dp, d1.le, a, ap, al⟩
  obtain ⟨z, e⟩ := s.rate_test L b
  have t : |k-k'| ≤ |z+k| + |z+k'| := by
    rw [← add_sub_add_left_eq_sub k k' z]
    exact abs_sub _ _
  rarith [e h ak, e g ak', dd, ap*t]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Seed
