module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksSeamEntry
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Frozen side with normalized seam

For PRS I.D. Set y = 0, R = 1 at seam by translation and a time shift.
Basic properties transferred here from `Pair.Valid`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open Sphere

/-- One side of a pair at a station. -/
structure Shore where
  p : Pair
  i : Bool
  valid : p.Valid

namespace Shore
open scoped RealArith

variable (s : Shore)

def r : Radial := s.p.shift s.i
def o : ℝ := s.p.offset s.i
def m : ℝ := s.p.m s.i
def h : ℝ := s.m - s.p.c s.i
def other : Shore := ⟨s.p, !s.i, s.valid⟩

/-- EF coordinate with seam at 0; plus m gives
the coordinate in the center-normalized chart. -/
def y (x : ℝ) : ℝ := s.h * (x-1)

/-- The y domain. -/
def chart : Set ℝ := Iio s.other.h

lemma h_gt : 0.5 < s.h := lt_sub_iff_add_lt'.mpr (s.valid.m_lower s.i)

lemma h_pos : 0 < s.h := lt_trans (by norm_num) s.h_gt

lemma zero_mem : (0:ℝ) ∈ s.chart := s.other.h_pos

lemma Y_eq : s.p.Y = s.m + s.other.m := by
  unfold Pair.Y m other
  cases s.i
  · rfl
  exact add_comm ..

lemma y_zero : s.y 0 = -s.h := by simp [y]

lemma y_one : s.y 1 = 0 := by simp [y]

lemma horizon_mem : -s.h ∈ s.chart :=
  (neg_lt_zero.mpr s.h_pos).trans s.zero_mem

variable {t : ℝ}

lemma base : -s.h + s.m = s.p.c s.i := by rw [h]; ring

lemma y_dom (ht : t ∈ s.chart) :
    t + s.m < s.p.Y - s.p.c (!s.i) := by
  rw [s.Y_eq]
  change t < s.other.m - s.p.c (!s.i) at ht
  rarith [ht]

lemma orig (ht : t ∈ s.chart) : (s.p.rad s.i).FrozenAt (t+s.m) :=
  s.valid.frozen s.i _ (s.y_dom ht)

lemma m_dom : s.m < s.p.Y - s.p.c (!s.i) :=
  zero_add s.m ▸ s.y_dom s.zero_mem

lemma o_pos : 0 < s.o := (s.valid.frozen _ _ s.m_dom).R_pos

lemma q (t) : s.r.q t = (s.p.rad s.i).q (t+s.m) := rfl
lemma k (t) : s.r.k t = (s.p.rad s.i).k (t+s.m) := rfl
lemma l (t) : s.r.l t = (s.p.rad s.i).l (t+s.m) := rfl
lemma P (t) : s.r.P t = (s.p.rad s.i).P (t+s.m) := rfl
lemma A (t) : s.r.A t = (s.p.rad s.i).A (t+s.m) := rfl
lemma R (t) : s.r.R t = (s.p.rad s.i).R (t+s.m) / s.o := rfl
lemma f (t z) : s.r.f t z = s.o * (s.p.rad s.i).f (t+s.m) z := rfl

lemma R_seam : s.r.R 0 = 1 := by
  rw [R, zero_add]
  exact div_self s.o_pos.ne'

lemma moment (t : ℝ) (j : ℤ) :
    Radial.moment j (s.r.f t) = s.o^2 * Radial.moment j ((s.p.rad s.i).f (t+s.m)) := by
  rw [Radial.moment, Radial.moment, ← integral_const_mul]
  congr 1
  ext z
  rw [s.f]
  ring

lemma mul_moment (t : ℝ) (j : ℤ) :
    s.r.R t ^ 2 * Radial.moment j (s.r.f t) =
    (s.p.rad s.i).R (t+s.m) ^ 2 * Radial.moment j ((s.p.rad s.i).f (t+s.m)) := by
  rw [R,moment,div_pow,← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ s.o_pos.ne')]

lemma D (t) : s.r.D t = (s.p.rad s.i).D (t+s.m) := s.mul_moment ..
lemma C (t) : s.r.C t = (s.p.rad s.i).C (t+s.m) := s.mul_moment ..
lemma U (t) : s.r.U t = (s.p.rad s.i).U (t+s.m) := s.mul_moment ..

lemma f_shift :
    Function.uncurry s.r.f = (fun x =>
      s.o * Function.uncurry (s.p.rad s.i).f (x + (s.m,0))) := by
  ext ⟨_,_⟩
  rw [Prod.mk_add_mk, add_zero]
  rfl

lemma f_has (ht : t ∈ s.chart) {z : ℝ} (hz : 0 < z) :
    HasFDerivAt (Function.uncurry s.r.f)
      (s.o • fderiv ℝ (Function.uncurry (s.p.rad s.i).f) (t+s.m,z)) (t,z) := by
  have ha := ((s.orig ht).df z hz).hasFDerivAt
  rw [show (t+s.m,z) = (t,z)+(s.m,0) by rw [Prod.mk_add_mk, add_zero]] at ha
  have hd := ha.comp (t,z) ((hasFDerivAt_id (t,z)).add_const (s.m,0))
  rw [f_shift]
  simpa only [Prod.mk_add_mk, add_zero, ContinuousLinearMap.comp_id]
    using! hd.const_smul s.o

lemma shift {g : ℝ → ℝ} {a d : ℝ} (hd : HasDerivAt g d (t+a)) :
    HasDerivAt (fun x => g (x+a)) d t := by
  have h := hd.comp t ((hasDerivAt_id' _).add_const a)
  rwa [mul_one] at h

lemma dl (ht : t ∈ s.chart) :
    HasDerivAt s.r.l (s.r.l t ^ 2 - s.r.D t) t := by
  rw [D]
  exact shift (s.valid.dl _ _ (s.y_dom ht))

lemma frozen (ht : t ∈ s.chart) : s.r.FrozenAt t where
  l_pos := (s.orig ht).l_pos
  P_pos := (s.orig ht).P_pos
  R_pos := div_pos (s.orig ht).R_pos s.o_pos
  f_nonneg z := mul_nonneg s.o_pos.le ((s.orig ht).f_nonneg z)
  support z h := (s.orig ht).support z (right_ne_zero_of_mul h)
  dq := shift (s.orig ht).dq
  dk := by rw [C]; exact shift (s.orig ht).dk
  dR := by
    rw [R,← mul_div_assoc]
    exact (shift (s.orig ht).dR).div_const _
  dP := by rw [C]; exact shift (s.orig ht).dP
  dl_off _ := s.dl ht
  constraint := by rw [C,U]; exact (s.orig ht).constraint
  df _ hz := (s.f_has ht hz).differentiableAt
  transport z hz := by
    rw [(s.f_has ht hz).fderiv, smul_apply,
      q,k,(s.orig ht).transport z hz]
    rfl

lemma q_root : s.r.q (-s.h) = 0 := by
  rw [q, base, s.valid.q_c]

lemma k_root : s.r.k (-s.h) = -s.p.κ s.i := by
  rw [k, base, Pair.κ, neg_neg]

lemma k_neg (ht : t ≤ -s.h) : s.r.k t < 0 :=
  s.valid.k_neg _ _ ((add_le_add_left ht _).trans_eq s.base)

lemma q_neg (ht : t < -s.h) : s.r.q t < 0 :=
  s.valid.q_neg _ _ ((add_lt_add_left ht _).trans_eq s.base)

lemma q_pos (h : -s.h < t) (ht : t ∈ s.chart) : 0 < s.r.q t :=
  s.valid.q_pos _ _ (s.base ▸ add_lt_add_left h _) (s.y_dom ht)

lemma q_seam : 0 < s.r.q 0 := s.q_pos (neg_lt_zero.mpr s.h_pos) s.zero_mem

lemma q_deep (h : t+s.m ≤ -3.5) : s.r.q t < -2 := by
  rw [q,(s.valid.core _ _ h).q]
  linarith only [sq_nonneg (t+s.m+3.5), h]

lemma f_one (ht : t ∈ s.chart) {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ 1 (Function.uncurry s.r.f) (t,z) := by
  rw [f_shift]
  have hf := (s.valid.f_two _ _ (s.y_dom ht) z hz).of_le (show (1:ℕ∞ω) ≤ 2 by decide)
  rw [show (t+s.m,z) = (t,z)+(s.m,0) by rw [Prod.mk_add_mk, add_zero]] at hf
  exact contDiffAt_const.mul (hf.comp (t,z) (contDiffAt_id.add contDiffAt_const))

lemma f_band (ht : t ∈ s.chart) {z : ℝ} (hz : 0 < z) (hf : s.r.f t z ≠ 0) :
    |Radial.energy (s.r.q t) z| ≤ 2 := by
  have h := (s.valid.gas _ _ (s.y_dom ht) z hz).mp
    (((s.orig ht).f_nonneg _).lt_of_ne (right_ne_zero_of_mul hf).symm)
  rw [q]
  have B {i : Bool} {x : ℝ} (hx : x ∈ s.p.Band i) : |x| ≤ 2 := by
    rw [abs_of_pos ((Real.sqrt_pos.mpr (by norm_num)).trans hx.1)]
    exact (hx.2.trans (s.valid.ehi_bounds i).2).le.trans (by norm_num)
  rcases h.2 with h|h
  · exact B h
  simpa only [abs_neg] using B h

lemma matching : s.p.Match s.i s.m :=
  s.valid.matching _ _ (sub_pos.mp s.h_pos) s.m_dom

lemma other_m : s.p.Y - s.m = s.other.m := by
  rw [Y_eq,add_sub_cancel_left]

lemma other_o : s.other.o = Real.exp (s.p.w s.i s.m) * s.o := by
  have h := s.matching.R
  rw [other_m] at h
  exact h

lemma other_q : s.other.r.q 0 = s.r.q 0 := by
  have h := s.matching.q
  rw [other_m] at h
  rw [q,q,zero_add,zero_add]
  exact h

lemma other_l : s.other.r.l 0 = s.r.P 0 / s.r.q 0 := by
  have h := s.matching.l
  rw [other_m] at h
  rw [l,P,q,zero_add,zero_add]
  exact h

lemma other_P : s.other.r.P 0 = 1 - s.r.P 0 := by
  rw [Radial.P, other_q, other_l, mul_div_cancel₀ _ s.q_seam.ne']

lemma other_f (z) (hz : 0 < z) :
    s.other.r.f 0 (2*s.r.q 0/z) = s.r.f 0 z := by
  have h := s.matching.f z hz
  rw [other_m] at h
  rw [f,f,q,zero_add,zero_add]
  change s.other.o * (s.p.rad (!s.i)).f s.other.m _ = _
  rw [h, other_o, mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end Shore

/-- Range of fitted x, through the seam. -/
structure Deck where
  left : ℝ
  right : ℝ
  left_neg : left < 0
  right_gt : 1 < right

namespace Deck
variable (d : Deck)

def J : Set ℝ := Icc d.left d.right

lemma zero_mem : 0 ∈ d.J := ⟨d.left_neg.le, (zero_lt_one.trans d.right_gt).le⟩
lemma one_mem : 1 ∈ d.J := ⟨(d.left_neg.trans zero_lt_one).le, d.right_gt.le⟩
lemma compact : IsCompact d.J := isCompact_Icc

structure Safe (s : Shore) : Prop where
  deep : s.y d.left + s.m < -4
  high : s.y d.right ∈ s.chart

end Deck

lemma Shore.y_strict (s : Shore) : StrictMono s.y :=
  fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right h _) s.h_pos

lemma Deck.Safe.mem {d : Deck} {s : Shore} (h : d.Safe s) {x : ℝ} (hx : x ∈ d.J) :
    s.y x ∈ s.chart :=
  (s.y_strict.monotone hx.2).trans_lt h.high

/-! ## Moment regularization -/

def fifth : ℝ ≃o ℝ := by
  have h : Odd (5 : ℕ) := ⟨2,rfl⟩
  have t : Tendsto (fun x : ℝ => x^5) atTop atTop := tendsto_pow_atTop (by decide)
  refine StrictMono.orderIsoOfSurjective _ h.strictMono_pow
    ((continuous_pow _).surjective t ?_)
  simpa only [Function.comp_def,h.neg_pow,neg_neg] using
    tendsto_neg_atTop_atBot.comp (t.comp tendsto_neg_atBot_atTop)

lemma fifth_apply (x) : fifth x = x ^ 5 := rfl

lemma fifth_zero : fifth 0 = 0 := by norm_num [fifth_apply]
lemma fifth_one : fifth 1 = 1 := by norm_num [fifth_apply]

/-- Jacobian of X ↦ x = X⁵. -/
def jac (x : ℝ) : ℝ := 5 * fifth.symm x ^ 4

lemma continuous_jac : Continuous jac := continuous_const.mul (fifth.symm.continuous.pow 4)

lemma jac_zero : jac 0 = 0 := by
  rw [jac,fifth.symm_apply_eq.mpr fifth_zero.symm]
  norm_num

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
