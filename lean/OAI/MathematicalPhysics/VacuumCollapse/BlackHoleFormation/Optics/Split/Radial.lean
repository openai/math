module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Radial functions for the antipodal calibration

`Orbit`: an impact parameter `b` and coefficient `k` calibrated by two radial
integrals, and satisfying a sign condition. Its existence, including the sign
check, is proved separately.

`S` is the outgoing radial square root for the spin-zero rays, with a continuous
extension. `H` is the radial Hamiltonian; `T` and `U` are angular and retarded-time
speeds per unit decreasing inverse radius. `G` will be the gauge used in the split.

`W` is the first-order angular speed correction per unit axial momentum in
that gauge. `sharp`, together with a common and an oscillatory term, gives the
second-order correction in the radial action.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split

set_option autoImplicit false

@[expose] public noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

open scoped SmoothBranching.RealArith SmoothBranching.RealLinear

/-- Integral from zero. -/
@[no_expose] def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, f t

lemma prim_zero (f : ℝ → ℝ) : prim f 0 = 0 := intervalIntegral.integral_same

lemma prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (prim f) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma prim_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (prim f) :=
  continuous_iff_continuousAt.mpr fun x => (prim_deriv hf x).continuousAt

lemma prim_param {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (x : ℝ) :
    Continuous fun b => prim (f b) x :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_const

def B (w : ℝ) : ℝ := w^2 * (1 - 2*w)

def root (b w : ℝ) : ℝ := √(max (1 - b^2 * B w) (1/4))

def turn (b w : ℝ) : ℝ := b / root b w

def turn₁ (b k w : ℝ) : ℝ := (k + 2*b*w^3) / root b w ^ 3

def splitTerm (b k w : ℝ) : ℝ :=
  ((k^2 + 4*b*k*w^3 + b^2*w^4 - w^2 - 2*w^3) / root b w ^ 3 +
   turn b w / (2*b^3)) / 2

class Orbit where
  b : ℝ
  k : ℝ
  range : b ∈ Ico 4 (9/2)
  sweep : prim (turn b) (1/2) = π
  zero : prim (turn₁ b k) (1/2) = 0
  sign : 0 < prim (splitTerm b k) (1/2)

/-! ## Elementary radial facts -/

lemma B_le {w : ℝ} (hw : -1/10 ≤ w) : B w ≤ 1/27 := by
  have h : 0 ≤ 6*w + 1 := by rarith [hw]
  unfold B
  rarith [h * sq_nonneg (3*w - 1)]

lemma B_cont : Continuous B := by unfold B; fun_prop

lemma disc_gt {b w : ℝ} (hb : b ∈ Ico 4 (9/2)) (hw : -1/10 ≤ w) :
    1/4 < 1 - b^2 * B w := by
  have hp : 0 < 9/2 + b := by rlinear [hb]
  rarith [hb.2 * hp, sq_nonneg b * B_le hw]

lemma root_pos (b w : ℝ) : 0 < root b w :=
  sqrt_pos.mpr (lt_of_lt_of_le (by rarith) (le_max_right _ _))

lemma root_sq {b w : ℝ} (hb : b ∈ Ico 4 (9/2)) (hw : -1/10 ≤ w) :
    root b w ^ 2 = 1 - b^2 * B w := by
  have h := disc_gt hb hw
  rw [root, max_eq_left h.le, sq_sqrt (by rlinear [h])]

lemma root_map {X : Type} [TopologicalSpace X] {b w : X → ℝ}
    (hb : Continuous b) (hw : Continuous w) :
    Continuous fun x => root (b x) (w x) :=
  ((continuous_const.sub ((hb.pow 2).mul (B_cont.comp hw))).max continuous_const).sqrt

lemma root_cont (b : ℝ) : Continuous (root b) := root_map continuous_const continuous_id

lemma turn_cont (b : ℝ) : Continuous (turn b) :=
  continuous_const.div (root_cont b) (fun w => (root_pos b w).ne')

lemma turn₁_cont (b k : ℝ) : Continuous (turn₁ b k) := by
  unfold turn₁
  exact Continuous.div (by fun_prop) ((root_cont b).pow 3)
    (fun w => (pow_pos (root_pos b w) _).ne')

lemma splitTerm_cont (b k : ℝ) : Continuous (splitTerm b k) := by
  unfold splitTerm
  exact ((Continuous.div (by fun_prop) ((root_cont b).pow 3)
    (fun w => (pow_pos (root_pos b w) _).ne')).add
    ((turn_cont b).div_const _)).div_const _

variable [Orbit]
open Orbit (b k)

abbrev S := root b
abbrev T := turn b
abbrev W := turn₁ b k
abbrev sharp := splitTerm b k

def H (w : ℝ) : ℝ := b^2 / (1 + S w)

def U (w : ℝ) : ℝ := H w / S w

/-- Speed of the gauge rotation. -/
def G (w : ℝ) : ℝ := -1 + 2*w^3 * U w

lemma b_pos : 0 < b := by rlinear [Orbit.range]

lemma S_pos (w : ℝ) : 0 < S w := root_pos b w

lemma one_S_pos (w : ℝ) : 0 < 1 + S w := by rarith [S_pos w]

lemma S_sq {w : ℝ} (hw : 0 ≤ w) : S w ^ 2 = 1 - b^2 * B w :=
  root_sq Orbit.range (by rarith [hw])

lemma T_pos (w : ℝ) : 0 < T w := div_pos b_pos (S_pos w)

lemma H_pos (w : ℝ) : 0 < H w := div_pos (pow_pos b_pos _) (one_S_pos w)

lemma U_pos (w : ℝ) : 0 < U w := div_pos (H_pos w) (S_pos w)

lemma S_cont : Continuous S := root_cont b
lemma T_cont : Continuous T := turn_cont b
lemma W_cont : Continuous W := turn₁_cont b k
lemma sharp_cont : Continuous sharp := splitTerm_cont b k

lemma H_cont : Continuous H :=
  continuous_const.div (continuous_const.add S_cont) (fun w => (one_S_pos w).ne')

lemma U_cont : Continuous U :=
  H_cont.div S_cont (fun w => (S_pos w).ne')

lemma G_cont : Continuous G :=
  continuous_const.add ((continuous_const.mul (continuous_id.pow 3)).mul U_cont)

lemma G_zero : G 0 = -1 := by unfold G; rarith

lemma S_smooth {w : ℝ} (hw : -1/10 < w) : ContDiffAt ℝ ∞ S w := by
  have hr : ContDiffAt ℝ ∞ (fun x => √(1 - b^2 * B x)) w := by
    apply ContDiffAt.sqrt
    · unfold B
      fun_prop
    · rlinear [disc_gt Orbit.range hw.le]
  apply hr.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hw] with x hx
  exact congrArg sqrt (max_eq_left (disc_gt Orbit.range (le_of_lt hx)).le)

lemma G_smooth (w : ℝ) (hw : -1/10 < w) : ContDiffAt ℝ ∞ G w := by
  have hs := S_smooth hw
  have hh : ContDiffAt ℝ ∞ H w :=
    contDiffAt_const.div (contDiffAt_const.add hs) (one_S_pos w).ne'
  have hu : ContDiffAt ℝ ∞ U w := hh.div hs (S_pos w).ne'
  unfold G
  fun_prop

lemma TS (w : ℝ) : T w * S w = b := div_mul_cancel₀ _ (S_pos w).ne'

lemma H_one_S (w : ℝ) : H w * (1 + S w) = b^2 :=
  div_mul_cancel₀ _ (one_S_pos w).ne'

lemma US (w : ℝ) : U w * S w = H w := div_mul_cancel₀ _ (S_pos w).ne'

lemma bT (w : ℝ) : b * T w = U w + H w := by
  apply mul_right_cancel₀ (S_pos w).ne'
  rarith [TS w * b, H_one_S w, US w]

lemma T_zero : T 0 = b := by
  have h : S 0 = 1 := by
    have h := S_sq (show 0 ≤ (0:ℝ) from le_rfl)
    unfold B at h
    apply mul_right_cancel₀ (one_S_pos 0).ne'
    rarith [h]
  rarith [TS 0, h * T 0]

variable {w : ℝ}

lemma BH (hw : 0 ≤ w) : B w * H w = 1 - S w := by
  apply mul_right_cancel₀ (one_S_pos w).ne'
  rarith [H_one_S w * B w, S_sq hw]

lemma BU (hw : 0 ≤ w) : (1 + B w * U w) * S w = 1 := by
  rarith [US w * B w, BH hw]

lemma T_sq (hw : 0 ≤ w) : T w ^ 2 = B w * U w ^ 2 + 2 * U w := by
  apply mul_right_cancel₀ (S_pos w).ne'
  rarith [TS w * T w, bT w, BU hw * U w, US w]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split
