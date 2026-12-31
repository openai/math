module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Fading metrics to Minkowski

For auxiliary extensions in chamber and lens problems we use a smooth
homotopy through sliced metrics. First decrease the time-time entry to
make it negative; then a straight line is safe.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Tone

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open EAlg Matrix
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

def dt2 : Mat 4 4 :=
  vecMulVec (Pi.single 0 1) (Pi.single 0 1)

def gain (t : ℝ) := Real.smoothTransition (2*t)
def drop (t : ℝ) := Real.smoothTransition (2-2*t)

def tilt (t : ℝ) (g : Mat 4 4) :=
  g - (drop t * (g 0 0 ^ 2 + 1)) • dt2

/-- Smooth path through sliced metrics, from Minkowski to the input. -/
public def fade (t : ℝ) (g : Mat 4 4) : Mat 4 4 :=
  gain t • tilt t g + (1 - gain t) • eta 4

/-- Analogous path for the reduced chart. -/
public def shrink (t : ℝ) (u : Ten ℝ) : Ten ℝ :=
  Reduced.encode (fade t (Reduced.decode u))

variable {g : Mat 4 4}

public theorem fade_zero (g : Mat 4 4) : fade 0 g = eta 4 := by
  simp [fade, gain]

public theorem fade_one (g : Mat 4 4) : fade 1 g = g := by
  have h : gain 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  simp [fade, h, tilt, drop]

public theorem shrink_zero (u : Ten ℝ) :
    shrink 0 u = Reduced.encode (eta 4) := by
  rw [shrink, fade_zero]

public theorem shrink_one (u : Ten ℝ) : shrink 1 u = u := by
  rw [shrink, fade_one, Reduced.encode_decode]

theorem tilt_sliced (t : ℝ) (hg : Sliced g) : Sliced (tilt t g) := by
  have hs : dt2.IsSymm := by
    ext i j
    exact mul_comm _ _
  obtain ⟨u, hu⟩ := hg.exists_neg
  unfold tilt
  apply sliced_of_pos (u := u)
  · exact hg.isSymm.sub (hs.smul _)
  · rw [sub_bil, smul_bil, dt2, bil_vecMulVec]
    have : 0 ≤ drop t := Real.smoothTransition.nonneg _
    exact (sub_le_self _ (mul_nonneg (by positivity) (mul_self_nonneg _))).trans_lt hu
  · intro v hv hn
    rw [sub_bil, smul_bil, dt2, bil_vecMulVec, single_one_dotProduct, hv, mul_zero, mul_zero,
      sub_zero]
    exact hg.bil_pos hv hn

theorem mix_pos (t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < gain t * x + (1 - gain t) * y :=
  convex_Ioi (0:ℝ) hx hy (Real.smoothTransition.nonneg _)
    (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (add_sub_cancel ..)

public theorem fade_sliced (t : ℝ) (hg : Sliced g) : Sliced (fade t g) := by
  have hs := tilt_sliced t hg
  by_cases h : 1 ≤ 2 * t
  · have : gain t = 1 := Real.smoothTransition.one_of_one_le h
    simpa [fade, this] using hs
  have hd : drop t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hx : (tilt t g) 0 0 < 0 := by
    have : dt2 0 0 = 1 := by simp [dt2, vecMulVec]
    rw [tilt, Matrix.sub_apply, Matrix.smul_apply, this, smul_eq_mul, mul_one, hd, one_mul]
    linarith only [sq_nonneg (g 0 0 - 1/2)]
  unfold fade
  apply sliced_of_pos (u := Pi.single 0 1)
  · exact (hs.isSymm.smul _).add ((isSymm_eta 4).smul _)
  · rw [add_bil, smul_bil, smul_bil, bil_single, bil_single, eta_zero]
    simpa only [mul_neg, ← neg_add, neg_pos]
      using mix_pos t (neg_pos.mpr hx) (neg_pos.mpr (neg_lt_zero.mpr zero_lt_one))
  · intro v hv hn
    rw [add_bil, smul_bil, smul_bil]
    exact mix_pos t (hs.bil_pos hv hn) ((sliced_eta 4).bil_pos hv hn)

public theorem shrink_good (t : ℝ) {u : Ten ℝ} (hu : Reduced.Good u) :
    Reduced.Good (shrink t u) := by
  have h := fade_sliced t ((Reduced.sliced_decode _).mpr hu)
  rwa [shrink, ← Reduced.sliced_decode, Reduced.decode_encode h.isSymm (Reduced.sliced_entry h)]

public theorem fade_contDiff : ContDiff ℝ ∞ (fun z : ℝ × Mat 4 4 => fade z.1 z.2) := by
  have hg : ContDiff ℝ ∞ (fun z : ℝ × Mat 4 4 => gain z.1) :=
    Real.smoothTransition.contDiff.fun_comp (contDiff_const.mul contDiff_fst)
  have hd : ContDiff ℝ ∞ (fun z : ℝ × Mat 4 4 => drop z.1) :=
    Real.smoothTransition.contDiff.fun_comp
      (contDiff_const.sub (contDiff_const.mul contDiff_fst))
  unfold fade tilt
  fun_prop

theorem entry_pos (t : ℝ) (hg : 0 < g 1 1) : 0 < fade t g 1 1 := by
  have : dt2 1 1 = 0 := by simp [dt2, vecMulVec]
  rw [fade, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, tilt, Matrix.sub_apply,
    Matrix.smul_apply, this, smul_zero, sub_zero]
  exact mix_pos t hg (by simp [eta_apply])

public theorem shrink_contDiff : ContDiff ℝ ∞ (fun z : ℝ × Ten ℝ => shrink z.1 z.2) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  have hd : ContDiffAt ℝ ∞ (fun w : ℝ × Ten ℝ => Reduced.decode w.2) z :=
    Reduced.decode_cd contDiffAt_snd
  have hf := fade_contDiff.contDiffAt.fun_comp z (contDiffAt_fst.prodMk hd)
  have hp := entry_pos z.1 (Reduced.decode_pos z.2)
  exact Reduced.encode_cd hf hp.ne'

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Tone
