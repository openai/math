module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidTools
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth windows

`Window.shade m a b` is a smoothed indicator of [a, b], transitioning to the right
of each endpoint over length 1/m when m>0. Signed convention if b<a.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Filter Real
open scoped Topology

namespace Window

theorem smooth_rapid : Rapid 0 smoothTransition := by
  apply Rapid.off_compact smoothTransition.contDiff continuous_const
    (isCompact_Icc (a := 0) (b := 1))
  intro k
  refine ⟨1, fun x hx => ?_⟩
  rcases lt_or_ge x 0 with h | h
  · have he : smoothTransition =ᶠ[𝓝 x] 0 :=
      (eventually_lt_nhds h).mono (fun _ hy => smoothTransition.zero_of_nonpos hy.le)
    rw [he.iteratedDeriv_eq k]
    simp
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_gt_nhds (show 1 < x from lt_of_not_ge (fun h' => hx ⟨h, h'⟩))).mono
        (fun _ hy => smoothTransition.one_of_one_le hy.le)
    rw [he.iteratedDeriv_eq k]
    exact (JetBound.one (j := k)).est le_rfl _

def rise (m a x : ℝ) : ℝ := smoothTransition (m * (x - a))

def shade (m a b : ℝ) : ℝ → ℝ := rise m a - rise m b

def bill (j : ℕ) : ℝ := rapidSize 0 j smoothTransition

variable {m a b x : ℝ}

theorem bill_nonneg (j : ℕ) : 0 ≤ bill j := smooth_rapid.nonneg j

theorem rise_bound {r : ℝ} (hr : 1 ≤ r) (hm : |m| ≤ r) (a : ℝ) (j : ℕ) :
    JetBound 0 j (rise m a) (r^j * bill j) :=
  ((smooth_rapid.bound j).dilate hr hm).translateExact a

theorem rise_rapid (m a : ℝ) : Rapid 0 (rise m a) :=
  fun j => ⟨_, rise_bound (le_max_left ..) (le_max_right 1 |m|) a j⟩

theorem shade_rapid (m a b : ℝ) : Rapid 0 (shade m a b) :=
  (rise_rapid m a).sub (rise_rapid m b)

theorem shade_bound (hm : 1 ≤ m) (a b : ℝ) (j : ℕ) :
    JetBound 0 j (shade m a b) (2 * (m^j * bill j)) := by
  have h := rise_bound hm (abs_of_nonneg (zero_le_one.trans hm)).le
  rw [two_mul]
  exact (h a j).sub (h b j)

theorem rise_lo (hm : 0 ≤ m) (hx : x ≤ a) : rise m a x = 0 :=
  smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr hx))

theorem rise_hi (hm : 0 < m) (hx : a + 1/m ≤ x) : rise m a x = 1 := by
  apply smoothTransition.one_of_one_le
  rw [mul_comm, ← div_le_iff₀ hm]
  linarith

theorem shade_one (hm : 0 < m) (hx : x ∈ Set.Icc (a + 1/m) b) : shade m a b x = 1 := by
  rw [shade, Pi.sub_apply, rise_hi hm hx.1, rise_lo hm.le hx.2, sub_zero]

theorem shade_support (hm : 0 < m) (hab : a ≤ b) (hx : shade m a b x ≠ 0) :
    x ∈ Set.Ioo a (b + 1/m) := by
  rw [shade, Pi.sub_apply] at hx
  constructor
  · exact lt_of_not_ge (fun h => hx (by rw [rise_lo hm.le h, rise_lo hm.le (h.trans hab), sub_self]))
  · exact lt_of_not_ge (fun h => hx (by rw [rise_hi hm ((add_le_add_left hab _).trans h),
      rise_hi hm h, sub_self]))

theorem shade_nonneg (hm : 0 ≤ m) (hab : a ≤ b) (x : ℝ) : 0 ≤ shade m a b x :=
  sub_nonneg.mpr (smoothTransition.monotone
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hab x) hm))

theorem shade_le_one (m a b x : ℝ) : shade m a b x ≤ 1 :=
  le_trans (sub_le_self _ (smoothTransition.nonneg _)) (smoothTransition.le_one _)

@[simp] theorem shade_add (m a b c : ℝ) :
    shade m a b + shade m b c = shade m a c := sub_add_sub_cancel _ _ _

end Window

namespace Window

def lamp (T : ℝ) : ℝ → ℝ := shade 1 (-T-1) T

theorem lamp_bound (T : ℝ) (j : ℕ) : JetBound 0 j (lamp T) (2 * bill j) := by
  simpa [lamp] using shade_bound (m := 1) le_rfl (-T-1) T j

variable {x T : ℝ}

theorem lamp_nonneg (h : 0 ≤ T) (x : ℝ) : 0 ≤ lamp T x :=
  shade_nonneg zero_le_one (by linarith : -T-1 ≤ T) x

theorem lamp_le_one (T x : ℝ) : lamp T x ≤ 1 := shade_le_one ..

theorem lamp_one (hx : |x| ≤ T) : lamp T x = 1 := by
  apply shade_one zero_lt_one
  simpa [Set.mem_Icc] using abs_le.mp hx

theorem lamp_support (h : 0 ≤ T) (hx : lamp T x ≠ 0) : |x| < T + 1 := by
  obtain ⟨ha, hb⟩ := shade_support zero_lt_one (by linarith : -T-1 ≤ T) hx
  rw [abs_lt]
  constructor <;> linarith

theorem lamp_mono {S : ℝ} (h : S ≤ T) (x : ℝ) : lamp S x ≤ lamp T x := by
  simp only [lamp, shade, rise, Pi.sub_apply, one_mul]
  exact sub_le_sub (smoothTransition.monotone (by linarith)) (smoothTransition.monotone (by linarith))

private theorem mirror (x : ℝ) : smoothTransition (1-x) = 1 - smoothTransition x := by
  rw [smoothTransition, smoothTransition, sub_sub_cancel, add_comm _ (expNegInvGlue x)]
  have h := (smoothTransition.pos_denom x).ne'
  field_simp
  ring

theorem lamp_even (T x : ℝ) : lamp T (-x) = lamp T x := by
  simp only [lamp, shade, rise, Pi.sub_apply, one_mul]
  rw [show -x - (-T-1) = 1 - (x-T) by ring,
      show -x - T = 1 - (x - (-T-1)) by ring, mirror, mirror]
  ring

end Window
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
