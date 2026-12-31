module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Window
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidLT

/-!
# Stitching two half-line functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

namespace Masks

def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem abs_sign (b) : |sign b| = 1 := by cases b <;> simp [sign]

theorem tilt_cont (a d : ℝ) : Continuous (tilt a d) :=
  (continuous_const.mul continuous_id').add (cone_cont d)

/-- Cut to selected side, agreeing after unit. -/
def half (b : Bool) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  Real.smoothTransition (sign b * x) • g x

def patch (g : Bool → ℝ → ℂ) : ℝ → ℂ :=
  half true (g true) + half false (g false)

theorem patch_tail (g : Bool → ℝ → ℂ) (b : Bool) (x : ℝ) (h : 1 ≤ sign b * x) :
    patch g x = g b x := by
  cases b
  · simp [patch, half, Real.smoothTransition.one_of_one_le h,
      Real.smoothTransition.zero_of_nonpos (show sign true * x ≤ 0 by
        simp [sign] at h ⊢; linarith)]
  · simp [patch, half, Real.smoothTransition.one_of_one_le h,
      Real.smoothTransition.zero_of_nonpos (show sign false * x ≤ 0 by
        simp [sign] at h ⊢; linarith)]

variable {a d : ℝ} {g : Bool → ℝ → ℂ} {C : ℝ} {j : ℕ}

private theorem half_bound (b : Bool) {f : ℝ → ℂ}
    (h : JetBound (tilt (sign b * a) d) j f C) :
    JetBound (cone (a+d)) j (half b f) (2^j * (Window.bill j * C)) := by
  have hs := (Window.smooth_rapid.bound j).dilate le_rfl (abs_sign b).le
  rw [one_pow, one_mul] at hs
  have ht : JetBound (tilt (sign b * a) d) j (half b f) (2^j * (Window.bill j * C)) :=
    hs.cut h
  refine (ht.on_support 0 (cone_cont (a+d)) (tilt_cont ..) ?_).weaken (by simp)
  intro x hx
  have hp : 0 ≤ sign b * x := le_of_not_gt fun hn => hx (by
    rw [half, Real.smoothTransition.zero_of_nonpos hn.le, zero_smul])
  have : |x| = sign b * x := by rw [← abs_of_nonneg hp, abs_mul, abs_sign, one_mul]
  exact le_of_eq (by unfold tilt cone; rw [this]; ring)

def loss (j : ℕ) := 2 * 2^j * Window.bill j

theorem loss_nonneg (j : ℕ) : 0 ≤ loss j :=
  mul_nonneg (by positivity) (Window.bill_nonneg _)

theorem patch_bound (h : ∀ b, JetBound (tilt (sign b * a) d) j (g b) C) :
    JetBound (cone (a+d)) j (patch g) (loss j * C) := by
  refine ((half_bound _ (h true)).add (half_bound _ (h false))).weaken ?_
  exact (by unfold loss; ring : _ = loss j * C).le

theorem rapid_patch (h : ∀ b, Rapid (tilt (sign b * a) d) (g b)) :
    Rapid (cone (a+d)) (patch g) := fun j => ⟨_,
  (half_bound _ ((h true).bound j)).add (half_bound _ ((h false).bound j))⟩

theorem across {B : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hB : a + d ≤ B)
    (h : ∀ b, JetBound (tilt (sign b * a) 0) j (g b) C) (b : Bool) :
    JetBound (tilt (sign b * B) d) j (g b - patch g)
      (exp (B+d) * ((1 + loss j) * C)) := by
  have hw : tilt (sign b * a) 0 ≤ cone (a+0) :=
    tilt_le_cone (by rw [abs_mul, abs_sign, abs_of_nonneg ha, one_mul])
  rw [add_mul, one_mul]
  refine ((h b).sub ((patch_bound h).relax hw)).on_support _
    (tilt_cont ..) (tilt_cont ..) ?_
  intro x hx
  have hx' : sign b * x ≤ 1 := le_of_not_gt fun hh =>
    hx (sub_eq_zero.mpr (patch_tail g b x hh.le).symm)
  have ea : |x| = |sign b * x| := by rw [abs_mul, abs_sign, one_mul]
  have hdif : 0 ≤ B + d - a := by linarith
  unfold tilt cone
  rw [ea]
  rcases le_total 0 (sign b * x) with pos | neg
  · rw [abs_of_nonneg pos]
    linarith [mul_le_mul_of_nonneg_left hx' hdif]
  · rw [abs_of_nonpos neg]
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hB) neg]

end Masks
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
