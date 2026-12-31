module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Multiplier
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Masks.Patching
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidOp

/-!
# Rational masking and relocalization

General mechanism from a strip multiplier with good growth bounds and inverses.
No complex contour shifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

namespace Masks

open Analysis.Langlands

private theorem by_line {a δ : ℝ} {f g : ℝ → ℂ} {M C : ℝ} {k j : ℕ}
    (hd : 0 < δ) (hf : JetBound (tilt a δ) (j+2+k) f C)
    (hg : Rapid (tilt a δ) g) (hM : 0 ≤ M)
    (h : ∀ z : ℂ, z.re = a →
      ‖laplace g z‖ ≤ M * (max 1 ‖z‖)^k * ‖laplace f z‖) :
    JetBound (fun x => a*x) j g (M * (2/δ) * C) := by
  refine hg.ofVert hd le_rfl (fun z hz => ?_)
  subst a
  calc
    _ ≤ (max 1 ‖z‖)^(j+2) * (M * (max 1 ‖z‖)^k * ‖laplace f z‖) :=
          mul_le_mul_of_nonneg_left (h z rfl) (by positivity)
    _ = M * ((max 1 ‖z‖)^(j+2+k) * ‖laplace f z‖) := by rw [pow_add _ (j+2)]; ring
    _ ≤ M * ((2/δ) * C) := mul_le_mul_of_nonneg_left (hf.lt_decay hd le_rfl) hM
    _ = _ := by ring

/-- Enough multiplier information for the crossing construction.
Use separate inverse operators on two open half-planes. -/
structure Mask (B : ℝ) (k : ℕ) (M : ℝ) (m : ℂ → ℂ) : Prop where
  large : 1 ≤ B
  nonneg : 0 ≤ M
  acts : Multiplier (Set.Ioi (-(B+1))) m
  short (z : ℂ) : |z.re| ≤ B → ‖m z‖ ≤ 1
  inverse (b) : Multiplier {a | 0 < sign b * a ∧ |a| < 1} (fun z => (m z)⁻¹)
  away (z : ℂ) : |z.re| = 1/8 → m z ≠ 0 ∧ ‖(m z)⁻¹‖ ≤ M * (max 1 ‖z‖)^k

variable {B : ℝ}

private theorem strip {a : ℝ} (ha : |a| ≤ B) :
    Strips (Set.Ioi (-(B+1))) a (1/16) := by
  rw [abs_le] at ha
  constructor
  · norm_num
  all_goals exact Set.mem_Ioi.mpr (by linarith)

private def line (b) := sign b * (1/8)

private theorem near (b) : |line b| = 1/8 := by
  rw [line, abs_mul, abs_sign, one_mul, abs_of_pos]; norm_num

private theorem inv_strip (b) :
    Strips {a | 0 < sign b * a ∧ |a| < 1} (line b) (1/16) := by
  cases b <;> constructor <;> norm_num [line, sign]

private theorem thin (b) : tilt (line b) (1/16) ≤ cone (1/4) :=
  tilt_le_cone (by rw [near]; norm_num)

def fee (B M : ℝ) (j : ℕ) :=
  32 * exp (B+1/16) * (1 + loss (j+2)) * M * 32

variable {k : ℕ} {M : ℝ} {m : ℂ → ℂ}

theorem fee_nonneg (B) (h : 0 ≤ M) (j) : 0 ≤ fee B M j := by
  unfold fee
  have := loss_nonneg (j+2)
  positivity

variable {f : ℝ → ℂ}

/-- Pull back along multiplier on each of two lines. -/
private theorem pull (h : Mask B k M m) (hf : Rapid (cone (1/4)) f) (b : Bool) :
    ∃ g : ℝ → ℂ, Rapid (tilt (line b) (1/16)) g ∧
      (∀ z : ℂ, z.re = line b → m z * laplace g z = laplace f z) ∧
      ∀ j C, JetBound (cone (1/4)) (j+2+k) f C →
        JetBound (tilt (line b) 0) j g (M * 32 * C) := by
  obtain ⟨F, op⟩ := h.inverse b
  obtain ⟨r, acts⟩ := op (inv_strip b) (hf.relax (thin b))
  refine ⟨_, r, fun z hz => ?_, fun j C hc => ?_⟩
  · rw [acts hz, mul_inv_cancel_left₀ (h.away z (hz.symm ▸ near b)).1]
  · rw [show tilt (line b) 0 = fun x => line b * x by ext; simp [tilt, cone],
      show (32:ℝ) = 2 / (1/16) by norm_num]
    exact by_line (by norm_num) (hc.relax (thin b)) r h.nonneg fun z hz => by
      rw [acts hz, norm_mul]
      exact mul_le_mul_of_nonneg_right (h.away z (hz.symm ▸ near b)).2 (norm_nonneg _)

theorem Mask.localize (h : Mask B k M m) (hf : Rapid (cone (1/4)) f) :
    ∃ F : ℝ → ℂ, (∀ j C, JetBound (cone (1/4)) (j + (4+k)) f C →
      JetBound (cone B) j F (fee B M j * C)) ∧
      ∀ z : ℂ, z.re = 0 → m z = 0 → laplace F z = laplace f z := by
  obtain ⟨A, op⟩ := h.acts
  have hB := h.large
  choose g gr e pullback using pull h hf
  let ψ := patch g
  have rψ (a : ℝ) (ha : |a| ≤ 1/8) : Rapid (tilt a (1/16)) ψ :=
    (rapid_patch gr).relax (tilt_le_cone (add_le_add ha le_rfl))
  let F := f - A ψ
  -- Compute F by applying operator to opposite half-supported function.
  have cross (b) : F = A (g b - ψ) := by
    have s := strip (show |line b| ≤ B by rw [near]; linarith)
    have fr := hf.relax (thin b)
    have pr := rψ _ (near b).le
    apply (fr.sub (op s pr).1).eq_of_lt (op s ((gr b).sub pr)).1 s.pos
    intro z hz
    rw [fr.lt_sub (op s pr).1 s.pos hz, (op s pr).2 hz, (op s ((gr b).sub pr)).2 hz,
      (gr b).lt_sub pr s.pos hz, mul_sub, e b z hz]
  have tail (b : Bool) (i : ℕ) (C : ℝ)
      (hc : JetBound (cone (1/4)) (i+2+k) f C) :
      JetBound (tilt (sign b * B) (1/16)) i (g b - ψ)
        (exp (B+1/16) * ((1+loss i)*(M*32*C))) :=
    across (by norm_num) (by norm_num) (by linarith) (fun s => pullback s i C hc) b
  refine ⟨F, fun j C hc => ?_, fun z hz hz0 => ?_⟩
  · have side (b) : JetBound (fun x => sign b * B * x) j F (fee B M j * C) := by
      have le : |sign b * B| ≤ B := by
        rw [abs_mul, abs_sign, one_mul, abs_of_nonneg (by linarith)]
      have rr : Rapid (tilt (sign b * B) (1/16)) (g b - ψ) :=
        fun i => ⟨_, tail b i _ (hf.bound _)⟩
      obtain ⟨fr, he⟩ := op (strip le) rr
      rw [cross b]
      refine (by_line (j := j) (k := 0) (by norm_num)
        (tail b (j+2) C (by simpa [← Nat.add_assoc] using hc)) fr zero_le_one ?_).weaken ?_
      · intro z hz
        rw [he hz, norm_mul, pow_zero, mul_one]
        exact mul_le_mul_of_nonneg_right (h.short z (hz.symm ▸ le)) (norm_nonneg _)
      · exact le_of_eq (by unfold fee; ring)
    apply (side true).either (side false)
    intro x
    rcases le_total 0 x with hx | hx
    · left; simp [sign, cone, abs_of_nonneg hx]
    · right; simp [sign, cone, abs_of_nonpos hx]
  · have s := strip (show |(0:ℝ)| ≤ B by rw [abs_zero]; linarith)
    have fr := hf.relax (v := tilt 0 (1/16)) (tilt_le_cone (by norm_num))
    obtain ⟨pr, he⟩ := op s (rψ 0 (by norm_num))
    rw [show F = f - A ψ from rfl, fr.lt_sub pr s.pos hz, he hz, hz0, zero_mul, sub_zero]

end Masks
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
