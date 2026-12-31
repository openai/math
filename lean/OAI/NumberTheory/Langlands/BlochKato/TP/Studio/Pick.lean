module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidLT
import OAI.Analysis.Langlands.FourierBasic
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidOp

/-!
# Real signals and their spectral probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Analysis.Langlands

open Real (exp)
open scoped ContDiff


open MeasureTheory Complex Filter
open scoped ComplexConjugate Topology

def pick (f : ℝ → ℝ) : ℝ → ℂ := angFT (fun x => (f x : ℂ))

variable {a C : ℝ} {j : ℕ}

private theorem margin (a t : ℝ) : tilt (I*t).re a ≤ cone a :=
  tilt_le_cone (by simp)

theorem Rapid.L1 {f : ℝ → ℂ} (h : Rapid (cone a) f) (ha : 0 < a) : Integrable f :=
  laplaceIntegrable_zero.mp (h.li ha (tilt_le_cone (by simp)))

theorem rapid_ang_limit {f : ℝ → ℂ} {g : ℕ → ℝ → ℂ} (ha : 0 < a)
    (hg : ∀ n, JetBound (cone a) j (g n) C)
    (h : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) (t : ℝ) :
    Tendsto (fun n => angFT (g n) t) atTop (𝓝 (angFT f t)) :=
  tendsto_laplace hg h ha (margin a t)

variable {f g : ℝ → ℝ}

theorem pick_limit {g : ℕ → ℝ → ℝ} (ha : 0 < a)
    (hg : ∀ n, JetBound (cone a) j (g n) C)
    (h : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) (t : ℝ) :
    Tendsto (fun n => pick (g n) t) atTop (𝓝 (pick f t)) :=
  rapid_ang_limit ha (fun n => (hg n).complex) (fun x => (h x).ofReal) t

@[simp] theorem pick_zero (t : ℝ) : pick 0 t = 0 := by simp [pick]

theorem pick_smul (c : ℝ) (f : ℝ → ℝ) (t : ℝ) : pick (c • f) t = c * pick f t := by
  simp [pick, angFT_const_mul]

theorem pick_translate (f : ℝ → ℝ) (y t : ℝ) :
    pick (fun x => f (x-y)) t = Complex.exp (I*t*y) * pick f t :=
  angFT_comp_sub_right (fun x => (f x : ℂ)) _ _

theorem pick_conj (f : ℝ → ℝ) (t : ℝ) : pick f t = conj (pick f (-t)) := by
  simpa only [pick, conj_ofReal] using angFT_conj (fun x => (f x : ℂ)) t

theorem Rapid.pick_add (h : Rapid (cone a) f) (k : Rapid (cone a) g) (ha : 0 < a) (t : ℝ) :
    pick (f + g) t = pick f t + pick g t := by
  simpa only [pick, Pi.add_apply, ofReal_add] using
    angFT_add (h.complex.L1 ha) (k.complex.L1 ha) t

theorem Rapid.pick_sub (h : Rapid (cone a) f) (k : Rapid (cone a) g) (ha : 0 < a) (t : ℝ) :
    pick (f - g) t = pick f t - pick g t := by
  simpa only [pick, Pi.sub_apply, ofReal_sub] using
    angFT_sub (h.complex.L1 ha) (k.complex.L1 ha) t

theorem JetBound.pick_le (h : JetBound (cone a) j f C) (ha : 0 < a) (t : ℝ) :
    ‖pick f t‖ ≤ 2 / a * C :=
  h.complex.lt_bound ha (margin a t)

theorem pick_real {g : ℝ → ℂ} (hg : Integrable g) (f : ℝ → ℝ) (t : ℝ)
    (h : angFT g t = pick f t) (h' : angFT g (-t) = pick f (-t)) :
    pick (fun x => (g x).re) t = pick f t := by
  have e : (fun x => ((g x).re : ℂ)) = fun x => (2:ℂ)⁻¹ * (g x + conj (g x)) := by
    funext x
    rw [add_conj, ofReal_mul, ofReal_ofNat, inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  have hi : Integrable (fun x => conj (g x)) := Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
  rw [pick, e, angFT_const_mul, angFT_add hg hi, angFT_conj, h, h', ← pick_conj]
  ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
