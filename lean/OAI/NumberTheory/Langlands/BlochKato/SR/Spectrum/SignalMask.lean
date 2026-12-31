module

public import OAI.NumberTheory.Langlands.BlochKato.SR.SignalLip
public import OAI.NumberTheory.Langlands.BlochKato.SR.Flame

/-! # Masking a signal -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum

open Analysis.Langlands

open Age _root_.MeasureTheory TimeGroup
open scoped Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

private lemma regular_mul {F : R.Time → ℝ} (h : Regular F) {w : R.G → ℝ}
    (c : Continuous w) (p : PathLip (fun z : R.Time => w z.2)) :
    Regular (fun z => F z * w z.2) := by
  obtain ⟨B,b⟩ := (isCompact_range c.abs).bddAbove
  have bound (g) : |w g| ≤ B := b ⟨g,rfl⟩
  have bp := (abs_nonneg _).trans (bound 1)
  have cont : Continuous (fun z : R.Time => w z.2) := c.comp continuous_snd
  refine ⟨h.measurable.mul cont.measurable, h.ae_cont.mono (fun _ hz =>
    hz.mul cont.continuousAt), ?_, ?_⟩
  · obtain ⟨C,hC,e⟩ := h.bound
    refine ⟨B*C,mul_nonneg bp hC, fun z => ?_⟩
    rw [abs_mul, mul_comm, mul_assoc]
    exact mul_le_mul (bound _) (e _) (abs_nonneg _) bp
  intro P
  obtain ⟨K,kp,k⟩ := p P
  obtain ⟨A,ap,m⟩ := h.modulus P
  refine ⟨A*B+(∫ z, ‖F z‖ ∂kappa R.G)*K, by positivity, ?_⟩
  intro t a s ht
  have i := (int_delta h.integrable P t a s).mul_const B
  have j := h.integrable.norm.mul_const (K*|t|)
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (i.add j) (Filter.Eventually.of_forall ?_)) ?_
  · intro z
    let y := Age.shift P t a s z
    change ‖F y * w y.2 - F z * w z.2‖ ≤ ‖F y - F z‖ * B + ‖F z‖ * (K*|t|)
    rw [show F y * w y.2 - F z * w z.2 =
      (F y - F z) * w y.2 + F z * (w y.2 - w z.2) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (k _ _ _ _ ht) (norm_nonneg _))
  · rw [integral_add' i j, integral_mul_const, integral_mul_const]
    linarith only [mul_le_mul_of_nonneg_right (m t a s ht) bp]

/-- A label multiplier. -/
structure Shade where
  val : R.G → ℝ
  cont : Continuous val
  path : PathLip (fun z : R.Time => val z.2)

namespace Shade

variable {R}

def scoutMap {f : Matrix ι ι ℂ → ℝ} {K} (h : LipschitzWith K f) : R.Shade where
  val g := f (R.scout g)
  cont := h.continuous.comp R.scout_cont
  path P := by
    obtain ⟨B,bp,b⟩ := R.scout_path P
    refine ⟨K*B, by positivity, fun t a s z ht => ?_⟩
    rw [← dist_eq_norm, mul_assoc]
    refine (h.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [dist_eq_norm]
    exact b t a s z ht

def mark (w : R.Shade) (a : Age R.G) : Age R.G :=
  Age.mk (fun z => a z * w.val z.2) (by
    convert regular_mul R a.regular w.cont w.path using 1
    ext z
    exact (mul_assoc ..).symm)

lemma mark_apply (w : R.Shade) (a : Age R.G) (z) :
    w.mark a z = a z * w.val z.2 := rfl

lemma support (w : R.Shade) (a : Age R.G) :
    Function.support (⇑(w.mark a)) ⊆ Function.support (⇑a) :=
  fun _ h => left_ne_zero_of_mul h

lemma flame (w : R.Shade) {a} (x : Flame R a) (nn : ∀ z, a z ≠ 0 → 0 ≤ w.val z.2) :
    Flame R (w.mark a) := by
  refine ⟨?_, ?_, x.cont.mul (w.cont.comp continuous_snd)⟩
  · intro z
    change 0 ≤ a z * _
    by_cases h : a z = 0
    · rw [h, zero_mul]
    · exact mul_nonneg (x.nn z) (nn z h)
  · obtain ⟨B,h⟩ := x.compact
    exact ⟨B, fun z hz => by rw [mark_apply, h z hz, zero_mul]⟩

end Shade
end OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
