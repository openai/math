module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Multiplier
public import Mathlib.Analysis.MellinTransform
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Multiplier.PoleKernel
import OAI.Analysis.Langlands.FourierBasic

/-!
# Mellin and translation multipliers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Analysis.Langlands


open Complex MeasureTheory Set

def HasLT (f : ℝ → ℂ) (z v : ℂ) : Prop :=
  LaplaceIntegrable f z ∧ laplace f z = v

theorem HasLT.ofMellin {a : ℝ} (ha : 0 < a) (b : ℂ)
    {f : ℝ → ℂ} {z v : ℂ} (hf : HasMellin f ((z+b)/a) v) :
    HasLT (fun x => a * exp (b*x) * f (Real.exp (a*x))) z v := by
  let φ := fun x => Real.exp (a*x)
  have dh : ∀ x ∈ univ, HasDerivWithinAt φ (φ x * a) univ x := by
    intro x _
    have : HasDerivAt (fun x => a*x) a x := by simpa using (hasDerivAt_id' x).const_mul a
    exact this.exp.hasDerivWithinAt
  have ran : φ '' univ = Ioi 0 := by
    ext y
    refine ⟨?_, fun hy => ⟨a⁻¹ * Real.log y, trivial, ?_⟩⟩
    · rintro ⟨x, _, rfl⟩
      exact Real.exp_pos _
    rw [show φ _ = Real.exp (Real.log y) by simp [φ,mul_inv_cancel_left₀ ha.ne'], Real.exp_log hy]
  have inj : InjOn φ univ := fun _ _ _ _ h => mul_left_cancel₀ ha.ne' (Real.exp_injective h)
  have e : (fun x => |φ x * a| • (((φ x : ℝ) : ℂ)^((z+b)/a-1) • f (φ x))) =
      fun x : ℝ => exp (z*x) • (a * exp (b*x) * f (φ x)) := by
    funext x
    have p : 0 < φ x := Real.exp_pos _
    have nz : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [abs_of_pos (mul_pos p ha), cpow_def_of_ne_zero (by exact_mod_cast p.ne'),
      ← ofReal_log p.le, show Real.log (φ x) = a*x from Real.log_exp _, real_smul,
      smul_eq_mul, smul_eq_mul, ofReal_mul, ofReal_mul]
    have eg : (φ x : ℂ) * exp (a*x*((z+b)/a-1)) = exp (z*x) * exp (b*x) := by
      rw [show (φ x : ℂ) = exp (a*x) by simp [φ], ← exp_add, ← exp_add]
      congr 1
      field_simp
      ring
    linear_combination (a:ℂ) * f (φ x) * eg
  unfold HasMellin MellinConvergent mellin at hf
  rw [← ran, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ dh inj,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ dh inj,
    e, integrableOn_univ, setIntegral_univ] at hf
  exact hf

namespace Multiplier

variable {U : Set ℝ}

theorem ofMellin {f : ℝ → ℂ} {m : ℂ → ℂ} (hf : ∀ z, HasMellin f z (m z))
    {a : ℝ} (ha : 0 < a) (b : ℂ) :
    Multiplier U (fun z => m ((z+b)/a)) :=
  (kernel (fun z _ => (HasLT.ofMellin ha b (z := z) (hf _)).1)).congr
    (fun _ _ => (HasLT.ofMellin ha b (hf _)).2)

theorem shift (t : ℝ) : Multiplier U (fun z => exp (z*t)) := by
  refine ⟨fun f x => f (x-t), ?_⟩
  intro a δ s f hf
  refine ⟨fun j => ⟨_, ((hf.bound j).translateExact t).reweight (tilt a δ t) ?_⟩,
    fun _ _ => laplace_comp_sub_right ..⟩
  intro _ _ x _
  unfold tilt cone
  have le : |x| ≤ |t| + |x-t| := by simpa using abs_add_le t (x-t)
  nlinarith [s.pos]

theorem three (a : ℝ) (b : ℂ) : Multiplier U (fun z => (3 : ℂ) ^ (a*z+b)) := by
  refine ((shift (a*Real.log 3)).mul (const ((3:ℂ)^b))).congr (fun z _ => ?_)
  rw [cpow_add _ _ (by norm_num), cpow_def_of_ne_zero (by norm_num : (3:ℂ) ≠ 0) (a*z),
    ofReal_mul, ofReal_log (by norm_num), ofReal_ofNat]
  ring_nf

theorem sum {ι : Type*} (S : Finset ι) {m : ι → ℂ → ℂ}
    (h : ∀ i, Multiplier U (m i)) : Multiplier U (fun z => ∑ i ∈ S, m i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const (U := U) 0
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

end Multiplier

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
