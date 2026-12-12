module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.HorizontalComparison
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames

/-!
# Tensor products of polarized coefficient systems
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Coeff

open Groups OAI.NumberTheory.Transcendence.IteratedPeriods
open scoped Kronecker

variable {H : Hall} {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable (V : Coeff H m) (W : Coeff H n)

def tensor : Coeff H (m × n) where
  P s := glTens (V.P s, W.P s)
  toArithmeticSystem := V.toArithmeticSystem.tensor W.toArithmeticSystem
  w := V.w + W.w
  grade := fun i => V.grade i.1 + W.grade i.2
  B := tensorPairing V.B W.B
  J := glTens (V.J, W.J)
  c := V.c * W.c
  omega := tensorConnection V.omega W.omega

lemma tensor_P (s) : (V.tensor W).P s = glTens (V.P s, W.P s) := rfl
lemma tensor_toArithmeticSystem : (V.tensor W).toArithmeticSystem = V.toArithmeticSystem.tensor W.toArithmeticSystem := rfl
lemma tensor_w : (V.tensor W).w = V.w + W.w := rfl
lemma tensor_grade : (V.tensor W).grade = fun i => V.grade i.1 + W.grade i.2 := rfl
lemma tensor_B : (V.tensor W).B = tensorPairing V.B W.B := rfl
lemma tensor_J : (V.tensor W).J = glTens (V.J, W.J) := rfl
lemma tensor_c : (V.tensor W).c = V.c * W.c := rfl
lemma tensor_omega : (V.tensor W).omega = tensorConnection V.omega W.omega := rfl

lemma tensor_B_Q : (V.tensor W).B.Q = V.B.Q ⊗ₖ W.B.Q := rfl
lemma tensor_B_L : (V.tensor W).B.L = V.B.L + W.B.L := rfl

lemma tensor_flag (s) : (V.tensor W).flag s = tensorFiltration (V.flag s) (W.flag s) := by
  rw [flag, tensor_P, glTens_val, tensor_grade, ← tensorFiltration_standard, push_tensorFiltration]
  rfl

variable {V W}

lemma Good.tensor (h : V.Good) (k : W.Good) : (V.tensor W).Good where
  P_eq := (h.aux.tensor k.aux).P_eq
  anti s := by rw [tensor_flag]; exact tensorPairing_antipodal (h.anti s) (k.anti s)
  sign := by
    rw [tensor_B_Q, tensor_w, zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    change V.B.Qᵀ ⊗ₖ W.B.Qᵀ = _
    rw [h.sign, k.sign, smul_kronecker, kronecker_smul, smul_smul]
  pol s := by
    rw [tensor_P, glTens_val, tensor_B_Q, tensor_c, tensor_J]
    have ej :
        (glTens (V.J, W.J)).val.map (H.eval s) =
          V.J.val.map (H.eval s) ⊗ₖ W.J.val.map (H.eval s) :=
      congrArg Units.val (map_glTens ..)
    rw [ej, Units.val_mul]
    change ((V.P s).valᵀ ⊗ₖ (W.P s).valᵀ) * _ * _ = _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.pol, k.pol, smul_kronecker, kronecker_smul,
      smul_smul]
  integral := Tool.tensor.integral h.integral k.integral
  bettiIntegral := Tool.tensor.betti h.bettiIntegral k.bettiIntegral
  fits := h.aux_fits.tensor k.aux_fits
  griff := by
    rintro ⟨i,j⟩ ⟨p,q⟩ w
    simp only [tensor_grade] at w
    rw [tensor_omega, tensorConnection, of_apply]
    dsimp
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
    · split
      · subst q; exact h.griff _ _ (by omega)
      · rfl
    · split
      · subst p; exact k.griff _ _ (by omega)
      · rfl
  moderate := by
    intro X _ _ _ x hc hs g hg
    obtain ⟨p,q⟩ := h.moderate x hc hs g hg
    obtain ⟨u,v⟩ := k.moderate x hc hs g hg
    exact ⟨fun i j => (p i.1 j.1).mul (u i.2 j.2), fun i j => (q i.1 j.1).mul (v i.2 j.2)⟩

end Coeff

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
