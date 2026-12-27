module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Three89
open Elliptic

def E : WeierstrassCurve ℚ := ⟨0, 1, 1, -2, 0⟩
def F0 : WeierstrassCurve ℚ := ⟨0, -2, 0, -8, -2⟩
def F1 : WeierstrassCurve ℚ := ⟨0, -4, 0, -32, -16⟩

open WeierstrassCurve.Affine

def P : MW E := .some 0 0 (by norm_num [nonsingular_iff, equation_iff, E])
def Q : MW E := .some 1 0 (by norm_num [nonsingular_iff, equation_iff, E])
def R : MW F1 := .some 13 33 (by norm_num [nonsingular_iff, equation_iff, F1])

structure Evaluated (X : WeierstrassCurve ℚ) (r : ℕ) (Ω c : ℝ) : Prop where
  elliptic : X.IsElliptic
  minimal : Minimal X
  sha : Nat.card (Sha X) = 1
  tamagawa (p) : Elliptic.tamagawa X p = 1
  period_pos : 0 < Ω
  period_eq (v) : IsPeriod X v ↔ v = Ω
  leading :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 3/2 < s.re → f s = X.LSeries s) ∧
      analyticOrderAt f 1 = r ∧ iteratedDeriv r f 1 / r.factorial = c

def Result : Prop :=
  Function.Bijective (fun x : ℤ × ℤ => x.1 • P + x.2 • Q) ∧
  Subsingleton (MW F0) ∧
  Function.Bijective (fun n : ℤ => n • R) ∧
  ∃ Ω v,
    let H := canonicalHeight E
    let c := Ω * (H P * H Q - (H P + H Q - H (P-Q))^2 / 4)
    (Evaluated E 2 Ω c ∧ 1.2936 / 2 < c ∧ c < 1.290) ∧
    Evaluated F0 0 (Real.sqrt 2 * v) (Real.sqrt 2 * v) ∧
    Evaluated F1 1 v (v * canonicalHeight F1 R)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Three89
