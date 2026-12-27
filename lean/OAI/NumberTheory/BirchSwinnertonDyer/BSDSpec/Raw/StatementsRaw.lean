module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Periods

/-!
# Central value transcendence
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Raw

open BSDSpec Abelian

/-- A BSD arithmetic constant (for any data), in dimension d. -/
def Central (d : ℕ) (z : ℂ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (A : Points K) (_ : A.IsAV) (X : Arithmetic A),
    X.d = d ∧ (X.B : ℂ) = z

open scoped TensorProduct in
/-- The subfield using degree-two periods. -/
noncomputable def low : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    {z | IsAlgebraic ℚ z ∨ z = Real.pi ∨
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V)
          (D : Set (ℂ ⊗[ℚ] V)),
        Periods.Presented D 2 ∧ Periods.Period D z}

structure Theorem : Prop where
  field {d : ℕ} {z : ℂ} : Central d z → z ∈ Periods.field 2
  low_degree {d : ℕ} {z : ℂ} : Central d z → z ∈ low
  transcendence {d : ℕ} {z : ℂ} :
    0 < d → Central d z → Transcendental ℚ z ∧ ∀ w : ℂ, (‖w‖ : ℂ) = z → Transcendental ℚ w
  origin {I : Type} (f : I → ℂ) (hf : ∀ i, ∃ d : ℕ, 0 < d ∧ Central d (f i))
    (p : MvPolynomial I (algebraicClosure ℚ ℂ)) (hp : p.aeval f = 0) :
    p.aeval (0 : I → ℂ) = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Raw
