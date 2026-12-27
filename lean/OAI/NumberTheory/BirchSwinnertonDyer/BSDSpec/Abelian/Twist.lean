module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.P7

/-!
# The twisted central value

We use `P7.IsTwist` to specify the Euler product
(H¹, geometric Frobenius; invariants taken *after* twisting).
Here the absolute Galois representation being used to twist is a character;
we keep the convention of `P7.IsTwist`: it is this character itself,
not its inverse, used on the representation line.

`twistValue` is epsilon notation for the value via analytic continuation
through the right half-plane. `TwistOk` asserts well-definedness,
including open kernel and existence of choices to compute the local factors.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

variable {K : Type} [Field K]

def twistLine (χ : Galois K →* ℂ) : Representation ℂ (Galois K) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp χ

namespace Points

variable [NumberField K] (A : Points K) (χ : Galois K →* ℂ)

def IsTwistValue (x : ℂ) : Prop :=
  ∃ D, P7.IsTwist A (twistLine χ) D ∧ D.Converges ∧
  ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f {s | 1 < s.re ∨ s = 1} ∧
    (∀ s : ℂ, 3/2 < s.re → f s = D.L s) ∧ f 1 = x

def twistValue : ℂ := Classical.epsilon (A.IsTwistValue χ)

structure TwistOk : Prop where
  openKer : IsOpen (SetLike.coe (twistLine χ).ker)
  ok : EulerOk A
  uniqueEuler : ∃! D, P7.IsTwist A (twistLine χ) D
  value_iff (x) : A.IsTwistValue χ x ↔ x = A.twistValue χ

end Points

/-- General well-definedness. -/
def TwistValues : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : Points K), A.IsAV →
    ∀ χ : Galois K →* ℂ, IsOpen (SetLike.coe (twistLine χ).ker) → A.TwistOk χ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
