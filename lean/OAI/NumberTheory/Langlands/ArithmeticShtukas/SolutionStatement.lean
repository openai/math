module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop.Display

/-!
# Statement of the determinant charge result

We specify what it is to make a triple with given parameters by a
set of `Workshop.Display`s: display `(parameters, triple)` belongs to
the set iff made by our construction.

In particular, if authenticity of a triple (category, enhanced
motion, normalization & salary prescription from the cusp vector)
is guaranteed for all displays in the set, the statement gives
the manuscript theorem.

Spells out `Workshop.Prize`, definitionally.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Workshop SatakeEq

universe u

variable [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers]

def DeterminantCharge (s : Set Display.{u}) : Prop :=
  ∀ {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid],
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n : ℕ}, 2 ≤ n → ∀ π : UCusp F n, π.Centered →
    ∀ {Φ}, IsVector π Φ →
      (∃ b, 0 < b ∧ AtLevel Φ b) ∧
      ∀ {b}, 0 < b → AtLevel Φ b →
        ∃ a : Basic F n b, a.Φ = Φ ∧ a.roots = π.satake ∧
          ∃ t : Triple (ZF T.K ι) n,
            (∃ d : Config.Data ι n b, display d.config T a t ∈ s) ∧
            t.Equations motionWeight (motionPlacements T.K ι) π.satake

theorem determinantCharge_iff {s : Set Display.{u}} :
    DeterminantCharge s ↔ (showing s).Prize := Iff.rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas
