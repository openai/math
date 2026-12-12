module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoordinateDerivations
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Shrinking
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import Mathlib.RingTheory.Derivation.Lie

/-!
# Chain rules
Using Basis and Kaehler APIs, `MarkedSystems.forms`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Plain

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems KaehlerDifferential Module

variable {E : IntermediateField ℚ ℂ} {ι : Type}
  [FiniteDimensional ℚ E] (P : Plain E ι)

theorem coord_D (i) (a : P.A) : P.dx.coord i (D ℚ _ a) = P.partialD i a := rfl

lemma coord_dx [DecidableEq ι] (i j) :
    P.dx.coord i (P.dx j) = if j = i then 1 else 0 := by
  rw [dx_apply,coord_D,partialD_X]

section
variable [Fintype ι]

lemma sum_coord (w : Ω[P.A⁄ℚ]) :
    ∑ i, P.dx.coord i w • P.dx i = w :=
  P.dx.sum_repr _

variable {R : Type} [CommRing R]

lemma eval_form {M : Type*} [AddCommMonoid M] [Module R M]
    {f : P.A →+* R} (g : Ω[P.A⁄ℚ] →ₛₗ[f] M) (w : Ω[P.A⁄ℚ]) :
    g w = ∑ i, f (P.dx.coord i w) • g (P.dx i) := by
  conv_lhs => rw [← P.sum_coord w, map_sum]
  simp only [map_smulₛₗ]

variable [Algebra ℚ R]

lemma pull_form (f : P.A →+* R) (g : Ω[R⁄ℚ] →ₗ[R] R) (w : Ω[P.A⁄ℚ]) :
    g (forms f w) =
      ∑ i, f (P.dx.coord i w) * g (D ℚ _ (f (P.X i))) := by
  rw [P.eval_form (forms f) w, map_sum]
  simp_rw [map_smul, dx_apply, forms_D, smul_eq_mul]

lemma chain (f : P.A →+* R) (g : Derivation ℚ R R) (a : P.A) :
    g (f a) = ∑ i, f (P.partialD i a) * g (f (P.X i)) := by
  simpa only [forms_D,coord_D, Derivation.liftKaehlerDifferential_comp_D] using
    P.pull_form f g.liftKaehlerDifferential (D ℚ _ a)

lemma chain_self (g : Derivation ℚ P.A P.A) (a : P.A) :
    g a = ∑ i, P.partialD i a * g (P.X i) :=
  P.chain (.id _) g a

lemma derivation_ext {g h : Derivation ℚ P.A P.A} (e : ∀ i, g (P.X i) = h (P.X i)) :
    g = h := by
  apply Derivation.ext
  intro a
  rw [P.chain_self g a, P.chain_self h a]
  simp_rw [e]

end

variable [Finite ι]

theorem partialD_comm (i j) (a : P.A) :
    P.partialD i (P.partialD j a) = P.partialD j (P.partialD i a) := by
  classical
  let := Fintype.ofFinite ι
  have e : ⁅P.partialD i, P.partialD j⁆ = 0 := by
    apply P.derivation_ext
    intro k
    simp [Derivation.commutator_apply, partialD_X, apply_ite]
  rw [← sub_eq_zero, ← Derivation.commutator_apply,e]
  rfl

namespace Shrinks
variable {P} {Q : Plain E ι}

theorem coord_forms (a : Q.Shrinks P) (i) (w) :
    Q.dx.coord i (forms a.incl.ψ w) = a.incl.ψ (P.dx.coord i w) := by
  classical
  let := Fintype.ofFinite ι
  rw [P.pull_form]
  simp_rw [a.incl_X,← dx_apply,coord_dx]
  simp

theorem partial_incl (a : Q.Shrinks P) (i) (x) :
    Q.partialD i (a.incl.ψ x) = a.incl.ψ (P.partialD i x) := by
  rw [← coord_D,← forms_D,a.coord_forms,coord_D]
