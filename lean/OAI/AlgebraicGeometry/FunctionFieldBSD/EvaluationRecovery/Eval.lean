module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GapData
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Coeff

/-!
# Evaluation conditions

Properties needed on the vacuum row and scalars to obtain the exact recovery
conditions in detection.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] {d q : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


namespace Panel

variable (P : Panel k d) {n : ℕ}

/-- Projected duals can be realized in twist T. -/
def TestsSections (T : ℕ) (E : (P.D n).TB ι) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (b : Module.Basis σ k ↥(E.sec (P.baseD n))) (a : σ) (t : Fin 3),
    ∃ v, (P.more T E.dual).Reg v ∧
      ∀ c, dotProduct v (b c).val = if c = a then P.coeffR0 n T t else 0

lemma coeffHom (T : ℕ) (E : (P.D n).TB ι) (t : Fin 3) :
    E.Hom (P.more T E) (P.coeffR0 n T t • 1) :=
  E.hom_id.smul_tw (P.reg_coeffR0 n T t)

/-- Coordinate powers detect classes on H¹. -/
def TestsH (T : ℕ) (E : (P.D n).TB ι) : Prop :=
  ∀ x : E.sheaf.H 1, (∀ t, (P.coeffHom T E t).sheaf.H 1 x = 0) → x = 0

end Panel

namespace Board

variable (B : Board k d q)

/-- Scalar sections restrict isomorphically within the range of thickenings,
at the twists of interest. -/
def ScalarGood (A T : ℕ) : Prop :=
  ∀ {n : ℕ}, (h : A ≤ n) → n ≤ q*A → ∀ m : ℕ, m ≤ 4 →
    Function.Bijective (B.secThin h (B.more (m*(3*T)) (1 : (B.D n).TB Unit)))

/-- Pulling along the Frobenius from base to full thickness detects H¹. -/
def FrobTestsH {A : ℕ} (E : (B.D A).TB ι) : Prop :=
  Function.Injective ⇑((E.pullSheafMap (B.Q.totalD A)).H 1)

/-- Evaluation hypotheses for a vacuum slot E. The application will also
assume neutrality. -/
structure EvalGood (A T : ℕ) (E : (B.D (q*A)).TB ι) : Prop where
  scalar : B.ScalarGood A T
  sections : B.TestsSections T E
  full : B.TestsH (3*T) E
  base : B.TestsH (3*T) (B.thin (Nat.le_mul_of_pos_left A B.Q.pos) E)
  frob : B.FrobTestsH (B.more (3*T) (B.thin (Nat.le_mul_of_pos_left A B.Q.pos) E))

end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
