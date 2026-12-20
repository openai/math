module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Mer

/-! The three scalar twist choices used on diagonals and Frobenius graph. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry CategoryTheory BFlag Surf OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {d : ℕ}

namespace Panel
variable (P : Panel k d)

def coeff (T : ℕ) (j : Fin 3) : P.X.Raw := ![P.F.x, P.F.y, P.F.z] j ^ T

lemma reg_coeff (T : ℕ) (j) : (P.F.H ^ T).Reg (P.coeff T j) := by
  apply LineBundle.Reg.pow
  fin_cases j
  · exact P.surface.hx_eq ▸ P.F.reg_x
  · exact P.F.reg_y
  · exact P.F.reg_z

def coeffD (n T : ℕ) (j : Fin 3) : (P.D n).Raw :=
  (P.ι n).rawMap (P.coeff T j)

lemma reg_coeffD (n T : ℕ) (j) : (P.HD n ^ T).Reg (P.coeffD n T j) := by
  simpa only [map_pow, coeffD] using (P.reg_coeff T j).pull (P.ι n)

def coeffR0 (n T : ℕ) (j : Fin 3) : (P.D n).R0 :=
  (P.D n).rawR0 (P.coeffD n T j)

lemma reg_coeffR0 (n T : ℕ) (j) :
    ((P.D n).tl (P.HD n ^ T)).Reg (P.coeffR0 n T j) :=
  (P.reg_coeffD n T j).tl

lemma coeffR0_eq (n T : ℕ) (j) :
    P.coeffR0 n T j =
      ![P.xR0 n, P.axisR0 .Y n, P.axisR0 .Y n + P.axisR0 .W n] j ^ T := by
  fin_cases j <;> simp [coeffR0, coeffD, coeff, xR0, axisR0, axisD, BFlag.z]

end Panel

namespace Surf.Jet
variable {n : ℕ}

/-- Laurent expansion of the twist choices. -/
def mu (T : ℕ) (j : Fin 3) : Jet k (Mark d) n :=
  ![x, axis .Y, 1] j ^ T

lemma mu_zero (T : ℕ) : (mu T 0 : Jet k (Mark d) n) = x ^ T := rfl
lemma mu_one (T : ℕ) : (mu T 1 : Jet k (Mark d) n) = axis .Y ^ T := rfl
lemma mu_two (T : ℕ) : (mu T 2 : Jet k (Mark d) n) = 1 := one_pow _

end Surf.Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD
