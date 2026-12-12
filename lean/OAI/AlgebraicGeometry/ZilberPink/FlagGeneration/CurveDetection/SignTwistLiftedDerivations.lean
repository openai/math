module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistLatticeCorrection

/-!
# Logarithmic condition for lifted derivations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace SignTwist

open Transport Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

namespace TwistGeometry
variable {D : MobiusBoundary P} {B : BoundaryPair E (FaceIx ι)} (m : TwistGeometry D B)

open LineCohomology Geometry

open LogLattice Coefficients

variable {n : Type} [DecidableEq n] [Fintype n]

variable {K : SplitBundle B.A (BedIx ι) n}
  {M : Matrix n n B.A[X]} {s : B.H.Pt} {z : ℂ}

private lemma lift_old (l : K.Log m.F0 (fun j => B.lineD j m.F0) M) (a i j) :
    m.F0 ∣ C (fac B a) * K.num (some a) i j + m.k a * K.num none i j := by
  obtain ⟨b,e⟩ := l (some a) i j
  obtain ⟨c,f⟩ := l none i j
  dsimp only at e f
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at e f
  rw [Plain.lineD_none] at f
  obtain ⟨v,d⟩ := m.steer_F0 a
  rw [m.steer_apply] at d
  refine ⟨C (fac B a)*b + m.k a*c + v*M i j, ?_⟩
  linear_combination C (fac B a)*e + m.k a*f + (M i j)*d

lemma mod_lift (l : K.Log m.F0 (fun j => B.lineD j m.F0) M) (a i j) :
    m.g ∣ C (fac B a) * (m.modulate K).num (some a) i j +
      m.k a * (m.modulate K).num none i j := by
  have o := m.lift_old l a i j
  have x : m.g ∣ m.N * (C (fac B a) * K.num (some a) i j + m.k a * K.num none i j) := by
    rw [m.g_eq,mul_comm m.F0]; exact mul_dvd_mul_left _ o
  have y : m.g ∣ m.F * m.steer a m.A := mul_dvd_mul_left _ (m.steer_A a)
  rw [m.steer_apply] at y
  simp only [m.mod_num,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,roll,Plain.lineD_none]
  convert dvd_add x (dvd_mul_of_dvd_left y
      (C (algebraMap ℚ _ 2⁻¹) * (1 : Matrix n n B.A[X]) i j)) using 1
  ring
