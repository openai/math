module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Graft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.Common

/-!
# Solo inherits representation dynamics by cancellation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Matrix Module
open scoped Kronecker

variable {K : Type} {p : ℕ} [Fact p.Prime]
  {D I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype D] [DecidableEq D]

namespace Graft

variable {R : Rotor K p (D × J)} {R' : Rotor K p (D × I)} {x : Matrix I J ℝ}
  {π : Matrix J I ℤ_[p]}

local notation "Δx" => ((1 : Matrix D D ℝ) ⊗ₖ x)
local notation "Δπ" => ((1 : Matrix D D ℤ_[p]) ⊗ₖ π)

lemma x_split (h : Graft R R' x π) :
    ∃ A : Matrix (D × J) (D × I) ℝ, A * Δx = 1 := by
  obtain ⟨a,ha⟩ := h.x_left
  refine ⟨(1 : Matrix D D ℝ) ⊗ₖ a, ?_⟩
  rw [← mul_kronecker_mul, ha, Matrix.one_mul, one_kronecker_one]

lemma π_split (h : Graft R R' x π) :
    ∃ A : Matrix (D × I) (D × J) ℤ_[p], Δπ * A = 1 := by
  obtain ⟨a,ha⟩ := h.p_right
  refine ⟨(1 : Matrix D D ℤ_[p]) ⊗ₖ a, ?_⟩
  rw [← mul_kronecker_mul, ha, Matrix.one_mul, one_kronecker_one]

lemma cancel_X (h : Graft R R' x π)
    {m n : Matrix (D × J) (D × J) ℝ} (e : Δx * m = Δx * n) : m = n := by
  obtain ⟨a,ha⟩ := h.x_split
  simpa [← Matrix.mul_assoc, ha] using congrArg (a * ·) e

lemma cancel_P (h : Graft R R' x π)
    {m n : Matrix (D × J) (D × J) ℤ_[p]} (e : m * Δπ = n * Δπ) : m = n := by
  obtain ⟨a,ha⟩ := h.π_split
  simpa [Matrix.mul_assoc, ha] using congrArg (· * a) e

lemma P_one_of (h : Graft R R' x π)
    (g : AbsGal ℚ) (hg : R'.P g = 1) : R.P g = 1 := by
  apply h.cancel_P
  rw [← h.P_full, hg, Matrix.one_mul, Matrix.mul_one]

lemma sound [Group K] [TopologicalSpace K] (h : Graft R R' x π) (e : R.rate = R'.rate)
    (hr : R'.Sound) : R.Sound where
  X_continuous := by
    obtain ⟨a,ha⟩ := h.x_split
    have law : R.X = (fun z => a * (R'.X z * Δx)) := by
      ext z : 1
      rw [h.X_full, ← Matrix.mul_assoc, ha, Matrix.one_mul]
    rw [law]
    exact continuous_const.matrix_mul (hr.X_continuous.matrix_mul continuous_const)
  X_one := by
    apply h.cancel_X
    rw [← h.X_full, hr.X_one, Matrix.one_mul, Matrix.mul_one]
  X_mul a b := by
    apply h.cancel_X
    rw [← h.X_full, hr.X_mul, Matrix.mul_assoc, h.X_full, ← Matrix.mul_assoc,
      h.X_full, Matrix.mul_assoc]
  X_time z := by
    apply h.cancel_X
    rw [← h.X_full, hr.X_time z, e, Matrix.smul_mul, Matrix.mul_smul]
    unfold Rotor.U
    rw [h.X_full]
  P_continuous := by
    obtain ⟨a,ha⟩ := h.π_split
    have law : R.P = (fun g => (Δπ * R'.P g) * a) := by
      ext g : 1
      rw [h.P_full, Matrix.mul_assoc, ha, Matrix.mul_one]
    rw [law]
    exact (continuous_const.matrix_mul hr.P_continuous).matrix_mul continuous_const
  P_one := h.P_one_of _ hr.P_one
  P_mul a b := by
    apply h.cancel_P
    rw [← h.P_full, hr.P_mul, ← Matrix.mul_assoc, h.P_full, Matrix.mul_assoc,
      h.P_full, Matrix.mul_assoc]

end Graft

/-! ## Assembling the local action -/

namespace Arith

variable {E : Type} [Field E] [NumberField E] [DecidableEq (Line E)]

open NumberField

/-- Matrices over restricted scalars. -/
def blocks {S : Type} [Field S] [Algebra ℚ_[p] S]
    (b : Basis J ℚ_[p] S) (A : Matrix D D S) : Matrix (D × J) (D × J) ℚ_[p] :=
  Matrix.of fun i j => Algebra.leftMulMatrix b (A i.1 j.1) i.2 j.2

variable {σ : E →ₐ[ℚ] QpBar p} {F : IntermediateField ℚ_[p] (QpBar p)}
  {π : Matrix J (Line E) ℤ_[p]} {b : Basis J ℚ_[p] F}

local notation "G" => AbsGal ℚ

lemma Focus.as_action (f : Focus σ F π b) (A : G →* Matrix D D (QpBar p))
    (P : G → Matrix (D × Twin E) (D × Twin E) ℤ_[p])
    (h : ∀ g i j,
      (A g i j, pr ℤ_[p] E * (P g).submatrix (Prod.mk i) (Prod.mk j)) ∈ closure (loci σ)) :
    let π' := π * pr ℤ_[p] E
    ∃ (B : G →* Matrix D D F)
      (Q : G → Matrix (D × J) (D × J) ℤ_[p]),
      (∀ g i j, (B g i j).val = A g i j) ∧
      (∀ g, (Q g).map (algebraMap ℤ_[p] ℚ_[p]) = blocks b (B g)) ∧
      (∀ g i j,
        π' * (P g).submatrix (Prod.mk i) (Prod.mk j) =
        (Q g).submatrix (Prod.mk i) (Prod.mk j) * π') := by
  choose y q ey eq e using fun g i j => f _ _ (h g i j)
  let B : G →* Matrix D D F :=
    { toFun g := of (y g)
      map_one' := by
        ext i j
        simp [ey, Matrix.one_apply]
        split <;> simp
      map_mul' a b := by
        ext i j
        simp [ey, Matrix.mul_apply] }
  refine ⟨B, fun g => of (fun i j => q g i.1 j.1 i.2 j.2), ey, fun g => ?_, fun g i j => ?_⟩
  · ext i j
    exact congrArg (fun M => M i.2 j.2) (eq g i.1 j.1)
  · rw [Matrix.mul_assoc, e, Matrix.mul_assoc]
    rfl

lemma XP.split {x : Matrix (Twin E) J ℝ} (hx : XP x) :
    ∃ B : Matrix J (Twin E) ℝ, B * x = 1 := by
  obtain ⟨a,h⟩ := hx.left
  exact ⟨a * pr ℝ E, by rw [Matrix.mul_assoc, h]⟩

lemma PP.split (hπ : PP π) :
    ∃ B : Matrix (Twin E) J ℤ_[p], (π * pr ℤ_[p] E) * B = 1 := by
  obtain ⟨a,h⟩ := hπ.right
  let i : Line E → Twin E := Prod.mk 0
  let s := (1 : Matrix (Twin E) (Twin E) ℤ_[p]).submatrix id i
  have hs : pr ℤ_[p] E * s = 1 := by
    unfold pr s
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul]
    exact Matrix.submatrix_one i (fun _ _ eq => congrArg Prod.snd eq)
  refine ⟨s * a, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pr _ _), hs, Matrix.one_mul, h]

end Arith

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
