module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Eval

/-!
# Uniform geometric gap

Fix a board (surface with two sets of marks and a Frobenius), then
sufficiently high thickness, a graph twist, and a bound on slots.
We produce uniform margins, corner width and rank test.

For vacuum and charged data obeying stated geometric conditions, we get a
strict score gap controlled solely by the positive section density of
the vacuum. We also have detection of meromorphic data by the W corners.
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open _root_.AlgebraicGeometry BFlag Surf Detection

variable {k : Type} [Field k] [IsAlgClosed k] {d q : ℕ} (B : Board k d q)

structure GeometricGap (A T : ℕ) (c : ℤ) (b w : ℕ)
    (test : Test (Band k (Mark d) (q*A) w) q) : Prop where
  detect {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℤ) (hm : Margins b m)
    (E : (B.D (q*A)).TB ι) (e : B.Bounded c E) :
    B.WDetect m w E ∧ B.WDetect m w (B.more T E)
  gap {ρ : ℝ} (pos : 0 < ρ)
    {ι₀ ι : Type} [Fintype ι₀] [DecidableEq ι₀] [Nonempty ι₀]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m₀ : ι₀ → ℤ) (m : ι → ℤ) (hm₀ : Margins b m₀) (mm : Matching m₀ m)
    (E₀ : (B.D (q*A)).TB ι₀) (E : Pos q → (B.D (q*A)).TB ι)
    (vac : B.VacuumBase A c ρ E₀) (eval : B.EvalGood A T E₀)
    (chg : B.ChargedData A c E) (better : B.Ahead A T E₀ E) :
    test.score (fun i => B.slot T m w (E i)) + ρ^(q+1) ≤
    test.score (fun _ => B.slot T m₀ w E₀)

class GeometricGapLaw : Prop where
  gap {k : Type} [Field k] [IsAlgClosed k] {d q : ℕ} (B : Board k d q) :
    ∃ A₀, ∀ A ≥ A₀, ∀ T c, ∃ b w, 0 < b ∧ b + 1 + q*A ≤ w ∧
      ∃ test, B.GeometricGap A T c b w test

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
