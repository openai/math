module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.DivideMesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FullSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Cheap.Cheap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Recover.Recover


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

variable {K : Type} [Fintype K] [DecidableEq K]
    {P : K → Pencil} [∀ i, (P i).IsArith]
    (c : Factorial) (X : Rectangle K) {t : Twist P} {L : ℝ}

/-- The cleared multiplication image lies in every test, in the chosen
enlarged context. -/
lemma mu_test (h : t.fee ≤ L) (T : Test P) :
    ∀ᶠ F in atTop,
      imageSubobject (mu c F X (X + t.enlarge L) t) ≤
        (T.expr.eval (leaf P c F _)).level (T.threshold t L) := by
  exact Cheap.mu_test c X h T

/-- Finite tests cut out at most the volume (up to any fixed excess). -/
lemma mu_close (full : ∀ i, (P i).IsFull) (h : t.fee ≤ L)
    (hx : 0 ≤ X.2) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Finset (Test P),
      ∀ᶠ F in atTop,
        size (⨅ T ∈ A, (T.expr.eval (leaf P c F (X + t.enlarge L))).level (T.threshold t L)) ≤
          X.vol + ε := by
  exact Recover.mu_close c X full h hx he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
