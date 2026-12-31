module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Direction.Dye

/-!
# A payable stamp
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications Wall Collapse Lab
variable {r : Roster} {S : Shape r} {σ : Type} [Finite σ]
variable (Q : Counter S σ)

/-- A pitch angle for paying E, an eligible symbolic test, and
normal-symbol formula. -/
def Spark (H : σ → ℚ) (s : Q.desk.Script) (e : Q.E) :=
  (∃ c : ℝ, Q.Silver (Q.hor (c • qr H) - Q.desk.v e)) ∧
  Q.dir.Eligible s ∧ ∃ f : Q.E, (∃ n : ℕ, 0 < n ∧ e+f = n • Q.desk.top) ∧
    Q.dir.Dye s e f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

