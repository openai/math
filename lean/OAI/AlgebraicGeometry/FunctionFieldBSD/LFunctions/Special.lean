module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.DualAbelianFamily
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Line
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.L

/-! # Auxiliary interfaces for the incomplete L-function -/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Rationality on G_m. -/
class GmRational : Prop where
  rational (p : ℕ) [Fact p.Prime] (f : Family (Line.win p)) :
    ∃ L, IsL p f.A L

/-- Positivity on G_m. -/
class GmSign : Prop where
  positive (p : ℕ) [Fact p.Prime] {A : AGp (Sp (La.G p))}
    (hA : A.AbVar) {L : PolyFrac ℚ} (hL : IsL p A L)
    {r : ℤ} {a : ℚ} (hr : L.IsLead r a) : 0 < a

end OAI.AlgebraicGeometry.FunctionFieldBSD
