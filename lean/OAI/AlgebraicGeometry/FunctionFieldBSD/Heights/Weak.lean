module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Weak Mordell–Weil over the punctured line. -/
class WeakMW : Prop where
  finite (p : ℕ) [Fact p.Prime] (A : AGp (Sp (La.G p))) (h : A.AbVar) :
    ∃ n : ℕ, 2 ≤ n ∧ Finite (A.ratPt ⧸ (nsmulAddMonoidHom (α := A.ratPt) n).range)

end OAI.AlgebraicGeometry.FunctionFieldBSD
