module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Mer

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n n' : ℕ}

/-- Restrict to thinner curve. -/
abbrev thin (h : n' ≤ n) (E : (P.D n).TB ι) : (P.D n').TB ι :=
  E.pull (P.X.thickIncl P.F.x h)

lemma neutral_thin (h : n' ≤ n) {E : (P.D n).TB ι} (hE : E.Neutral) :
    (P.thin h E).Neutral :=
  hE.pull _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
