module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Descent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Cut.DoubleDescent

/-!
# Power-bounded descent policies

For reduction of ordinary-chart presentations in Paper 3,
including the unary case (also in Paper 2).
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open CategoryTheory Sites Context Forms HeckeLFunctions

variable {k : Type} [Field k] {G : Ground} {g : Game G k}

public lemma policy_stack {c} (α : Deco.Family (g.stack c))
    (ha : (α.dec (g.origin c)).pb = ⊤) : Lift.Policy α (.id _) (g.origin c) :=
  Lift.Policy.of_row _ ha (g.stage c).recordChart.rowChart

public lemma policy_power [(g.curve false).TubeLaw] (hp : g.Playable)
    {n : ℕ} (α : Deco.Family ((g.curve false).stage true (free G.Z n)))
    (ha : (α.dec (g.board false true (free G.Z n))).pb = ⊤)
    (Q : g.Cut (Bunch.double G.Z n).c) (hker : Q.ker = g.clusterIdeal (Bunch.double G.Z n))
    (hb : (α.dec Q.hub).pb = ⊤) :
    Lift.Policy α (g.relaxStage true _) (g.board true true (free G.Z n)) where
  pb := ha
  reaches X := ⟨g.hit X⟩
  descends _ he _ hx := Q.descends_double hker hp he
    (fun _ => (hx _ ha _ (𝟙 _)).trans (rsec_id ..))
    (g.subst _).nonempty_record.some (g.subst _).nonempty_record.some
    (hx _ hb _ _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
