module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.SeedClock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules.ClockUniform

/-! # Packing property supplies the clock comparison hypothesis -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open CategoryTheory

variable {k : Type} [Field k] {G : Ground} {A : Arena G}
  {g : Game G k} {s : Scores A g.R}
  {C : (g.stage (Context.free G.Z 1)).ClockSeed}

/-- The comparison hypothesis on any pair of unary substitutions.
Use with `ClockSeed.path`. -/
theorem Packs.compare [s.Play g.model] (hC : g.Packs s C)
    (h : g.OperatorRules s)
    {c} (u v : c ⟶ Context.free G.Z 1) :
    C.Packs (g.subst u) (g.subst v) where
  powers r _ hi _ hb := ⟨_, hC u r _ hi _ _ (fun _ => pow_mem hb _)
    (fun _ => by simp) (h.uniform_powers _)⟩
  cross r t z _ hi hz := by
    obtain ⟨_,hc,hg⟩ := h.uniform_unary t z
    exact ⟨_, hC u r _ hi _ _ hz hc hg⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
