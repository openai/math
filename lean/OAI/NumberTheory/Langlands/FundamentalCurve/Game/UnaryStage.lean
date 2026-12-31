module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.UnaryLocalizes

/-! # Unary context -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2

private theorem one_ext (i j : Fin (C₁).n) : i = j :=
  Subsingleton.elim (α := Fin 1) i j

namespace OperatorRules
variable (h : g.OperatorRules s)
include h

/-- The unary context is a unary shadow stage. -/
theorem single_stage : (g.stage C₁).Unary s (fun z _ => z) where
  pose_bijective :=
    ⟨fun _ _ e => congrFun e 0, fun p => ⟨p 0, funext fun i => congrArg p (one_ext 0 i)⟩⟩
  bg_iff {f I} := by
    refine ⟨fun hf => ⟨(h.covariant hf).strict _, (g.stage _).valid hf _, fun z => ?_⟩, ?_⟩
    · rw [← (h.covariant hf).equivariant]
      exact congrArg f (funext fun _ => (one_mul z).symm)
    · rintro ⟨st, w, e⟩
      let l : Label C₁ := ⟨0,1⟩
      have ef : (fun p => s.tr (l.eval p) (f (fun _ => 1))) = f := by
        funext p
        rw [← e]
        congr 1
        exact funext fun i => (one_mul (p 0)).trans (congrArg p (one_ext 0 i))
      exact ef ▸ h.unary l w st

theorem single_localizes [G.Top] [A.Top] [s.Play g.model] [s.Gates g.model] :
    (g.stage C₁).Localizes 1 s :=
  h.single_stage.localizes

end OperatorRules
end OAI.NumberTheory.Langlands.FundamentalCurve.Game
