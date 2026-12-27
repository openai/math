module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.FrameDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Rung
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Primer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Macro

/-- Hodge grid with central amplification, uniform tame bounds. `Primer.frame`
propagates an activation seed to a grid by clipping a path to a chain of sharp
squares (Ad G.3–6). -/
theorem exists_frame (N : ℤ) (hN : 1 ≤ N) :
    ∃ C > (0 : ℝ), ∀ {I : Type} (e : Macro I), e.Dy →
      ∃ W, e.Frame N C W := by
    obtain ⟨P,hp,prime⟩ := exists_primer
    have hn : 0 < (N:ℝ) := by exact_mod_cast hN
    refine ⟨P + 6 + 100*N + 100, by positivity, fun e he => ?_⟩
    obtain ⟨_,_,_,p⟩ := prime e he
    exact p.frame hp N hN

end Macro

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
