module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Weak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Comparison

/-!
# Honda functional equation criterion for elliptic curves
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Honda

open Common

theorem solution (E : EC ℚ) :
    ∃ (P : Palette E.toGS) (v : E.Lie), P.Tuned v ∧
      ∀ᶠ p in cofinite, ∀ t, MatchFactor E p t → P.Criterion v p t := by
  exact obtain_honda E

end BSD.Modular.Honda

end OAI.NumberTheory.BirchSwinnertonDyer
