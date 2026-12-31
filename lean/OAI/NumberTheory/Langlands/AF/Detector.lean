module

public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.Law.Pair
public import OAI.NumberTheory.Langlands.ActionA.Measured

/-!
Detecting law equality on a subfamily of parameters.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open Law

variable {K P : Ac.{0}} [Tensor K] [Abel K] [Measured K]

/-- Every format comes from the functor after amplification. -/
def FormatCofinal (i : AF P K) : Prop :=
  ∀ (n : ℕ) (p : Fmt K (Fin n)), ∃ (a : K) (q : Fmt P (Fin n)),
    0 < len K a ∧ Nonempty (Fmt.Iso (p.map (tRight a)) (q.map i))

/-- Parameters in the family suffice to detect equality of laws. -/
def Detects (i : AF P K) : Prop :=
  ∀ ⦃C D E : Ac.{0}⦄ [Abel D] [Measured D] [Abel E] [Measured E]
    ⦃S : ActionA D K⦄ ⦃T : ActionA E K⦄ (_ : S.IsMeasured) (_ : T.IsMeasured)
    ⦃f : AF C D⦄ ⦃g : AF C E⦄,
    S.law.pullBoth f i = T.law.pullBoth g i →
    S.law.pull f = T.law.pull g

end OAI.NumberTheory.Langlands.AF
