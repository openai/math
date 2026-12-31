module

public import OAI.NumberTheory.Langlands.AR.Hom
public import OAI.NumberTheory.Langlands.AR.Stationary

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ} {R S : AR n}

/-- Compatibility with stationarity is only required on subobjects. -/
def Hom.Clocks (F : Hom R S) (r : R.Stationary) (s : S.Stationary) : Prop :=
  ∀ v X t a b (U : Sb (R.win v X a b)),
    F.winSub v ((r.clock v X).move t U) = (s.clock v (F.row X)).move t (F.winSub v U)

end OAI.NumberTheory.Langlands.AR
