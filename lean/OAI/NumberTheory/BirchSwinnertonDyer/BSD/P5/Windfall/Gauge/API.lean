module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Meter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge.Office


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge

open _root_.CategoryTheory CategoryTheory

open P4 Transfer

theorem makes (C : Context) (P : Primary) (hp : P.Low) : ∃ K, Workshop C P K := by
  exact ⟨_, workshop C P hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge
