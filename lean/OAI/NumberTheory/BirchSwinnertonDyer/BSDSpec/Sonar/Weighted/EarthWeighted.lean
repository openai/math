module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Weighted.SonarWeighted
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Earth.Cast
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.MomentSquares
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.Independence

/-! # Two weighted count products -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Weighted

open Abelian Earth

theorem goal : Goal := by
  intro K _ _ A h
  have k := strong K A h
  have i := independence K A h
  obtain ⟨X⟩ := k.data
  have p := i.B X ▸ k.positive X
  have l := i.B X ▸ k.formula X _ ((i.euler _).mpr rfl)
  have HS := correct_one_past h (Trace.Moment.squares_log A h)
  exact ⟨finite_tick, result h cap_past HS p l, result h cap_past (correct_two h) p l⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Weighted
