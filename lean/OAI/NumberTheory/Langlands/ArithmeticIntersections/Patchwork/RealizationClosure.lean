module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SceneFilm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film.FilmProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.ForTariff.TariffProof

/-! Closure module for the Patchwork chart interfaces. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

universe u

theorem filmWorks : Film.Works.{u} := by
  exact fun hv => hv.results

theorem tariffWorks : Measurements.Scene.TariffWorks := by
  exact fun hp => hp.lawful

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
