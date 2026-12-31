module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Dial
import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Schedule
import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.CatalogActors

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

public theorem dialAPI [Serre.Available.{0}] : DialAPI := by
  intro A P μ _ h
  obtain ⟨C, g, ok, F, w, ans⟩ := P.all_tasks h (id : Task μ → Task μ)
  exact ⟨C, g, ok, F.rect, ans.actors⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
