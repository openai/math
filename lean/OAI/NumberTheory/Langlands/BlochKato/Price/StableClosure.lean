module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Stabilization.Stable
import OAI.NumberTheory.Langlands.BlochKato.Price.Venue.MatrixDisplay
import OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Display.DisplayEquiv

/-! # Stabilization theorem -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

theorem stabilization : Stabilization := by
  constructor
  intro O _ C
  let S := Venue.Port.display C
  let u : S.site.Frame := Venue.Port.frame C
  exact ⟨S.site, u, S.tfun u, S.linear u, S.equiv u⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
