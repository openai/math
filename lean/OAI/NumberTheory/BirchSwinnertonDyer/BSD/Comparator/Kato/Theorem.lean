module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Cyclotomic

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

/-- Cyclotomic main conjecture. -/
public theorem main : BSDSpec.Kato.Theorem := by
  refine ⟨models, fun W _ m p => ?_⟩
  obtain ⟨E,h⟩ := bridge W m
  apply h p
  intro c Z S hs τ
  have hz := c.kato hs τ Z
  exact P8.carry hz (fun _ => Common.EC.system_generates c Z hz)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
