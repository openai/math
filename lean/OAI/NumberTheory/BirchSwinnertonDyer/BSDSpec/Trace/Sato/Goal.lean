module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Sato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Exist
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Result

/-!
# Sato–Tate for abelian varieties
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato

public theorem goal : Goal canonical := by
  refine ⟨fun ℓ => ⟨BSD.Common.padicComplex ℓ⟩, ?_⟩
  intro K _ _ _ A η h
  let := choices K
  refine ⟨mark_exists A h η, ?_⟩
  intro m hn
  have : Nonempty (Fin m.n) := ⟨⟨0,hn⟩⟩
  refine ⟨hasLaw_of_box (m.fan h) (m.box h), ?_⟩
  intro D _ _ _ π ho
  exact hasLaw_of_box (m.fan_yoke h π ho) (m.box_yoke h π ho)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
