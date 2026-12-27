module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Theorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Spec.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Ports
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Results

/-!
# Joint Ports theorem
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports

public theorem throughout (B : Basin) {A} (h : Hosts B A) :
    Throughout (machine B) (archive B) A pantry (AnchorImpl.moorings B) compass
      (WaterProof.currents B.toContext) := by
  have hz : offsets B = 0 := by
    unfold offsets
    change _ = Offsets.mk (fun _ => 0) 0
    congr
    · funext _
      split <;> simp [B.degree_zero]
    · exact B.degree_zero _
  exact {
    toMorning := hz ▸ morning B h
    libra := P5.Libra.result B
    comparison := P5.Spec.comparison B
    projected := paperVIII B
  }

public theorem applies_end : Applies AtEnd := by
  intro B A h
  exact ⟨_,_,_,_,throughout B h⟩

public theorem ports : Theorem :=
  applies_end.event

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
