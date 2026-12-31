module

public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.DG.MoritaProof
import OAI.NumberTheory.Langlands.DG.Verd.YRoof

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


theorem roofLawProof : RoofLaw := by
  have := moritaLawProof
  constructor
  intro C st neg
  apply Verd.fractions (C.triCat.thick_isThick neg) (C.quotient neg) (C.quotient_gen neg)
    (TriCat.thick_kills (C.quotient neg).exact (C.quotient_kills neg)) (C.quotient_qff neg vec)
  intro Y h
  obtain ⟨G,rfl⟩ := C.quotient_desc neg Y (fun X p => h X (C.triCat.le_thick neg X p))
  exact ⟨G,⟨.refl _⟩⟩

end OAI.NumberTheory.Langlands.DG
