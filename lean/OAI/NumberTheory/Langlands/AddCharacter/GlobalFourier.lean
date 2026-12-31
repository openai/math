module

public import OAI.NumberTheory.Langlands.GlobalCharacter
public import OAI.NumberTheory.Langlands.Adele.Haar

/-!
# Adelic Fourier transform
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.AddCharacter

variable {K : Type} [Field K] [NumberField K]

/-- Adelic (scalar) Fourier transform. -/
def fourierGlobal (ψ : AddCharacter (Adele K)) :
    (Adele K → ℂ) → Adele K → ℂ :=
  ψ.fourierWith (Adele.haar K)

/-- Adelic (vector) Fourier transform. -/
def fourierGlobalVec {ι : Type*} [Fintype ι] (ψ : AddCharacter (Adele K)) :
    ((ι → Adele K) → ℂ) → (ι → Adele K) → ℂ :=
  ψ.fourierVecWith (Measure.pi fun _ => Adele.haar K)

end OAI.NumberTheory.Langlands.AddCharacter
