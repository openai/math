module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Text
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze

/-!
# Observation by reading an axis at all standard depths
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {E : Point} {J : Type}
  {F : Fabric E.R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] {η : ℝ} {A : Set ℕ} {M : Roll F J} {spin : F.Spin}

def gaze (x : ℕ) : Crown.Gaze E (Volume S η A M spin d) where
  ker δ := (view x δ).ker
  anti _ _ h := ker_view x h

lemma gaze_ker (x δ) :
    (gaze x : Crown.Gaze E (Volume S η A M spin d)).ker δ = (view x δ).ker := rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
