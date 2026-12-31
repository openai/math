module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Seal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Vessel

/-!
# Pixel: away sealing

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Light Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


lemma dry_miss {v : Place ℚ} {F G : Profile K}
    (h : ¬ Contact v F G) : Dry F G := by
  obtain ⟨x,e⟩ := (PlacePt.label K (.id ℚ)).surjective v
  intro z f g
  exact h ⟨x,e,z,z,f,g,by simp⟩

theorem sealLaw (R : Rates K) [R.Valid] : SealLaw R := by
  intro P F G v p f g h
  have d := dry_miss h
  obtain ⟨y,n,b,c⟩ := dry_gentle R f g d
  refine ⟨_,Off.of (by simpa using n) ?_, b.web p f g d n R⟩
  intro x e
  exact of_not_not fun ne => h (e ▸ c x ne)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
