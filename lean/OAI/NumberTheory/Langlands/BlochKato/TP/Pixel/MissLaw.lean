module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.SpotLaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Rent
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.MarkProof

/-!
# Pixel: mark miss payments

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


variable (K) in
theorem missLaw [HaveSpray] : MissLaw K := by
  intro F _ _ g n h
  cases h with
  | anchor a _ ht =>
    have m : ¬ Spots a 0 F := by
      rintro ⟨_,_,_,y,_⟩
      change _ ∈ tsupport (0 : TimeGroup K → ℝ) at y
      simp at y
    obtain ⟨_,u,c,_⟩ := spot_cover g n.2 le_rfl m
    exact ⟨_,c,Prod.ext (inf_eq_left.mpr ht) (inf_eq_right.mpr u)⟩
  | coin v _ _ s =>
    obtain ⟨_,u,c⟩ := some_coin g v (coin_nonneg_iff.mp n)
    exact ⟨_,c, Off.coin_inf s u⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
