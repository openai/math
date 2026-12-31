module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Wheel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Bite
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.PolyRoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library

/-! # Star cube interface -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
open Studio

/-- Star cube input for compact comparison. -/
class Gear : Prop where
  power {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      {E : Point} {F : Fabric E.R (Paint K)} {P b ν} :
    Wheel F P b ν → StarPower F b ν ∧ PolyRoom F b ∧ Bite F b ν
  cubes {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      {E : Point} {F : Coef → Fabric E.R (Paint K)} {W : Nominal E.R}
      {B : Album W} {A : Affix F B} {L : B.Library} {b : ℕ → ℝ} :
    A.Credible → L.Book →
      (∀ M : Coef, ∃ P ν, Wheel (F M) P b ν) → L.Cubes b

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
