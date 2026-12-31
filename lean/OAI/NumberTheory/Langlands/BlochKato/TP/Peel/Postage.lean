module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Cover

/-!
# AV Peel: binary cut stamp

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Real place where we peel. -/
abbrev sky : Place ℚ := .infinite default

/-- Sky fee (signed). -/
def ink (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] : ℝ →ₗ[ℝ] Pole K where
  toFun := coin K sky
  map_add' _ _ := by simp [coin, add_smul]
  map_smul' _ _ := by simp [coin, smul_smul]

/-- Pole has the given sky entries. -/
def Stamp (a : Pole K) (f : ℝ) : Prop :=
  ∀ x : PinPoint, x.rational = sky → a.1 x = f

/-- Two separated seam pieces and licence to select. Only sky fee bounded.
First (left) piece is discarded. The 16 slack also lets us halve fees. -/
structure Coupon (A B : Profile K) (f : ℝ) : Prop where
  left : Gentle A
  right : Gentle B
  dry : A ⊓ B = 0
  nonneg : 0 ≤ f
  exists_postage : ∃ p : Pin, 0 ≤ p ∧
    (∀ x : PinPoint, x.rational = sky → p x ≤ f) ∧
    Shield ((16 : ℝ≥0) • A.dual) ((16 : ℝ≥0) • B.dual) p

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
