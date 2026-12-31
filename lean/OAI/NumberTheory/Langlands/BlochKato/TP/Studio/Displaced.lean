module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.MaskCost
public import OAI.NumberTheory.Langlands.GaloisConjugations

/-!
# The displacement-color guard

Primitive two-seam budget, used to pay both coarse masks and sharp Kummer masks.
At finite places count each displacement color once, charging its contact.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

structure Displaced (e f : Seam K) (F : GField) (s : Finset F.G) : Prop where
  avoids : 1 ∉ s
  mem {x y} : e x ≠ 0 → f y ≠ 0 → color K F x * (color K F y)⁻¹ ∈ s

structure DisplacementFee (F : GField) (s : Finset F.G) (t : ℝ) (g : Pin) : Prop where
  nonneg : 0 ≤ g
  finite {x : PinPoint} {v : FinPlace F} : x.place F.toLField = .finite v →
    t * ∑ σ ∈ s, v.contact σ ≤ g x
  infinite {x : PinPoint} {v} : x.place F.toLField = .infinite v →
    (∃ c ∈ s, c ∈ conjugations F) → 2 * t ≤ g x

variable [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]

structure DisplacementGuard (A : Fabric R (Paint K)) : Prop where
  guard {i j : ℕ} (hij : i ≠ j) {e f : Seam K} {l h a b : ℝ} (he : e.Sash l h a)
    (hf : f.Sash l h b) {F : GField} {s : Finset F.G} (hs : Displaced e f F s)
    {g : Pin} (hg : DisplacementFee F s (a+b) g) :
    A.Guard {seam i j e, seam i j f} (mark i (Pole.pin K g))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
