module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog

/-!
# Pixel: interface to Frame guards

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Single stamp or seam in the direction (i,j). -/
inductive Ticket (i j : ℕ) : Paint K → EdgeFee K → Prop where
  | left {a : Pole K} (ha : 0 ≤ a) :
      Ticket i j (mark i a) (0, Pi.single false a)
  | right {b : Pole K} (hb : 0 ≤ b) :
      Ticket i j (mark j b) (0, Pi.single true b)
  | seam {p : Seam K} {F : Profile K} (hp : 0 ≤ p)
      (he : ∀ z, F z = p z) (hF : Gentle F) :
      Ticket i j (seam i j p) (F, 0)

/-- Eligible geometry for the guard with targets a,b (order matters)
and source c. Packaged to expose all hypotheses needed for the uniform
high-width comparisons (threshold after R given). -/
def Eligible (a b c : Paint K) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ A B C : EdgeFee K, Ticket i j a A ∧ Ticket i j b B ∧ Ticket i j c C ∧
    ∀ R : Rates K, ∃ r, R.catalog.PulseGuard A B C r

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
