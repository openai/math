module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Large
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mix
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Environment.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Genuine

/-!
# The Center output
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Center

open ArithmeticGeometry.Langlands

open TP.Script ED Join

variable [Division] [TorsionData]
variable {K d : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [Fintype d]

/-- A coherent environment on which all pair costs project. -/
def Encore (L : LAND.Region) (R : Rates K) (χ : Chime K d) : Prop :=
  ∃ (b : Piers (BigPole K)) (E : Environment (BigPole K) (d → GaussRat)),
    (∀ p, b.mass p = Poles.width p) ∧ (∀ c, b.pin c = BigPole.pin K c) ∧
      E.Ready L b χ.weight ∧ E.Genuine R.catalog (R.mix χ) Pole.large

end OAI.NumberTheory.Langlands.BlochKato.TP.Center
