module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Cord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Mink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Amber
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sound

/-!
# Solo transversality via separation

A Mink-separated pair of mode and
projection matrices becomes transverse for dock-paired tuples of
cohomology classes.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo
open Scale Studio

def AmberLaw : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    (R : Rates K) (A : Aura K) (h : A.Sound R)
    (p : ℕ) [Fact p.Prime] (I : Batch)
    {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
    {η : Matrix J L ℝ} {π : Matrix L J ℤ_[p]},
    Mink η π →
    Cross (h.dock p I) A.quay.Use (η.map ((h.coef I).comp (Aqp.const I))) (π.map (A.amber p I))

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
