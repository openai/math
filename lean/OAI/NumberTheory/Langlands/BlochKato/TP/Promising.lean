module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Chime.Realized
public import OAI.NumberTheory.Langlands.EdgeTower
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Orbiter
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave

/-!
# Epic launch pad

Existence of a level tower equipped with orbits responding to
height-realized spectral markers.

This is an intermediate existential on the way to proving
the TP assertions. It needn't hold for an arbitrary tower;
the construction takes advantage of choosing a safe region.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open FundamentalCurve ED

def Promising [Division] [HaveContact] [HavePrimeDistribution]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid] [T.rates.Valid] : Prop :=
  ∀ {d : Type} [Fintype d] (χ : Chime T.K d),
    χ.Realized T → χ.Sound → χ.Spare → Launch.Orbiter T.rates χ

def PAD [Division] : Prop :=
  ∃ (_ : HaveContact) (_ : HavePrimeDistribution) (B : Base) (_ : B.Valid)
    (T : Tower B) (_ : T.Valid) (_ : T.rates.Valid), Promising T

end OAI.NumberTheory.Langlands.BlochKato.TP
