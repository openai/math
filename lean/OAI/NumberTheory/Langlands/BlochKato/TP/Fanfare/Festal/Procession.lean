module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FanfareSummon
public import OAI.NumberTheory.Langlands.BlochKato.TP.EuchreLower
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Solos

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare

open Crown FRep Filter

variable {K : Type} [Group K] [TopologicalSpace K]
    {p : ℕ} [Fact p.Prime]
    {D I S d : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype d]

variable (H : HilbRep (TimeGroup K))

variable [GalCompact K] [Stabilizers K] [PeriodRings]
    {c : Cargo K p D I d}

/-- Credentials for the campaign, including the saturation ceiling and
the plus term. -/
structure Festal (m : S → Mode c (D × Fin 2)) (t : Toy 2) (u : Toy p) (r : ℕ) :
    Prop where
  legal : c.Legal.{0}
  two : t.Legal.{0}
  other : u.Legal.{0}
  seed : c.ink.Seed archSpot r
  solos : Solos m
  full : Fintype.card S * Fintype.card (D × Fin 2) = Fintype.card (D × I)
  born : c.χ.Born H c.q.proj
  ceiling : Ceiling c t u r (2 * altitude (pRep legal.sound.globalRep))
  ok : TateOK 2
  cRel : c.wing.Relevant
  tRel : t.wing.Relevant
  flutters : Flutters (pRep legal.sound.globalRep)
  ht : 2 * altitude (pRep legal.sound.globalRep) ≤ total m
  plus : r = TP.dPlus (pRep legal.sound.globalRep)

end OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare
