module
public import OAI.NumberTheory.EllipticRank.Gate.Space
public import OAI.NumberTheory.EllipticRank.Gate.Contract
public import OAI.NumberTheory.EllipticRank.Apex.Spirit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof

variable [Spectrum.WAPI]

/-- An estate/pressure Kit supporting sector activation. -/
structure Theater.House (t : Theater) where
  estate : Estate t.kit
  spirit {D Z : ℝ} (h : 0 < D) (k : 0 < Z) :
    Apex.Spirit (t.spaceAt h k)

theorem Theater.House.atSpace {t : Theater} (h : t.House) (r : Shard) :
    Apex.Spirit (t.space r) :=
  h.spirit _ _

/-- Target. For every script meeting the theater hypotheses, a structure
with price tables for every small ticket portfolio, satisfying Inventory
pricing requirements and the extra ARROW/plain commitments. -/
def Audience : Prop := ∀ (t : Script), t.toTheater.House → Booking t
