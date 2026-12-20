module

public import OAI.NumberTheory.EllipticRank.Ambient.Host
public import OAI.NumberTheory.RankCircuits.DeskTheory.Harvest
public import OAI.NumberTheory.RankCircuits.Sharp.Target

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory

structure Score {K : Type} [Field K] [NumberField K] {S}
    (P : Setup K S) (K0 : ℝ) : Prop where
  laws : Laws P
  harvest : Harvest P
  packets : Sharp.Packets P (K0 / 100000000)

variable [Spectrum.WAPI]

/-- A uniform constant: `K0 / 10^8` works in the packet theorem at
all such hosts. See Fees. -/
def Uniform (K0 : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], (∃ i : K, i^2 = -1) →
    ∀ {d} (h : ConcertHost K d), Score h.desk.setup K0

end OAI.NumberTheory.EllipticRank.Casting
