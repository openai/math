module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog

/-!
# Light: finite seam packets on which to stitch

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


/-- Finite packet of thinned seams `F` inside a larger seam `P`, with fee payable
on `side` (false = x), and bill bound r. A seam may be empty; its tag still
lies in P-positive (not necessarily F-positive). -/
structure Comb (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] where
  I : Type
  [fin : Fintype I]
  P : Profile K
  F : I → Profile K
  tag : I → TimeGroup K
  side : Bool
  fee : Pin
  r : ℝ

attribute [instance] Comb.fin

namespace Comb

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (c : Comb K)

def loss : ℝ := max (c.P.mass - ∑ i, (c.F i).mass) (c.P.moment - ∑ i, (c.F i).moment)

def Sampled (α : TimeGroup K → ℝ) (δ : ℝ) : Prop :=
  ∀ i z, 0 < c.F i z → |α z - α (c.tag i)| ≤ δ

def bill : Bool → Pole K := Pi.single c.side (Pole.pin K c.fee)

end Comb

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Comb.OK (c : Comb K) (R : Rates K) : Prop where
  nonneg : 0 ≤ c.r
  large : R.Rated c.P c.r
  small (i) : R.Rated (c.F i) c.r
  pos (i) : 0 < c.P (c.tag i)
  le (i) : c.F i ≤ c.P
  sep : Pairwise fun i j => Disjoint (tsupport (c.F i)) (tsupport (c.F j))
  fee : 0 ≤ c.fee
  width : Pin.width c.fee ≤ c.r

  split (i) : ∃ H : Profile K, Gentle H ∧ (∀ j ≠ i, c.F j ≤ H) ∧
    R.catalog.PulseGuard (c.F i, 0) (H, 0) (0, c.bill) c.r

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
