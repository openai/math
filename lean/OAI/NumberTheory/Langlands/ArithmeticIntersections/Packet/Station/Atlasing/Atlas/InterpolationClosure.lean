module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Atlas.Sane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Receipt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction.StabilizeClosure

/-!
# Cost and energy law of every Book
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Atlas

open Langlands

open Imprint

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (B : Book G)

open scoped ENNReal

/-- The price law in `Imprint.ExistsBook` for a given Book. -/
def Pricing (h : ℝ → Profile G → ℝ≥0∞) : Prop :=
  ∀ (j : ℝ) (p : PacketName) (b : MP G ℝ)
    (_ : ∀ i ∈ b.support, i < j) (f : Profile G),
    B.gauge j (B.slot p (b + Finsupp.single j f)) = h (p.width - b.mass) f

theorem cost {T h E} (r : (site B).Formula T h E) : Pricing B h := by
  intro j p b hb f
  obtain ⟨n, g, hn, rfl⟩ := orbit p
  have hw : (g • packet n).width = stationSize n := width n
  rw [hw, B.slot_smul]
  refine ((B.gauge j).val_smul g (B.slot _ _)).trans ?_
  let p : Pack := ⟨n, default⟩
  refine ((realm B).price_load (supports B n _) (B.gauge j) T p.wire.place).trans ?_
  rw [size]
  exact r.cost j p hn b hb f

/-- Receipt with actual Book prices. -/
theorem read [T2Space G] [SecondCountableTopology G] :
    ∃ T N h E, (site B).Receipt T N h E ∧ Pricing B h := by
  let T := (realm B).kit.stabilize
  obtain ⟨_, _, _, r⟩ := (site B).receipt (mds B) T (indisc B T)
  exact ⟨T, _, _, _, r, cost B r.toFormula⟩

end Atlas
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
