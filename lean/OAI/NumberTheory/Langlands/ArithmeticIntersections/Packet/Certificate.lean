module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Energization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Triangle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TailBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Law.InterpolationAPI

/-!
# Energy output, with tail and restriction conclusions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

structure Certificate (N : Profile G → ℝ → ℝ → ℝ)
    (h : ℝ → Profile G → ℝ≥0∞) (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop where
  input (w) : ∃ c p, RecoveryInput w (h w) c p
  intercept_eq (f : Profile G) : f.Jordan → E f.signal = intercept N f
  tail : Tail N
  restriction (k : Profile G) (hk : k.Jordan) (d e : ℝ) :
    Wide N k d e → Law.Bound (intercept N) k d e

class Certification : Prop where
  certify
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {S : Space} (T : Stage G ℝ S) (hi : T.Indisc) :
    ∃ h E, T.Energized h E ∧ Certificate T.slots.number h E

theorem Certification.energization [Certification] : Energization where
  exists_energized T hi := by
    obtain ⟨h,E,e,_⟩ := certify T hi
    exact ⟨h,E,e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
