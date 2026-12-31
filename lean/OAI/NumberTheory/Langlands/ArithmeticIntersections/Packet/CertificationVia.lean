module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Certificate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TailAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SectionTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Detection
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Alike
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StageSat

/-!
# Assembling Certification before invoking closures
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology


theorem certifyVia
    [Law.Theory.{0}] [RecoveryTheory.{0}] [TailTheory] [SatTheory]
    [SectionTheory] [Detection] [Stabilization] [RankQuotients.{0}]
    [Space.ULExists] : Certification := by
  have := flatIso_of_detection
  constructor
  intro G _ _ _ _ _ _ _ _ S T hi
  obtain ⟨R, ⟨Q⟩⟩ := S.exists_diag_omega
  have s := T.ul_sat Q
  have p := Stabilization.priced (T.ul Q) (T.ul_indisc _ hi)
  have c := Rows.certify_sat p s (Rows.alike p.seams s)
  simpa only [T.energized_ul, T.ul_number] using c

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
