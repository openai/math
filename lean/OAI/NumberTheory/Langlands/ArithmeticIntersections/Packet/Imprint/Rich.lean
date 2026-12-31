module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rich
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Certificate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Book.Aligned
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Alignment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Decode
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.InterpolationClosure

/-! Producing a Book and reading the formula on it. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint

open scoped ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]

theorem aligned_of_rich [Certification] [Stabilization] {S : Space} (T : Stage G ℝ S)
    {h : ℝ → Profile G → ℝ≥0∞} {E : (TimeGroup G → ℝ) → ℝ≥0∞}
    (r : T.Rich) (indisc : T.Indisc) (e : T.Energized h E) :
    ∃ B : Book G, B.Aligned ∧ B.Reads h E T.slots.number := by
  obtain ⟨B,F,slot,price⟩ := embedded T r indisc
  let k : B.Decode T.slots := ⟨F,slot⟩
  have s := (Stabilization.priced T indisc).seams
  have a : B.Aligned := B.aligned_of_embedding F fun p f => ⟨_, slot p f⟩
  refine ⟨B, a, ?_, fun P Q => k.triangle P Q s, s.market, ?_⟩
  · intro j p b hb f
    rw [price, ← p.size_eq]
    exact e.cost_eq _ _ _ hb _
  · obtain ⟨h',E',e',cert⟩ := Certification.certify T indisc
    intro f j
    obtain ⟨n,hn⟩ := exists_nat_gt f.mass
    let p : Pack := ⟨n+1, default⟩
    have fit : f.mass < p.size := by
      simpa [p, Pack.size, Pack.width, levelWidth] using
        (show f.mass < n + (1 : ℝ) by linarith)
    have eq := (e.slot_eq 0 p f).symm.trans (e'.slot_eq 0 p f)
    rw [e.affine _ _ fit,e'.affine _ _ fit, energyHeight, energyHeight,
      ENNReal.add_right_inj ENNReal.ofReal_ne_top] at eq
    exact eq.trans (cert.intercept_eq _ j)

theorem letter_of_rich [Certification] [Stabilization] {S : Space} (T : Stage G ℝ S)
    {h : ℝ → Profile G → ℝ≥0∞} {E : (TimeGroup G → ℝ) → ℝ≥0∞}
    (r : T.Rich) (indisc : T.Indisc) (e : T.Energized h E) :
    ∃ (B : Book G), ∃ N, B.Reads h E N := by
  obtain ⟨B, -, k⟩ := aligned_of_rich T r indisc e
  exact ⟨B, _, k⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint
