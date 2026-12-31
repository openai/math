module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
public import OAI.NumberTheory.Langlands.ReadingGroup
public import OAI.NumberTheory.Langlands.Digit.Unfold

/-!
# Exact price for two digit packets

One `DigitPacket` consists of a list of digit rows with depths supported in
one octave, and a baseline. It is tested by holding the alphabet (digit group)
at a vertical origin and the baseline site, and testing the rows with baseline
depth added. The corresponding physical digit lattice is specified by the rows
on the octave, periodizing, then shifting.

`LocalScene.price_packet` gives the price of a pair with vertical translation.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ArithmeticGeometry.Langlands

open Digit

section
variable (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D]

/-- Tests in a digit packet. -/
structure DigitPacket where
  start : ℝ
  base : ℝ
  rows : List (Row p D)

end

section
variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]

namespace DigitPacket
variable (g : DigitPacket p D)

/-- Total depth for a row. -/
def depth (r : Row p D) (q : Plane) : ℝ :=
  g.base * q.re⁺ + if 0 < q.re then r.depth (-Real.log q.re) else 0

structure Valid : Prop where
  base_nonneg : 0 ≤ g.base
  nonneg : ∀ r ∈ g.rows, ∀ u, 0 ≤ r.depth u
  bounded : ∀ r ∈ g.rows, ∃ C, ∀ u, r.depth u ≤ C
  support : ∀ r ∈ g.rows, ∀ u ∉ Set.Ioc g.start (g.start + logP p), r.depth u = 0
  isDepth : ∀ r ∈ g.rows, IsDepth (g.depth r)

/-- Packet lattice. -/
def lattice : DShell p D :=
  delta g.base (periodize g.start (Digit.rows g.rows))

/-- Lattice at horizontal frequency. -/
def fromFreq (r : ℝ) : Raw p (DA p D) :=
  if 0 < r then g.lattice (-Real.log r) else std p _

end DigitPacket

variable {N : Type} [Nontrivial N]

namespace LocalScene
variable [VerticalSystem] [Finite D]

/-- Baseline readings and row tests on digit group. -/
def packet (c : LocalScene p N) (a : Apt N) (t : ℝ) (g : DigitPacket p D) :
    State c.D.data D :=
  c.D.record (0,t) id ⊔ c.D.record (a.atTime t g.base) id ⊔
  ⨆ r ∈ g.rows, c.test a t r.reading (g.depth r)

end LocalScene
end

namespace DigitPacket

class MeasLaw : Prop where
  ae_joint {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D]
      [PPower p D] {g g' : DigitPacket p D}
      (h : g.Valid) (h' : g'.Valid) (H : ℝ) :
    AEMeasurable
      (fun q : Plane => boxOut p (std p _)
        (g.fromFreq q.re ⊓ shift (H * q.im) (g'.fromFreq q.re)))
      ((Λ Plane).restrict {q : Plane | |q.re| ∈ Set.Ico (1 : ℝ) p})

export MeasLaw (ae_joint)

end DigitPacket

namespace LocalScene

class PacketLaws [semiOutParam VerticalSystem] : Prop where
  /-- Folded digit price (two packets). -/
  price_packet {p : ℕ} [Fact p.Prime] {N D : Type} [Nontrivial N]
      [AddCommGroup D] [Finite D]
      (c : LocalScene p N)
      [PPower p D] (a : Apt N) {g g' : DigitPacket p D}
      (h : g.Valid) (h' : g'.Valid) (H : ℝ) :
    (c.packet a 0 g ⊔ c.packet a H g').val.price =
    (∫⁻ q in {q : Plane | |q.re| ∈ Set.Ico (1 : ℝ) p},
      boxOut p (std p _) (g.fromFreq q.re ⊓ shift (H * q.im) (g'.fromFreq q.re))
      ∂Λ Plane : ℝ≥0∞)

export PacketLaws (price_packet)
end LocalScene

/-- Block: digit packets. -/
class PacketAPI [VerticalSystem] : Prop
  extends SaveAPI, LocalScene.PacketLaws, DigitPacket.MeasLaw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
