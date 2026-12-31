module

public import OAI.NumberTheory.Langlands.ED.Mix.MixKernel
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.Landing

/-!
# Recovery of a two-pencil kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open Filter Topology

variable [Division]

/-- Degree at the negative mixed width. -/
def bill {S : Arith} (s : Scalar S) (neg : Bool) (A B : Diagram Unit S.B) : ℝ :=
  bdeg (A 0) * brank (B 0) + brank (A 0) * bdeg (B 0) -
  2 * (brank (A 0) * brank (B 0)) * ((gram A 1 1).re + (gram B 1 1).re +
    (if neg then -2 else 2) * (s.pair A B 1 1).re)

class LandsAPI : Prop where
  test {neg} (t : Test neg) {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S} {s : Scalar S} (hs : s.Valid)
    {X Y : ∀ i, RelDiagram Unit (R i)} {A B : Diagram Unit S.B} :
    Lands p X A → Lands p Y B → s.Horizontal A → s.Horizontal B →
      Tendsto (fun i => t.rank (X i) (Y i)) U.f (𝓝 (brank (A 0) * brank (B 0))) ∧
      Tendsto (fun i => t.degree (X i) (Y i)) U.f (𝓝 (bill s neg A B : EReal))

end OAI.NumberTheory.Langlands.ED.Mix
