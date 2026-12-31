module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Carrier

/-!
# Secant lemma interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]

class SecantLaws (A : Slots G ι S) : Prop where
  carrier_of_carried (h : A.Scene) {e W} (hw : A.Invariant e W)
    {P Q : Chart G ι} {F : MP G ι} {Y} (hy : (A.obj Q).Has Y)
    (hq : 0 < Q.width) (he : Q.width < e)
    (hpq : P.wire ≠ Q.wire) (hpy : Apart P Y) (hp : P.width = e)
    (hf : F.mass = Q.width)
    (hc : A.Carried W P Q F Y) :
    A.Carrier e W Q Y
  carrier_divisor (h : A.Scene) {e W} {D : A.Divisor}
    (hle : ∀ P : Chart G ι, P.width = e → W P ≤ D P)
    {Q : Chart G ι} (hq : D.deg < Q.width) (he : Q.width < e) :
    A.Carrier e W Q (D Q)
  secant (h : A.Scene) {e W} (hw : A.Invariant e W)
    {t : ℝ} (ht : 0 < t) (he : t < e)
    (hk : A.carryInf e W t < t)
    (ha : ∀ l < t - A.carryInf e W t, ∃ F : MP G ι,
      l < F.mass ∧ F.mass < t - A.carryInf e W t ∧ A.Avoids e W t F) :
    ∃ D, A.Hull e W t D
  secant_under (h : A.Scene) {e W} (hw : A.Invariant e W)
    {D : A.Divisor} (hle : ∀ P : Chart G ι, P.width = e → W P ≤ D P)
    {t : ℝ} (ht : D.deg < t) (hr : D.deg < e - t) :
    ∃ D', D' ≤ D ∧ A.Hull e W t D'
  support_criterion (h : A.Scene) {e W} (hw : A.Invariant e W)
    {c : ℝ} (hc : 0 ≤ c) (he : c < e)
    (hs : ∀ P : Chart G ι, P.width = e → (A.obj P).size (W P) = c)
    (ht : ∀ b > c, ∃ t, c < t ∧ t < b ∧ t < e ∧ A.carryInf e W t < t) :
    ∃ D : A.Divisor, D.deg = c ∧ ∀ P : Chart G ι, P.width = e → D P = W P

namespace Scene
export SecantLaws (carrier_of_carried carrier_divisor secant secant_under support_criterion)
end Scene

end Slots

class SecantTheory [Zoom] [ZoomGeometry] : Prop where
  all {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G] [Uncountable ι]
    {S : Space} (A : Slots G ι S) : A.SecantLaws

attribute [instance low] SecantTheory.all

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
