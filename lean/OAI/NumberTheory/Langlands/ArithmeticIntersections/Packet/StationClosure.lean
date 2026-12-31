module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.InterpolationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Invoice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PowerClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.LensApply
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.RunExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.RunIndisc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakDLOVia
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrepClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction.StabilizeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.Expand

/-!
# P1 abstract stabilization

End-to-end theorems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

attribute [local instance] power weakDLOVia prepTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {K : WordKit}

namespace Station

/-- Results over new epoch orders; no provenance requirement. -/
theorem receipt {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (B : Station G ι K) (m : B.MDS) (T : K.Stabilization) (h : B.Indisc T) :
    ∃ N k E, B.Receipt T N k E := by
  obtain ⟨_,_,_,_,r⟩ := B.invoice m T h
  exact ⟨_,_,_,r⟩

/-- Passage exists. -/
theorem stamp (A : Station G ℤ K) (m : A.MDS) (ι : Type)
    [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι] :
    A.Stamped ι := by
  obtain ⟨P,hp⟩ := exists_ramsey ι
  obtain ⟨L,B,⟨R⟩⟩ := A.exists_run P
  let T := L.stabilize
  exact ⟨P,L,B,T,⟨R⟩,R.mds m,R.indisc hp T,B.receipt (R.mds m) T (R.indisc hp T)⟩

theorem stabilization_station : Theorem := assemble

end Station

namespace Elementary

/-- From elementary slot presentation to full interpolation and all outcomes. -/
theorem stamped (I : Input G ℤ K) :
    ∃ A, Expansion I A ∧ A.Prep ∧ A.MDS ∧
      ∀ (ι : Type) [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι], A.Stamped ι := by
  obtain ⟨A,he,hp⟩ := expand I
  have m := A.interpolation hp
  exact ⟨A,he,hp,m,fun ι _ _ _ _ => A.stamp m ι⟩

end Elementary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
