module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seeded
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Lace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuCovariance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Comparable.MenuComparable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BandBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Seed estimates imply covariance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

namespace Slots

variable {A : Slots G ι S} {P Q : Chart G ι}

theorem Law.lace {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G}
    {m : α → ℝ} {b : Band l z f m} {p : Prop} (h : A.Law P Q b p) :
    A.Lace P Q b (fun a => A.tri P Q (f a)) p :=
  ⟨h, fun _ => A.has_tri ..⟩

theorem Mobile.tri_support (h : A.Mobile) (P Q : Chart G ι) (f) :
    Supports {P.wire, Q.wire} (A.tri P Q f) :=
  Supports.tri h (P.supports.mono (by simp)) (Q.supports.mono (by simp)) _

theorem Seeded.covariant [T2Space G] [SecondCountableTopology G] [Nonempty ι]
    (s : A.Seeded) : A.Covariant := by
  refine Comparable.covariant ⟨s.mds, s.mobile, ?_⟩
  intro p q sep z
  exact ⟨_, _, _, _, Band.thin z, (fun a => A.tri p.chart q.chart a.profile), inferInstance,
    fun _ => s.mobile.tri_support p.chart q.chart _, (s.law_pack sep (Band.thin z)).lace⟩

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
