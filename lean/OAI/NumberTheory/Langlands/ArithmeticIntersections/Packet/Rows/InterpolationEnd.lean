module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.StageGeometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.StageCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Rise
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Pay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftPassive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftLimit
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Restriction and energy in gauge-saturated stages given panel isomorphisms

§ Restriction.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Rows
variable {S : Space} {T : Stage G ℝ S}

/-- Isomorphism of panels identifying the row sums and the triangles. -/
@[expose] public def Alike (T : Stage G ℝ S) : Prop :=
  ∀ ⦃i d e⦄ ⦃P P' : Panel T⦄, P.At i d e → P'.At i d e →
    ∃ a : Cut S, a.Iso P.box P'.box ∧ (T.gauge i).Flat a ∧
      (∀ X Y, a.image (P.den X Y) = P'.den X Y) ∧
      ∀ k, a.image (P.band k) = P'.band k

lemma fee_move (g : S.Gauge) {I J : Ivl S} {a U V : Cut S} (ha : a.Iso I J) (fl : g.Flat a)
    {r : ℝ} (hr : 0 ≤ r) (hu : I.Has U) (hv : a.image U = V) :
    g.soft r r U = g.soft r r V := by
  subst V
  apply le_antisymm _ (g.soft_image_le hr hr fl U)
  simpa only [ha.rev_image_image hu] using g.soft_image_le hr hr fl.rev (a.image U)

variable [T2Space G]

def book (al : Alike T) (w : Geometry T) : SoftBook T where
  fee i r := (T.gauge i).soft r r
  nonneg i _ _ _ := (T.gauge i).soft_nonneg
  mono i _ _ _ hl := (T.gauge i).soft_mono hl hl
  recover i U := by
    apply le_antisymm
    · exact le_of_tendsto ((T.gauge i).tendsto_soft U) ((eventually_ge_atTop 0).mono
        fun r hr => le_iSup₂_of_le r hr le_rfl)
    · exact iSup₂_le fun _ _ => (T.gauge i).soft_le ..
  lip i _ hr U V := by
    rw [add_comm (U.gap V), mul_add]
    exact (T.gauge i).soft_drift hr hr U V
  submod i _ hr := (T.gauge i).soft_submod hr hr
  span_eq hr h h' f g k := by
    obtain ⟨a,ha,fl,den,band⟩ := al h h'
    unfold Panel.span Panel.sum
    apply fee_move _ ha fl hr ((w.has_band ..).sup (w.has_den ..))
    rw [ha.image_sup (w.has_band ..), den, band]
  hit_eq {P P'} i _ _ _ hr h h' f g k := by
    obtain ⟨a,ha,fl,den,band⟩ := al h h'
    unfold Panel.hit Panel.sum
    apply fee_move _ ha fl hr ((w.has_band ..).inf (w.has_den ..))
    rw [ha.image_inf (w.has_band ..), den, band]
  passive {i} P hp Z F hf r hr := by
    let B := T.slots.obj (P.q.cut F)
    have hx := P.pair.mds.has_slot P.p Z
    have eq : P.den Z F = (T.slots.obj P.p).cyl B (T.slots.slot P.p Z) :=
      (P.pair.mds.slotIn_eq _ B Z).symm
    rw [eq, ← P.q.width_cut, ← P.pair.mds.rk_obj]
    have hd : Apart B P.p :=
      (T.mobile.apart_obj ((Chart.cut_apart F).mpr P.pair.apart.symm).symm).symm
    exact (T.gauge i).soft_cyl hr hr ((T.period i).split_obj (hp.2.cut hf)) (T.slots.bare_obj _)
      ((T.period i).flat_obj hp.1).2 hx (T.mobile.apart_obj hd) (T.mobile.apart_slot hd _)

public theorem certify_sat [SecondCountableTopology G]
    [Law.Theory.{0}] [RecoveryTheory.{0}] [TailTheory] [SatTheory]
    [SectionTheory] [Detection]
    (t : T.Priced) (hs : GaugeSat S (range T.gauge)) (al : Alike T) :
    ∃ h E, T.Energized h E ∧ Certificate T.slots.number h E := by
  have w := stage_geometry t.seams.toGenerated
  have hs' : T.slots.Scene := ⟨t.seams, hs.sat⟩
  apply Results.energized _ hs'
  apply results_of_rows t
  intro f g hf hg
  let b : Desk T := ⟨w, book al w, t, hs'.tail, stage_section t.seams hs⟩
  exact ⟨w.table f g, b.bound f g hf hg, b.pays hf hg⟩

end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
