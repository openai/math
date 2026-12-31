module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Readout
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.LowFee
public import OAI.NumberTheory.Langlands.CutGauge

/-!
# Fee on a gain seed
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

variable {p q : Pack}

lemma MDS.left_unit (h : A.MDS) (hp : p.width = 1) : A.obj p.chart = Ivl.unit := by
  refine Ivl.ext (h.atPack_zero p) ?_
  have e : p.keys = {0} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr p.zero_mem_keys)
      (by rw [p.card_keys,hp,Finset.card_singleton])).symm
  exact show Cut.axis p.keys = Cut.unit by rw [e,Cut.axis_singleton_zero]

variable {h : S.Gauge} {U : Cut S} {f : Profile G}
  {g : Chart G ι → Cut S → ℝ} {l : ℝ}

theorem Sample.finite_seed (w : A.Generated) (hp : p.width = 1)
    (d : Apart (p.chart : Chart G ι) (q.chart : Chart G ι))
    (sp : A.Sample f p.chart U g)
    (flat : h.Flat (A.tri p.chart q.chart f)) (finite : h.cut U ≠ ∞)
    (hl : 0 ≤ l) {X : Cut S} (hx : (A.obj q.chart).Has X)
    (high : l * X.rk < g q.chart X) :
    ∃ Y ≤ A.seed g l q.chart (A.whole q.chart), 0 < Y.rk ∧ h.cut Y ≠ ∞ := by
  let M := A.obj p.chart
  let N := A.obj q.chart
  let C := A.seed g l q.chart N.hi
  let D := A.tri p.chart q.chart f
  let I := D ⊓ M.cyl N U
  have em : M = Ivl.unit := w.mds.left_unit hp
  have lo : N.lo = ⊥ := w.mds.atPack_zero q
  have dn : Apart M N := w.mobile.apart_obj (w.mobile.apart_obj d.symm).symm
  have sep {α : Type} [MulAction Sym α] {x : α} {P : Chart G ι} {Y : Cut S}
      (e : Apart x P) (s : Supports {P.wire} Y) : Apart x Y :=
    (apart_singleton.mpr (Chart.apart_right.mp e)).of_support (Local.singleton _) s
  have flatN : h.Flat N.hi := h.flat_axis _
  have fin : h.cut I ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (flat.inf_le _)
    have e : M.cyl N U = U ⊗ᵤ N.hi := by
      have has : M.Has U := sp.has
      rw [Ivl.cyl_eq has, lo, Cut.tensor_bot, sup_bot_eq]
    rw [e]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite)
      (h.tensor_le_of_flat (w.mobile.apart_obj (sep d.symm sp.supports).symm).hiK flatN)
  have eq {Z} (hz : N.Has Z) (sz : Apart (p.chart : Chart G ι) Z) : g q.chart Z = (Z ⊓ I).rk := by
    rw [sp.read_self hz (Chart.apart_iff.mp d) sz]
    change (M ⊗ᵥ N).size (D ⊓ M.rect N U Z) = (Z ⊓ (D ⊓ M.cyl N U)).rk
    have hu : M.Has U := sp.has
    have bare : N.Bare := A.bare_obj _
    rw [Ivl.rect_eq_of hu hz (dn.hiK.symm.hiK.symm.directKeys bare),
      em, Ivl.cyl_unit hz, ← inf_assoc, inf_comm, Ivl.size_def, Ivl.unit_tensor, lo,
      Cut.rk_bot, sub_zero]
  have v := sp.variation w
  have hc : N.Has C := ((v.viable q.chart).high_seed l N.has_hi).has
  have sc : Supports {q.wire} C :=
    (v.seed_invariant (w.inv_whole (q.chart : Chart G ι).width) l).supports
      (P := q.chart) rfl
  have max {Z} (hz : N.Has Z) :
      g q.chart Z - l * Z.rk ≤ (C ⊓ I).rk - l*C.rk := by
    rw [← eq hc (sep d sc)]
    exact (v.viable q.chart).score_seed _ hz hz.2
  have fresh : Apart (p.chart : Chart G ι) (N.hi, C) :=
    (w.mobile.apart_obj d).hiK.prod (sep d sc)
  apply Space.Gauge.low_fee flatN hc.2 fresh _ hl fin
  · exact sub_pos.mp ((sub_pos.mpr high).trans_le (max hx))
  intro Z hz sz
  have has : N.Has Z := ⟨by rw [lo]; exact bot_le, hz⟩
  rw [← eq has sz]
  exact max has

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
