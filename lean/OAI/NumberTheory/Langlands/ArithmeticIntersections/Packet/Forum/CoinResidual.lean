module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Probe.CoinBalance
public import OAI.NumberTheory.Langlands.SlotPeriod

/-!
# Residual charts in price balance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Forum

variable [Nonempty ι] [NoMinOrder ι]

theorem tri_second {T : Forum G ι S} (gen : T.slots.Generated) {p : Pack} {Q : Chart G ι}
    (w : p.wire ≠ Q.wire) (f : Profile G) :
    T.slots.tri p.chart Q f =
      (Cut.axis p.keys ⊗ᵤ T.slots.atPack Q.pack Q.base) ⊔
      (T.slots.tri p.chart Q.pack.chart f) := by
  have k := gen.tri_cut (P := p.chart) (Q := Q.pack.chart) w f 0 Q.base
  rw [Chart.cut_zero, Chart.chart_cut, Slots.box, T.slotMDS.obj_chart] at k
  rw [k, sup_comm]
  simp [Ivl.tensor_lo, Slots.obj_lo]

namespace Probe

variable {T : Forum G ι S} {j : ι} {p : Pack} {z : TimeGroup G} (P : Probe T j p z)
variable [SecondCountableTopology G] [T2Space G]

theorem balance_chart (gen : T.slots.Generated)
    {Q : Chart G ι} (hq : Q.Fresh j) (w : p.wire ≠ Q.wire)
    {f : Profile G} (hf : f.Jordan) {M} (m : (T.gauge j).Flat M)
    (a : Apart p.wire M) (b : Apart Q.wire M) :
    P.Balance (T.slots.slot Q (.single j f) ⊗ᵤ M)
      (T.slots.tri p.chart Q (f.right z⁻¹) ⊗ᵤ M) := by
  have k := tri_second (Q := Q) (p := p) gen w (f.right z⁻¹)
  change p.wire ≠ Q.pack.wire at w
  change Apart Q.pack.wire M at b
  let g := f.right z⁻¹
  let D := T.slots.tri p.chart Q.pack.chart g
  have ub := T.mobile.upright Q.pack Q.base
  have ux : Upright p (Cut.axis p.keys : Cut S) := Upright.axis _
  have u : D.Bare := ((Slots.bare_obj ..).tensor (Slots.bare_obj ..)).has
    (T.slots.has_tri ..)
  have d : Apart M D := Apart.tri (P := p.chart) (Q := Q.pack.chart) T.mobile
    (Chart.apart_right.mpr a.symm) (Chart.apart_right.mpr b.symm) _
  have v := T.mobile.apart_atPack Q.pack (apart_wire_wire.mpr w) Q.base
  rw [T.slotMDS.slot_single hq, Slots.obj_lo, ub.sup_tensor (T.mobile.upright ..) b,
    k, Cut.sup_tensor_left (ux.bare.tensor ub.bare) u
      ((ux.apart a).symm.tensorK (ub.apart b).symm) d, ux.assoc ub w a b]
  have per : T.slots.Period (T.gauge j) j :=
    ⟨T.slotMDS, T.mobile, fun p f {_} h => T.fresh p f h⟩
  exact (P.balance_flat ((per.flat_atPack Q.pack hq).tensor m) (v.tensorK a)).sup
    (P.balance_parent (q := Q.pack) gen w hf m a b)

end Probe
end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
