module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.TestCover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.TestCharge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TensorSpan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps

/-!
# Price balance; triangle with passenger
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Forum.Probe

variable {T : Forum G ι S} {j : ι} {p : Pack} {z : TimeGroup G} (P : Probe T j p z)

structure Balance (Y D : Cut S) : Prop where
  apart : Apart p.wire Y
  charge : P.Charge Y D 0
  covers : P.Covers Y D

theorem Balance.sup {P : Probe T j p z} {Y D Y' D'} (x : P.Balance Y D) (y : P.Balance Y' D') :
    P.Balance (Y ⊔ Y') (D ⊔ D') where
  apart := x.apart.supK y.apart
  charge := (charge_mono x.charge le_sup_left).sup_zero (charge_mono y.charge le_sup_right)
  covers := x.covers.sup y.covers x.apart y.apart

theorem Covers.passenger {P : Probe T j p z} {q : Pack} {Y D M}
    (c : P.Covers Y D) (y : Upright q Y) (w : p.wire ≠ q.wire)
    (u : D.Bare) (a : Apart p.wire M) (b : Apart q.wire M) (d : Apart M D) :
    P.Covers (Y ⊗ᵤ M) (D ⊗ᵤ M) := by
  refine (IsScale.Le.mul_right0 c M.rk_nonneg).transfer (.of_forall fun s => ?_)
  rw [← (P.x s).assoc y w a b, Cut.tensor_comm, Cut.tensor_comm D,
    Cut.tensor_gap ((P.x s).bare.tensor y.bare) u
      (((P.x s).apart a).symm.tensorK (y.apart b).symm) d, mul_comm]

variable [NoMinOrder ι] [SecondCountableTopology G] [T2Space G]

theorem Balance.bid {P : Probe T j p z} {Y D} (h : P.Balance Y D) :
    (T.gauge j).bid (p.size * scale z) Y = scale z * D.rk :=
  le_antisymm (h.covers.bid_upper h.apart h.charge.flat) (bid_lower h.charge h.apart)

theorem balance_flat {Y} (y : (T.gauge j).Flat Y) (a : Apart p.wire Y) :
    P.Balance Y (Cut.axis p.keys ⊗ᵤ Y) :=
  ⟨a, P.charge_flat y a, covers_of_le (.of_forall fun s => Cut.tensor_mono (P.x s).le le_rfl)⟩

variable {q : Pack} {f : Profile G} {M : Cut S}

private theorem passenger_charge (w : p.wire ≠ q.wire) {i : ι} (e : i < j)
    {s t : Strip G} (test : Test (f.right z⁻¹) s t)
    (m : (T.gauge j).Flat M) (a : Apart p.wire M) (b : Apart q.wire M) :
    P.Charge (T.slots.atPack q (.single j f) ⊗ᵤ M)
      (T.slots.tile p.chart q.chart i s t ⊗ᵤ M) 0 := by
  have sep (g) := (T.mobile.apart_atPack q (apart_wire_wire.mpr w) g).tensorK a
  rw [T.tile_parent, PreForum.seat, PreForum.seat,
    (T.mobile.upright ..).assoc (T.mobile.upright ..) w a b]
  have c := P.test_charge_of (q := q) e test ((T.flat_atPack_single q e t.profile).tensor m)
    (sep _) (sep (.single j f)) (sep (.single j f)) (by
      intro W r h
      rw [(T.mobile.upright ..).spec b r, (T.mobile.upright ..).spec b r]
      exact Cut.tensor_mono h le_rfl)
  simpa [PreForum.seat] using c

theorem balance_parent (gen : T.slots.Generated) (w : p.wire ≠ q.wire)
    (hf : f.Jordan) (m : (T.gauge j).Flat M) (a : Apart p.wire M) (b : Apart q.wire M) :
    P.Balance (T.slots.atPack q (.single j f) ⊗ᵤ M)
      (T.slots.tri p.chart q.chart (f.right z⁻¹) ⊗ᵤ M) := by
  let D := T.slots.tri p.chart q.chart (f.right z⁻¹)
  have u : D.Bare := ((Slots.bare_obj ..).tensor (Slots.bare_obj ..)).has
    (T.slots.has_tri ..)
  have d : Apart M D := Apart.tri T.mobile
    (Chart.apart_right.mpr a.symm) (Chart.apart_right.mpr b.symm) _
  refine ⟨(T.mobile.apart_atPack q (apart_wire_wire.mpr w) _).tensorK a, ?_,
    (P.covers_parent w hf).passenger (T.mobile.upright ..) w u a b d⟩
  let tiles (k : Slots.TestIndex (f.right z⁻¹) (Iio j)) :=
    T.slots.tile p.chart q.chart k.1 k.2.val.1 k.2.val.2
  have sp : D = Cut.span tiles := by
    unfold D
    rw [← gen.generate (show p.chart.wire ≠ q.chart.wire from w) _ (Iio_infinite j),
      Slots.triOn, T.base_parent, bot_sup_eq]
  have le (k) : tiles k ≤ D := T.slots.tile_le_tri _ _ _ k.2.prop
  have sep (k) : Apart M (tiles k) := by
    unfold tiles
    rw [T.tile_parent]
    exact (T.mobile.apart_atPack p a.symm _).tensorK (T.mobile.apart_atPack q b.symm _)
  change P.Charge _ (D ⊗ᵤ M) _
  rw [sp, Cut.span_tensor (Cut.bdd_range D le) (sp ▸ u) (sp ▸ d) sep]
  exact Space.Gauge.Charge.span
    (Cut.bdd_range (D ⊗ᵤ M) (fun k => Cut.tensor_mono (le k) le_rfl))
    (fun k => P.passenger_charge w k.1.prop k.2.prop m a b)

end Forum.Probe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
