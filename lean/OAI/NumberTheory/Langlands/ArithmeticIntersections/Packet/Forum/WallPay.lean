module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Wall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.TestCharge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.ParentSeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Sparse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Wall savings against sparse draws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G]
variable {ι : Type} [LinearOrder ι] [NoMinOrder ι] {S : Space}

namespace Forum.Probe

variable {T : Forum G ι S} {p q : Pack} {j : ι} (P : Probe T j p 1)
variable {t : Strip G}

private theorem charge_draw (w : p.wire ≠ q.wire)
    {R : Cut S} (a : Apart p.wire R)
    {v : Finset (Vote G ι)} (e : ∀ i ∈ v, i.i < j)
    (test : ∀ i ∈ v, Test t.profile i.s i.t) :
    P.Charge R (T.slots.draw p.chart q.chart v)
      ((∑ i ∈ v, i.s.mass) * (T.seat q j t).gap R) := by
  rw [Slots.draw_finset, T.base_parent, bot_sup_eq, Finset.sum_mul]
  refine Space.Gauge.Charge.finite fun i hi => ?_
  rw [Slots.piece, T.tile_parent]
  exact P.test_charge (f := t.profile) w (e i hi)
    (by rw [inv_one, Profile.right_one]; exact test i hi) a

end Forum.Probe

namespace Forum.Wall

open Langlands

variable {T : Forum G ι S} {p q : Pack} {j : ι}
variable {r : ℝ} {F : Cut S} {t : Strip G} {cover : Prop}

/-- A slightly generous cap for the gross price. -/
def cap (p q : Pack) (t : Strip G) (err : ℝ) :=
  p.size * t.mass + q.size * t.profile.moment + (1 + p.size) * (err * t.mass)

private theorem cap_estimate (P : Probe T j p 1) (w : p.wire ≠ q.wire)
    {ε tax l : ℝ} (hl : 0 ≤ l) (ll : l ≤ 1 / 2) (miss : ¬cover → ε * t.mass ≤ tax * l)
    (ht : 0 ≤ tax)
    {H} (b : T.Quote cover q j t ε H) (small : t.mass ≤ q.size)
    {v : Finset (Vote G ι)} (e : ∀ i ∈ v, i.i < j)
    (test : ∀ i ∈ v, Test t.profile i.s i.t)
    (pay : (∑ i ∈ v, i.s.mass) * tax ≤ (T.slots.draw p.chart q.chart v).rk)
    (f : (T.gauge j).Flat F) (hr : 0 ≤ r)
    (d : ∀ᶠ s in thin (1 : TimeGroup G), Disjoint (T.pulse p q j s t) F)
    (k : ∀ᶠ s in thin (1 : TimeGroup G),
      (T.gauge j).Budget r (fun W => W.cut (T.pulse p q j s t) ≤ W.cut F)) :
    (T.slots.draw p.chart q.chart v).gap F + r * (t.mass - 3 * (ε * t.mass)) ≤
      cap p q t ε * (1 + 2 * l) := by
  let Y := T.seat q j t
  let R := Y ⊓ H
  let D := T.slots.draw p.chart q.chart v
  have m : Y.rk = t.mass := by
    unfold Y
    rw [PreForum.seat, T.slotMDS.rk_atPack, MP.mass_single,
      Strip.mass_profile, min_eq_right small]
  have miss₀ : t.mass - R.rk ≤ ε * t.mass :=
    calc
      _ = Y.gap H := by rw [← m]; rfl
      _ ≤ _ := (Cut.gap_le_dist ..).trans b.dist_le
  have size : H.rk - Y.rk ≤ ε * t.mass := by
    refine (le_abs_self _).trans ((Cut.abs_rk_sub_le_dist _ _).trans ?_)
    rw [dist_comm]; exact b.dist_le
  rw [m] at size
  have miss₁ : Y.gap R ≤ tax * l := by
    by_cases h : cover
    · rw [Cut.gap_eq_zero.mpr (le_inf le_rfl (b.inclusion h))]
      exact mul_nonneg ht hl
    rw [Cut.gap, inf_eq_right.mpr (show R ≤ Y from inf_le_left), m]
    exact miss₀.trans (miss h)
  have gross : (T.gauge j).cash H + p.size * H.rk ≤ cap p q t ε := by
    unfold cap
    have pp := p.size_pos
    linear_combination b.cash_le + p.size * size
  have a := apart_wire_wire.mpr w
  have ah : Apart p.wire H :=
    (apart_singleton.mpr a).of_support (Local.singleton _) b.supports
  have ar : Apart p.wire R := (T.mobile.apart_atPack q a _).infK ah
  have charged : P.Charge R D (D.rk * l) := by
    refine (Probe.charge_draw P w ar e test).weaken ?_
    refine (mul_le_mul_of_nonneg_left miss₁ (Finset.sum_nonneg fun i _ => i.s.mass_pos.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right pay hl
  have rank : D.rk ≤ 2 * cap p q t ε := by
    have g := Probe.pay charged ar ah inf_le_right b.paid
    rw [scale_one, one_mul, mul_one, one_mul] at g
    have pos := D.rk_nonneg
    linear_combination 2 * g + 2 * gross + 2 * D.rk * ll
  have le (s) : P.X s ⊗ᵤ R ≤ T.pulse p q j s t := Cut.tensor_mono le_rfl inf_le_left
  have g := Probe.saving charged ar ah inf_le_right b.paid f hr
    (d.mono fun s x => x.mono_left (le s))
    (k.mono fun s x => x.mono fun W h => (W.cut_mono (le s)).trans h)
  rw [scale_one, one_mul, mul_one, one_mul] at g
  change D.gap F + _ ≤ _
  linear_combination g + gross + l * rank + r * (2 * miss₀ + size)

variable [NoMaxOrder ι] [Nonempty ι]
variable {z : TimeGroup G} {g : MP G ι}

/-- The comparison is uniform over sample choice. -/
theorem estimate (x : T.Wall p q z F g) (w : p.wire ≠ q.wire) (weak : T.Weak)
    (b : T.Book cover q) (hr : 0 ≤ r) (m : r < g.mass ∨ r = 0) :
    ∀ᶠ t in thin z, ∀ tax l : ℝ, 0 ≤ tax → 0 ≤ l → l ≤ 1 / 2 →
      (¬cover → b.err t * t.mass ≤ tax * l) → ∀ u : Set (Vote G ι),
      (∀ i ∈ u, Test t.profile i.s i.t) →
      T.slots.Sparse p.chart q.chart tax u →
      (T.slots.draw p.chart q.chart u).gap F + r * (t.mass - 3 * (b.err t * t.mass)) ≤
        cap p q t (b.err t) * (1 + 2 * l) := by
  have k : ∀ᶠ t in thin z, ∀ᶠ j in atTop, ∀ᶠ s in thin (1 : TimeGroup G),
      (T.gauge j).Budget r (fun W => W.cut (T.pulse p q j s t) ≤ W.cut F) := by
    rcases m with h | h
    · exact x.budget h
    · exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ =>
        Space.Gauge.Budget.of_nonpos h.le
  filter_upwards [k, x.apart, Strip.tendsto_mass_thin z (ge_mem_nhds q.size_pos)]
    with t kt dt small
  intro tax l ht hl ll miss u test sparse
  apply le_of_tendsto (((T.slots.tendsto_draw p.chart q.chart u).cut_gap tendsto_const_nhds).add_const _)
  refine .of_forall fun s => ?_
  let v := s.map (Function.Embedding.subtype _)
  have vu : ↑v ⊆ u := by
    intro i hi
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
    exact i.prop
  have e : ∀ᶠ j in atTop, ∀ i : v, i.val.i < j :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨j, early, f, d, bud⟩ := (e.and (x.flat.and (dt.and kt))).exists
  obtain ⟨P⟩ := Probe.nonempty weak j p 1
  exact cap_estimate P w hl ll miss ht (b.quote j t) small
    (fun i hi => early ⟨i, hi⟩) (fun i hi => test i (vu hi)) (sparse v vu) f hr d bud

end Forum.Wall
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
