module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Probe.CoinCharge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Every tested fresh tile can be paid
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

private theorem seatsEarly_spec {T : Forum G ι S} {q : Pack} {i j : ι} {c : Cell G}
    {t : Strip G} {f : Profile G} {d : ℝ} (h : T.SeatsEarly q t f c d) (e : i < j)
    (hd : 0 < d) :
    (T.horizon j i c d).cut (T.seat q i t) ≤
      (T.horizon j i c d).cut (T.slots.atPack q (.single j f)) := by
  obtain ⟨D, hs⟩ := h
  let W := T.horizon j i c d
  let Y := T.slots.atPack q (.single j f)
  let r (X : Cut S) := (T.gauge j).Flat X ∧ W.cut X ≤ W.cut Y
  have bot : r ⊥ := ⟨(T.gauge j).flat_bot, by simp⟩
  have sup {A B} (a : r A) (b : r B) : r (A ⊔ B) := by
    refine ⟨a.1.sup b.1, ?_⟩
    exact ((T.exact_horizon e c hd.le).cut_sup a.1 b.1).le.trans (sup_le a.2 b.2)
  have k := T.slotMDS.atPack_join q bot sup
  have m := k.pack (D.pack (fun _ => t.age) (fun _ => t.pos)) (i := i)
    (fun u => ⟨T.flat_atPack_single _ e _, (hs u).spec e hd⟩)
  refine (k.change (Y := .single i t.profile) ?_ m).2
  rw [MP.dist_single]
  exact (Profile.dist_eq_zero_iff _ _).mpr (D.pack_ae t.pos)

namespace Probe


variable {T : Forum G ι S} {j : ι} {p : Pack} {z : TimeGroup G} (P : Probe T j p z)

variable {i : ι} {q : Pack} {s t : Strip G} {f : Profile G} {H Y R : Cut S}

/-- Shorten first strip, preserving test. -/
private theorem shorten (test : Test f s t) {r} (rp : 0 < r) (rm : r ≤ s.mass) :
    ∃ u : Strip G, Test f u t ∧ u.mass = r ∧ u.profile ≤ s.profile := by
  let u : Strip G := ⟨s.cell, r / s.cell.area, div_pos rp s.cell.area_pos⟩
  have le : u.age ≤ s.age := (div_le_iff₀' s.cell.area_pos).mpr (rm.trans_eq s.mass_eq)
  refine ⟨u, ?_, u.mass_eq.trans (mul_div_cancel₀ _ s.cell.area_pos.ne'), ?_⟩
  · intro x hx y hy
    obtain ⟨c, hc, k⟩ := test x hx y hy
    exact ⟨c, lt_of_le_of_lt
      (add_le_add le_rfl (div_le_div_of_nonneg_right le (scale_pos _).le)) hc, k⟩
  · intro x
    rw [Strip.profile_apply, Strip.profile_apply]
    change s.cell.set.indicator _ x ≤ _
    by_cases m : x ∈ s.cell.set
    · rw [indicator_of_mem m, indicator_of_mem m]; exact le
    · simp [m]

variable [NoMinOrder ι] [SecondCountableTopology G] [T2Space G]

theorem test_charge_of (e : i < j) (test : Test (f.right z⁻¹) s t)
    (h : (T.gauge j).Flat H) (a : Apart p.wire H) (b : Apart p.wire Y) (c : Apart p.wire R)
    (lift : ∀ (W : S.Window), W.Rect →
      W.cut (T.seat q i t) ≤ W.cut (T.slots.atPack q (.single j f)) → W.cut H ≤ W.cut Y) :
    P.Charge R (T.seat p i s ⊗ᵤ H) (s.mass * Y.gap R) := by
  refine Space.Gauge.Charge.approx ((T.flat_atPack_single p e _).tensor h) ?_
  intro ε he
  -- Choose r approaching actual slot length from below.
  let m := min p.size s.mass
  have cp : Continuous (fun r => (m - r) * H.rk) := by fun_prop
  have mp : 0 < m := lt_min p.size_pos s.mass_pos
  have id : Tendsto (fun r => r) (𝓝[<] m) (𝓝 m) := tendsto_id.mono_right nhdsWithin_le_nhds
  obtain ⟨r, rp, rm, loss⟩ := ((id.eventually (eventually_gt_nhds mp)).and
    ((show ∀ᶠ r in 𝓝[<] m, r < m from self_mem_nhdsWithin).and
      ((Tendsto.comp cp.continuousAt id).eventually
        (eventually_lt_nhds (by simpa using he : (m - m) * H.rk < ε))))).exists
  have r₁ := rm.trans_le (min_le_left ..)
  have r₂ := rm.trans_le (min_le_right ..)
  obtain ⟨u, tu, rfl, us⟩ := shorten test rp r₂.le
  have k : P.Charge R (T.seat p i u ⊗ᵤ H) (u.mass * Y.gap R) :=
    P.charge_single (f := u.profile) e rp r₁ h a b c
      ((T.bins_test p q tu).mono fun _ _ hd g => g.1.mono fun _ l =>
        ⟨l, lift _ (T.rect e _ hd.le) (seatsEarly_spec g.2 e hd)⟩)
  have le : T.seat p i u ≤ T.seat p i s := T.mono_atPack p (Finsupp.single_le_single.mpr us)
  refine ⟨_, k.weaken (mul_le_mul_of_nonneg_right r₂.le (Cut.gap_nonneg ..)),
    Cut.tensor_mono le le_rfl, ?_⟩
  have up (w : Strip G) : Upright p (T.seat p i w) := T.mobile.upright ..
  rw [(up s).gap_tensor (up u) a, Cut.gap, inf_eq_right.mpr le, PreForum.seat, PreForum.seat,
    T.slotMDS.rk_atPack, T.slotMDS.rk_atPack, MP.mass_single, MP.mass_single, Strip.mass_profile,
    Strip.mass_profile, min_eq_right r₁.le]
  exact loss.le

theorem test_charge (w : p.wire ≠ q.wire) (e : i < j)
    (test : Test (f.right z⁻¹) s t) (c : Apart p.wire R) :
    P.Charge R (T.seat p i s ⊗ᵤ T.seat q i t)
      (s.mass * (T.slots.atPack q (.single j f)).gap R) :=
  P.test_charge_of (q := q) e test (T.flat_atPack_single _ e _)
    (T.mobile.apart_atPack q (apart_wire_wire.mpr w) _)
    (T.mobile.apart_atPack q (apart_wire_wire.mpr w) _) c (fun _ _ => id)

end Probe
end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
