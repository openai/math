module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.SeatSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeatBins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Upright
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxLower

/-!
# Budgets for a column, also uniform through scaling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace PreForum

variable {T : PreForum G ι S} {p : Pack} {i j : ι} {s : Strip G} {c : Cell G}
variable {d : ℝ} {a : ℝ≥0} {f : Profile G}

private def shrink (ha : 0 < a) (s : Strip G) : Strip G where
  cell := s.cell
  age := a * s.age
  pos := mul_pos (by exact_mod_cast ha) s.pos

private theorem shrink_le (ha : 0 < a) (le : a ≤ 1) (s : Strip G) :
    (shrink ha s).age ≤ s.age :=
  mul_le_of_le_one_left s.pos.le (by exact_mod_cast le)

private theorem shrink_profile (ha : 0 < a) (s : Strip G) :
    (shrink ha s).profile = a • s.profile := by
  ext x
  rw [Strip.profile_apply, Profile.smul_apply, Strip.profile_apply]
  change s.cell.set.indicator _ x = _
  by_cases h : x ∈ s.cell.set
  · rw [indicator_of_mem h, indicator_of_mem h]; rfl
  · simp [h]

private theorem shrink_match (ha : 0 < a) {t : Strip G} (m : MatchEarly s t c d) :
    MatchEarly (shrink ha s) (shrink ha t) c (a * d) := by
  refine ⟨m.1, fun x h => (mul_lt_mul_of_pos_left (m.2 x h) (by exact_mod_cast ha)).trans_eq ?_⟩
  dsimp [shrink]; ring

theorem mono_atPack (T : PreForum G ι S) (p : Pack) {u v : MP G ι} (le : u ≤ v) :
    T.slots.atPack p u ≤ T.slots.atPack p v := by
  apply Cut.mono_copies
  rw [T.core_slots, ← sup_eq_right, ← T.slot_sup, sup_eq_right.mpr le]

/-- Shrink ages and depth by the same factor. -/
theorem SeatEarly.spec_scaled (h : T.SeatEarly p s f c d) (e : i < j) (hd : 0 < d)
    (ha : 0 < a) (le : a ≤ 1) :
    (T.horizon j i c (a * d)).cut (T.slots.atPack p (.single i (a • s.profile))) ≤
      (T.horizon j i c (a * d)).cut (T.slots.atPack p (.single j (a • f))) := by
  obtain ⟨t, k, l, gs, gt, m⟩ := h
  refine le_trans ?_ ((T.horizon ..).cut_mono (T.mono_atPack p (Finsupp.single_le_single.mpr
    (show a • t.profile ≤ _ from fun x => by
      rw [Profile.smul_apply, Profile.smul_apply]; exact mul_le_mul_of_nonneg_left (k x) a.2))))
  rw [← shrink_profile ha, ← shrink_profile ha, Slots.atPack, Slots.atPack, Obs.cut_copies, Obs.cut_copies]
  exact Cut.mono_copies (T.early e p _ _ ((shrink_le ha le _).trans l) (shrink_le ha le _) gs gt c
    (mul_pos (by exact_mod_cast ha) hd) (shrink_match ha m)) _

private theorem budget_scaled (T : PreForum G ι S) (R : StripPack G)
    {r} (hr : r ≤ R.profile.mass) (h : i < j) (P : S.Window → Prop)
    (m : ∀ k, P (T.horizon j i (R.strip k).cell (a * (R.strip k).age))) :
    (T.gauge j).Budget (a * r) P := by
  have hk (k) : 0 ≤ a * (R.strip k).age := mul_nonneg (by positivity) (R.strip k).pos.le
  refine ⟨R.ι, inferInstance, _,
    T.pays j (fun _ => i) (fun k => (R.strip k).cell) _
      (fun _ => h) hk (fun _ _ ne _ => R.disjoint ne), ?_, m⟩
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
  rw [StripPack.mass_profile, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [T.scale h _ (hk k), Strip.mass_eq]
  exact le_of_eq (by ring)

variable [SecondCountableTopology G] [T2Space G]

theorem column_seat (T : PreForum G ι S) (p : Pack) (hf : f.Jordan)
    {r} (hr : r < f.moment) :
    ∃ s : Strip G, ∀ {i j : ι}, i < j → ∀ {a : ℝ≥0}, 0 < a → a ≤ 1 →
      ∀ {B}, Apart p.wire B →
      (T.gauge j).Budget (a * r) (fun W =>
        W.cut (T.slots.atPack p (.single i (a • s.profile)) ⊗ᵤ B) ≤
        W.cut (T.slots.atPack p (.single j (a • f)) ⊗ᵤ B)) := by
  obtain ⟨R, ok, k⟩ := StripPack.exists_lower_sum f.dual _ (T.bins_early p hf)
    (sub_pos.mpr hr)
  rw [Profile.mass_dual, sub_sub_cancel] at k
  change ∀ i, ∀ᶠ s in thin 1, T.SeatEarly p s f (R.strip i).cell (R.strip i).age at ok
  obtain ⟨s, hs⟩ := (eventually_all.mpr ok).exists
  refine ⟨s, fun {i j} e {a} ha le {B} b => T.budget_scaled R k.le e _ fun l => ?_⟩
  have t : (T.horizon j i (R.strip l).cell (a * (R.strip l).age)).Rect := T.rect e (mul_nonneg a.2 (R.strip l).pos.le)
    (c := (R.strip l).cell)
  rw [(T.mobile.upright ..).spec b t, (T.mobile.upright ..).spec b t]
  exact Cut.tensor_mono ((hs l).spec_scaled e (R.strip l).pos ha le) le_rfl

end PreForum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
