module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstRosterDefs
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstIndex -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BirthSchedule.ThirdPacketBurstScheduleAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic

-- internal

/-!
# The birth schedule

Proving the properties: `timed`, `roster`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section
open scoped Dominance Price Tactic.Generic

/-! ## Flight windows -/

section
namespace Packet.Birth

open Ep (K p rates)
variable [Epoch] (hκ : 0 < rates.κ)
include hκ

public theorem d_strict (b : Birth) : StrictMono b.d :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) hκ)

public theorem d_mag (b : ℋ Birth) (a r : ℝ) :
    K.Mag (-a * p) (b.d (b.atDepth a + r)) := /-impl-/ by
  have hz := Real.exp_ne_zero (rates.κ * r)
  have he : Ev (b.d (b.atDepth a + r) = K.val ^ (-a * p) * Real.exp (rates.κ * r)) := by
    evt []
    unfold d Wedge.depth atDepth
    rw [Real.rpow_def_of_pos K.pos, ← Real.exp_add]
    congr 1
    field_simp
    ring
  dominance only [he, hz]

public theorem d_before {b : ℋ Birth} {t t' : ℋ ℝ} {a r : ℝ}
    (hd : K.Bd a (b.d t)) (hd' : K.Lo r (b.d t')) (h : a < r) : Ev (t < t') := /-impl-/ by
  have hn : Ev (0 < b.d t') := Ev.all (b.d_pos _)
  have hl : Ev (b.d t < b.d t') := by dominance only [hd, hd', h, hn]
  exact hl.mono fun h => (d_strict hκ b).lt_iff_lt.mp h

end Packet.Birth
end

section
namespace Packet
open Ep (K p rates slotLag)

-- begin internal

section
open Ep (κ)
variable [Epoch]

variable {b : ℋ Birth}

section
variable (hκ : 0 < rates.κ)
include hκ

private theorem end_mag (a : ℝ) : K.Mag (-a * p) (b.d (b.atDepth a)) := by
  simpa only [add_zero] using Birth.d_mag hκ b a 0

private theorem early_window [Ladder] (hb : Proper b) :
    Ev (b.early ∈ Set.Icc (b.atDepth 1.001) (b.atDepth 0.999)) := by
  have h : K.Mag 0 (b.L b.early / K.val ^ p) := by
    obtain ⟨l, u⟩ := Ev.and_iff.mp hb.freq
    dominance only [l, u]
  unfold Birth.L at h
  have ht : Ev (0 < b.d b.early) := Ev.all (b.d_pos _)
  have lo : K.Lo (-p) (b.d b.early) := by dominance only [ht, h, hb.shape.tone_lo]
  have hi : K.Bd (-p + 2 * Ep.a) (b.d b.early) := by dominance only [ht, h, hb.shape.tone_hi]
  evt [Birth.d_before hκ (end_mag hκ 1.001).1 lo (by price only),
    Birth.d_before hκ hi (end_mag hκ 0.999).2 (by price only)] with h₁ h₂
  exact ⟨h₁.le, h₂.le⟩

private theorem window {t : ℋ ℝ} (l u : ℝ)
    (ht : Ev (t ∈ Set.Icc (b.atDepth l) (b.atDepth u + 5))) :
    K.Lo (-l * p) (b.d t) ∧ K.Bd (-u * p) (b.d t) := by
  have hl := ht.mono fun h => (b.d_strict hκ).monotone h.1
  have hu := ht.mono fun h => (b.d_strict hκ).monotone h.2
  have hp : Ev (0 < b.d (b.atDepth l)) := Ev.all (b.d_pos _)
  constructor
  · dominance only [hl, hp, end_mag (b := b) hκ l]
  · dominance only [hl, hu, hp, Birth.d_mag hκ b u 5]

end

private theorem timed_aux [Ladder] (hk : rates.κ = κ) (hb : Proper b) : Timed b := by
  have hκ : 0 < rates.κ := by rw [hk]; price only
  have lag : Ev (100 < slotLag) := by
    have h : Ev (100 / Ep.DP < Real.log K.val) :=
      K.log_tendsto.eventually (Filter.eventually_gt_atTop _)
    evt [h]
    exact (div_lt_iff₀' (by price only)).mp h
  -- Use this natural clock unit to compare all the times.
  let unitT : ℋ ℝ := (p / rates.κ) * Real.log K.val
  have h : Ev (100 < slotLag ∧ slotLag < 0.001 * unitT ∧
      10000 * Ep.theta * Real.log K.val < 0.01 * unitT ∧
      1.04 * unitT < 1.1 * Ep.s * p * Real.log K.val ∧
      b.early ∈ Set.Icc (b.atDepth 1.001) (b.atDepth 0.999) ∧
      b.slot = b.early + slotLag ∧
      b.freeze = b.atDepth 0.65) := by
    evt [lag, early_window hκ hb] with hl he
    refine ⟨hl, ?_, ?_, ?_, he, rfl, rfl⟩
    unfold slotLag
    all_goals
      unfold unitT
      rw [hk, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (by price only) (Real.log_pos K.one_lt)
  unfold unitT Birth.atDepth at h
  constructor
  · evt [hb.freq] with hf
    intro t
    rw [← b.L_mul_exp b.early t, mul_div_mul_right _ _ (Real.exp_pos _).ne']
    exact hf
  · intro t ht
    refine (window hκ 1.03 0.97 ?_).symm
    evt [h, ht]
    unfold Birth.flight at ht
    unfold Birth.atDepth
    price only [h, ht]
  · evt [h]
    refine ⟨h.1, by price only [h], ?_⟩
    unfold Birth.span Birth.season Birth.atDepth
    intro t ht
    price only [h, ht]
  · exact (window hκ 0.65 0.65 (Ev.all ⟨le_rfl, le_add_of_nonneg_right (by norm_num)⟩)).symm
  · have : Ev (Real.exp (b.slot - b.freeze) ≤ K.val ^ (-10000 * Ep.theta)) := by
      evt [h]
      rw [Real.rpow_def_of_pos K.pos]
      exact Real.exp_le_exp.mpr (by price only [h])
    dominance only [this]
  · intro t ht
    apply window hκ
    evt [h, ht]
    unfold Birth.span at ht
    unfold Birth.atDepth
    price only [h, ht]
  · intro t ht
    rw [← neg_neg (0.03 : ℝ)]
    apply window hκ
    evt [h, ht]
    unfold Birth.season at ht
    unfold Birth.atDepth at ht ⊢
    price only [h, ht]
  · evt [h]
    unfold Birth.season Birth.atDepth
    intro t ht
    price only [h, ht]

end

-- end internal

public theorem timed : Usually (∀ b : ℋ Birth, Proper b → Timed b) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    exact fun _ => timed_aux (demand% Ep.rates_κ)

end Packet
end

/-! ## System -/

namespace Ep

open Packet

public theorem roster : Usually Roster := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have r : BirthSchedule.Ready := demand% BirthSchedule.ready
    have proper (i : ℋ BID) (hi : Born i) : Proper (birth i) := r.proper i hi
    have time (i : ℋ BID) (hi : Born i) : Timed (birth i) := (demand% timed) _ (proper i hi)
    have card : K.Bd 0 (origins.card : ℋ ℝ) := r.card
    refine ⟨proper _, time _, ?_, ?_, card, ?_, ?_, ?_⟩
    · exact Ev.all (fun _ _ => rfl)
    · exact Ev.all (fun i _ => BirthSchedule.repeat_build i)
    · intro t
      have hw : K.Bd 0 watchLength := by
        unfold watchLength
        dominance only [K.log_mag]
      have : Ev (‖((watch t).card : ℝ)‖ ≤ (4 + 2 * |watchLength / Δ|) * (origins.card : ℝ)) := by
        evt []
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        simp only [watch, Finset.card_product, Nat.cast_mul]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max]
        apply max_le <;> price only
      dominance only [this, card, hw]
    · evt []
      intro t i hi
      exact (Finset.mem_product.mp hi).2
    · apply Ev.forall_iff.mpr
      intro i
      apply Ev.imp_iff.mpr
      intro hi
      evt [hi, (time i hi).localize, (time i hi).time] with hi h hl
      have room : slotLag ≤ 0.1 * watchLength := by
        unfold slotLag watchLength
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by price only) (Real.log_pos K.one_lt).le
      have he : (birth i).early = printTime false + mark i.1 := rfl
      intro u t hut hu
      have dist : |t - (birth i).early| ≤ watchLength := by
        rcases hu with hu | hu
        · unfold watchLength at room ⊢
          price only [hut, h hu, room, hl.1]
        · unfold Birth.flight at hu
          price only [hut, hu, room, hl.1]
      unfold mark at he
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, hi⟩
      price only [dist, he, Δ_pos]

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
