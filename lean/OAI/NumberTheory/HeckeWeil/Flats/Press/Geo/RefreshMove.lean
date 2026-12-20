module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Rates
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.RefreshRoutes

/-! # Refresh price bound and certificate -/

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

variable (a : Batch)
variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]
variable (f : Fabric D B (Y × Vec k)) (good : f.Good) (room : Room a D)

local notation "pat" => pattern a f

lemma busy b (l : Vec k) : Busy f (pat) (b, l) ↔
    f.live b ∧ l ∈ heads k (span f b) := by
  rw [Busy, slots_eq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i, hi⟩
    rw [← mem_packet.mp hi]
    exact top_mem
  · intro h
    exact ⟨l, mem_packet.mpr (mem_heads.mp h)⟩

include good in
lemma count : N f (pat) * 2 ^ k ≤ 8 * (f.n : ℝ) := by
  unfold N occ
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [Fintype.sum_prod_type, busy]
  simp only [ite_and, ← ite_sum_zero, sum_boole,
    ← sum_filter, sum_const, card_univ, nsmul_eq_mul]
  calc
    _ ≤ Fintype.card Y * (8 * ((active f).card : ℝ)) * 2 ^ k := by
      gcongr 2
      refine le_trans ?_ (span_count f good)
      exact sum_le_sum (fun _ _ => Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2)))
    _ = _ := by simp [Fabric.n, active]; ring

variable (b : B) (l : Vec k) (y : Y)
local notation "z" => ((b, l), y)

/--
Drift plus relative-volume budget times level suffices.
Singleton could be over budget in forecast but drift covers actuals.
-/
lemma paid (r) {u : ℕ} (uk : u ≤ k) (j : Vec k) (hj : j ∈ heads k u)
    (hs : top (span f b) j = l)
    (Dollars : ℝ) (pos : 0 ≤ Dollars) (bud : u ≠ 0 → 2 ^ u * rel f b r ≤ Dollars) :
    ∑ i ∈ packet u j, (f.vol (b, y, i) r : ℝ) ≤ Dollars * f.level + drift f (pat) z := by
  have active : j ∈ slots (pat) (b, l) := by rwa [slots_eq, mem_packet]
  by_cases h : u = 0
  · rw [h, packet_zero, sum_singleton]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine (Nat.cast_le.mpr ?_).trans (drift_load f (pat) z active)
    cases r
    · exact le_rfl
    · exact f.load_one _ _
  · have hi := bud h
    rw [rel, ← mul_div_assoc, div_le_iff₀ (level_pos f)] at hi
    exact (sub_le_iff_le_add'.mp (le_of_abs_le (packet_vol f (pat) z r u j uk hj active))).trans
      (add_le_add_left hi _)

lemma cap (hl : l ∈ heads k (span f b)) : wt f (pat) z ≤ xscale f + drift f (pat) z := by
  rw [wt_eq]
  simp only [slots_eq]
  exact paid a f b l y none (span_le f b) l hl (mem_heads.mp hl) _ (by positivity)
    (span_low f)

local notation "σ" => schedule a f b

/-- Volume allowance per mesh port. -/
def amount (z' : Box (shape a D k) B Y) :=
  (16 * 2 ^ k / a.M) * f.level + drift f (pat) z'

lemma amount0 : 0 ≤ amount a f z :=
  add_nonneg (by positivity) (drift0 ..)

variable (ψ : Fin a.M → ℝ) (hn : ∀ x, 0 ≤ ψ x)
include hn

/-- Charge role volumes by mesh-port tariffs. -/
lemma role_bill r :
    ∑ i ∈ packet (span f b) l, (f.vol (b, y, i) r : ℝ) * ψ (spot a σ r i).2 ≤
    amount a f z * ∑ j ∈ (σ).slotsOf l r, ψ (encoder a σ l ⟨r, j⟩) := by
  rw [← partition (ub a f b r), mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj, hs⟩ := mem_filter.mp hj
  have h := paid a f b l y r ((ub a f b r).trans (span_le ..)) j hj hs
    (16 * 2 ^ k / a.M) (by positivity) (u_low a f)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (hn _))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have eq := mem_packet.mp hi
  have ht : top (σ).t i = l := by
    change top (span f b) _ = _; rw [← top_top (ub a f b r), eq]; exact hs
  simp [spot, ht, eq]

include room

/-- Thus pays at most allowance × full mesh-port tariff sum. -/
lemma hub (hl : l ∈ heads k (span f b)) :
    (∑ i ∈ packet (span f b) l, ∑ r, (f.vol (b, y, i) r : ℝ) * ψ (spot a σ r i).2) ≤
      amount a f z * ∑ x, ψ x := by
  rw [sum_comm]
  refine (sum_le_sum (fun r _ => role_bill a f b l y ψ hn r)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (amount0 ..)
  calc
    _ = ∑ t ∈ (σ).reservations l, ψ (encoder a σ l t) := by
      rw [Sizes.reservations, sum_sigma']
    _ ≤ _ := by
      rw [← sum_image (enc_inj a ((schedule_ok a f room b).small hl))]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hn x)

omit hn

variable [Laws]

/--
Use mesh center for given price; tariffs = distances to center.
Sum at most `3 M`; covers price by triangle (one role per end of demand).
-/
lemma quoted (hl : l ∈ heads k (span f b)) :
    Quote ((pat).layout (b, l)) ((pat).ask f z)
      (rate * ow f (pat) z + (3 * a.M) * drift f (pat) z + 100 * 1 * xscale f) := by
  have ow := mul_nonneg rate0 (ow0 f (pat) z)
  have := drift0 f (pat) z
  have := xscale0 f
  refine ⟨by positivity, ?_⟩
  intro (p : Price ℚ (Fin a.M)) hp
  obtain ⟨c, hc⟩ := a.mesh.center p (fun j x => by
    have : p.d x (a.mesh.step j x) ≤ ((1 : ℚ) : ℝ) := hp (j, x)
    simpa using this)
  have mp : 0 < (a.M : ℝ) := by exact_mod_cast (by have := a.large; omega : 0 < a.M)
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, div_le_iff₀ mp] at hc
  have bound : amount a f z * (∑ x, p.d c x) ≤ _ := mul_le_mul_of_nonneg_left hc (amount0 ..)
  have endpt : amount a f z * (3 * a.M) = (3 * a.M) * drift f (pat) z + 48 * xscale f := by
    unfold amount xscale
    field_simp
    ring
  erw [sum_ask f (pat) z (fun i d => p.d (((pat).layout (b, l)).body i)
    (((pat).layout (b, l)).exit i d))]
  simp only [slots_eq]
  refine le_trans ?_ ((hub a f room b l y (p.d c) (p.d_nonneg c) hl).trans (bound.trans ?_))
  · have law := Laws.wirelaws (Rat.castHom ℂ) p
    refine sum_le_sum fun i _ => ?_
    rw [Fintype.sum_option]
    simp only [Fabric.vol, Fabric.load, Nat.cast_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [law.comm c]
    exact law.triangle _ c _
  · rw [endpt]
    exact add_le_add (le_add_of_nonneg_left ow)
      (mul_le_mul_of_nonneg_right (by norm_num) (xscale0 f))

include good in
lemma billing : Bill f (pat) 1 (3 * a.M) where
  casesR := .inr rfl
  g0 := by positivity
  market := rfl
  valid := valid a f good room
  count := count a f good
  quoted := by
    rintro ⟨⟨bb, ll⟩, yy⟩ h
    exact quoted a f room bb ll yy ((busy ..).mp h).2
  cap := by
    rintro _ ⟨⟨bb, ll⟩, yy⟩ h
    exact cap a f bb ll yy ((busy ..).mp h).2
  old h := (one_ne_zero h).elim
  cost _ _ := by
    change 1 + 1 ≤ 2 * ((1 : ℚ) : ℝ)
    norm_num

variable (D)

/-- Series with amplification and surcharge independent of `k`. -/
theorem exists_series (cost : Market → ℕ) :
    Nonempty (Series cost 1 D (Dir a)) := by
  refine ⟨⟨3 * a.M, amp (shape a D 0) (cost (market a)), amp0, Eventually.of_forall fun k => ?_⟩⟩
  refine ⟨⟨shape a D k, stencil a⟩, rfl, ?_⟩
  intro B Y _ _ _ f good
  change Bill f ((stencil a).pattern f) _ _
  rw [real_pattern]
  exact billing a f good room

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Refresh
