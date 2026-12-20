module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Rates
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.ShrinkRoutes
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Discount

/-! # Compose the shrink certificate -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Shrink

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Nonempty D] [Fintype B] [Fintype Y] [AddCommGroup Y]

lemma head_shift (u : ℕ) (v : Vec k) (m : Vec k → ℝ) :
    (∑ i ∈ heads k u, m (top u v + i)) = ∑ i ∈ heads k u, m i := by
  have hh i (hi : i ∈ heads k u) : top u v + i ∈ heads k u := by
    rw [mem_heads, top_add, top_top le_rfl, mem_heads.mp hi]
  have inv i (_ : i ∈ heads k u) : top u v + (top u v + i) = i := by
    rw [← add_assoc, vec_sq, zero_add]
  exact sum_nbij' _ _ hh hh inv inv (by intros; rfl)

variable [Laws]

lemma quoted (f : Fabric D B (Y × Vec k)) (u : ℕ)
    (uk : u ≤ k) (size : 8 * Fintype.card D ≤ (heads k u).card)
    (z : Box (shape D k) B Y) :
    let p := pattern u f
    Quote (p.layout z.1) (p.ask f z)
      (rate * ow f p z + Fintype.card D * ((heads k u).card : ℝ) * drift f p z) := by
  intro p
  refine ⟨add_nonneg (mul_nonneg rate0 (ow0 ..))
    (mul_nonneg (by positivity) (drift0 ..)), ?_⟩
  intro q hq
  obtain ⟨C, Ceq⟩ := discount (D := D) q (fun x y => hq (x, y))
  let w := win u f z.1.1
  let forecastAt h := forecast u (w.μ h)
  let motion h := paint (heads k u) (forecastAt h)
  have fn h d : 0 ≤ forecastAt h d := by
    simp only [forecastAt, forecast, w, Stencil.window, Fabric.mean]
    positivity
  have fm h : FairMotion (heads k u) (forecastAt h) (motion h) :=
    painted size (fn h)
  -- Motion labels at neighbors; few movers there too even after pack shifts,
  -- since shifts permute packets.
  let y d r := motion (nextD d) (top u (w.shift here (d, false)) + r)
  have fy d : (∑ i ∈ heads k u, moved (y d i)) ≤ (heads k u).card / 4 :=
    (head_shift u _ (fun r => moved (motion (nextD d) r))).trans_le (fm _).few
  let W d r := ∑ i ∈ packet u r, (f.w (z.1.1, z.2, i) (d, false) : ℝ)
  have err d r (hr : r ∈ heads k u) : |W d r - forecastAt here d| ≤ drift f p z :=
    packet_vol f p z (some (d, false)) u r uk hr
      (by dsimp only [p]; rw [slots_all]; exact mem_univ _)
  -- Incoming is free; outgoing costs given by motion labels, constant per packet.
  have inc i d : q.d ((p.layout z.1).body i) ((p.layout z.1).exit i (d, true)) = 0 :=
    (Laws.wirelaws (Rat.castHom ℂ) q).self _
  have cost i d : q.d ((p.layout z.1).body i) ((p.layout z.1).exit i (d, false)) =
      C.c d (motion here (top u i)) (y d (top u i)) := by
    change q.d _ (some d, motion (nextD d) (top u (_ + i))) = _
    rw [top_add, Ceq]
    rfl
  -- Sum using packet volumes; conclude by matching estimate.
  rw [← sub_le_iff_le_add']
  refine le_trans (le_of_eq ?_) (match_price C _ _ _ _ (fn _) (fm _) fy W _ err)
  have slots0 : slots p z.1 = univ := slots_all ..
  rw [sum_ask f p z (fun i d => q.d ((p.layout z.1).body i) ((p.layout z.1).exit i d)),
    ow_eq, slots0, mul_comm rate]
  simp only [sum_port, inc, cost, mul_zero, sum_const_zero, add_zero]
  simp only [sum_mul, ← sum_sub_distrib, ← mul_sub]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_packets u]
  refine sum_congr rfl fun r _ => ?_
  unfold W
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_packet.mp hi]

variable (D)

theorem exists_series (cost : Market → ℕ) :
    Nonempty (Series cost 0 D (Edge D)) := by
  -- Use fixed number of packets `2^b`. Thus fixed surcharge.
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (8 * Fintype.card D) (show 1 < 2 by decide)
  let size : ℝ := Fintype.card D * ((2 ^ b : ℕ) : ℝ)
  refine ⟨⟨size, amp (shape D 0) (cost (market D)), amp0, ?_⟩⟩
  filter_upwards [eventually_ge_atTop b] with k hk
  let u := k - b
  have uk : u ≤ k := Nat.sub_le ..
  have heads_card : (heads k u).card = 2 ^ b := by
    apply mul_right_cancel₀ (show 2 ^ u ≠ 0 by positivity)
    rw [card_heads uk, ← pow_add, Nat.add_sub_of_le hk]
  refine ⟨⟨shape D k, stencil u⟩, rfl, ?_⟩
  intro B Y _ _ _ f good
  change Bill f (pattern u f) 0 size
  refine ⟨.inl rfl, by unfold size; positivity, rfl, valid u f good, ?_, ?_,
    fun h => (zero_ne_one h).elim, fun _ _ _ _ _ => rfl, charge u f⟩
  · rw [count]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro z _
    have h := quoted f u uk (heads_card.symm ▸ hb.le) z
    dsimp only at h
    rw [heads_card] at h
    simpa [size] using h

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Shrink
