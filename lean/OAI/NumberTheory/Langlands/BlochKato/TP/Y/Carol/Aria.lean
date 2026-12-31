module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carol
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Bid.Wheel

/-!
# Passive bids for the recentred and corrected solutions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal
open Cap hiding Cost

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths}
variable (W : World (Chart.little K) w h)
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable [Module ℚ V] [Quartic] [Package] [ActorLaws]

variable {W} [W.B.Scalar] {M z x : ℕ}

namespace Carol

variable (car : Carol W M z) {b : ℝ}

theorem aria_bid (hx : Singing w z x) (hb : 1 ≤ b)
    (u : V) (a : ℕ) (v : Place ℚ) (r : Request W M) :
    Bid W.E (horn W x v b) (wing K x v) (tack K z (dock false))
      r.t (2*(b*r.p.price)) (30*r.p.loss) (car.aria x u a v b r.inputKey)
      (hum W x (tone M u a)) := by
  have hr : (horn W x v b).Regular := horn_regular W (zero_le_one.trans hb)
  refine Bid.mono hr (tack_nonneg ..) (Bid.center hr (tack_nonneg ..) (wing_nonneg ..)
    ((car.vocal hx (tone M u a) v hb).bid r) (car.floor.bid r _)) ?_ le_rfl
  linarith [le_mul_of_one_le_left r.p.price_pos.le hb]

theorem against (hx : Singing w z x) (hb : 1 ≤ b) (u) (a k : ℕ) (hk : 0 < k)
    (v : Place ℚ) (r : Request W M) (y : Pulse W.B (J M))
    (by' : Bid W.E (horn W x v b) (wing K x v) (tack K z (dock false))
      r.t (2*(b*r.p.price)) (30*r.p.loss) y (hum W x (tone M u a))) :
    Bid W.E (horn W x v b) (wing K x v) (tack K z (dock false))
      r.t (4*(b*r.p.price)) (3600*(k:ℝ)^2*r.p.loss)
      (car.aria x u (k*a) v b r.inputKey - k • y) 0 := by
  have hr : (horn W x v b).Regular := horn_regular W (zero_le_one.trans hb)
  have hL := tack_nonneg K z (dock false)
  have hw := wing_nonneg K x v
  have z := by'.nsmul hr hL hw hk
  rw [← map_nsmul (hum W x), tone, ← mul_smul] at z
  rw [show (0 : Line W.B.Trunc) = hum W x (tone M u (k*a)) -
    hum W x (tone M u (k*a)) by simp]
  refine Bid.mono hr hL (Bid.sub hr hL hw
    ((car.aria_bid hx hb u (k*a) v r).mono hr hL le_rfl
      (le_mul_of_one_le_left by'.1 (by nlinarith [show (1:ℝ) ≤ k by exact_mod_cast hk])))
    z) (by linarith) ?_
  linarith [mul_nonneg (sq_nonneg (k:ℝ)) by'.1]

theorem Z_bid (hx : Singing w z x) {u} (hu : h u = 1) (hb : 1 ≤ b)
    {a : ℕ} (ha : 0 < a) (v : Place ℚ) (r : Request W M) :
    Bid W.E (horn W x v b) (wing K x v) (tack K z (dock false))
      r.t (4*(b*r.p.price)) (3600*(a:ℝ)^2*r.p.loss)
      (car.Z x u a v b r.inputKey) 0 := by
  have hr : (horn W x v b).Regular := horn_regular W (zero_le_one.trans hb)
  have hL := tack_nonneg K z (dock false)
  have hw := wing_nonneg K x v


  have bar := Bid.of_blank hr hL hw ((car.correction hx hu).bid r (berth v))
  have price : r.p.price ≤ 2*(b*r.p.price) := by nlinarith [r.p.price_pos]
  have raw := car.against hx hb u 1 a ha v r (car.bar x u r.inputKey)
    (by
      rw [tone,one_smul]
      exact bar.mono hr hL price (by linarith [bar.1]))
  rw [mul_one] at raw
  exact raw

theorem diff_bid (hx : Singing w z x) (hb : 1 ≤ b) (u) (a k : ℕ) (hk : 0 < k)
    (v : Place ℚ) (r : Request W M) :
    Bid W.E (horn W x v b) (wing K x v) (tack K z (dock false))
      r.t (4*(b*r.p.price)) (3600*(k:ℝ)^2*r.p.loss)
      (car.Z x u (k*a) v b r.inputKey - k • car.Z x u a v b r.inputKey) 0 := by
  simp only [Z, echo, LinearMap.sub_apply, LinearMap.smul_apply, mul_smul, smul_sub,
    sub_sub_sub_cancel_right]
  exact car.against hx hb u a k hk v r _ (car.aria_bid hx hb u a v r)

end Carol

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
