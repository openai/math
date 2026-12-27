module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space.RankLattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity

/-!
# Integer-ball entropy identifies the rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol
open scoped ENNReal
variable (R : Realization)

open Stone Real
variable {R} (Z : R.W.arch.Space)
local notation "B" => R.W.arch.ball
local notation "Λ" => Part.image ⊤ R.W.incl

/-- The lattice ball in Z. -/
def coins (r : ℝ) := Λ ⊓ (Z.part ⊓ B r)

variable {Z} {r : ℝ}

theorem h_image_bot {P : Probe} {X Y : P.RAb} (A : X.Part) (f : X ⟶ Y) [Mono f] :
    h (A.image f) ⊥ = h A ⊥ := by rw [← Part.image_bot f, h_image, Part.preimage_image_of_mono]

theorem count_aux (hz : PathStable Z) {d} (w : (screen Z).Width R.q.up d) (r : ℝ) :
    h (coins Z r) ⊥ = ENNReal.ofReal (d * log (⌊r⌋₊+1)) := by
  rw [coins, ← Part.image_preimage, h_image_bot,
    ← h_image_bot _ (R.embed .base (.of ℤ ℤ)), inf_comm, Part.preimage_inf, integers hz,
    Part.image_inf_preimage, R.V_ibox, Privacy.ibox, Privacy.box_inf_group (quiet_le _),
    inf_eq_right.mpr (screen_le hz)]
  exact w.h_ibox _

/-- Cubical count has price d per unit log scale. -/
theorem rate {t : ℝ} (ht : 0 ≤ t) (lo : exp t ≤ r) (hi : r ≤ 200*exp t) :
    t ≤ log (⌊r⌋₊+1) ∧ log (⌊r⌋₊+1) ≤ t+log 201 := by
  constructor
  · simpa using log_le_log (exp_pos t) (lo.trans (Nat.lt_floor_add_one _).le)
  · nth_rw 1 [← log_exp t]
    rw [← log_mul (exp_pos _).ne' (by norm_num)]
    apply log_le_log (by positivity)
    linarith [Nat.floor_le ((exp_pos t).le.trans lo), add_one_le_exp t]

theorem discrete : (Λ : R.W.arch.obj.Part) ⊓ B (1/2) = ⊥ := by
  rw [← Part.image_preimage, R.V_discrete _ (by norm_num), Part.image_bot]

def price (Z : R.W.arch.Space) (r : ℝ) := h (Z.part ⊓ B r) (B (1/2))

theorem coins_le : h (coins Z r) ⊥ ≤ price Z r := by
  rw [← discrete, h_inf_of_le (show coins Z r ≤ Λ from inf_le_left)]
  exact h_mono_left inf_le_right _

theorem price_scale (Z : R.W.arch.Space) {t : ℝ} (ht : 0 ≤ t) :
    Z.rank * ENNReal.ofReal t ≤ price Z (exp t) ∧
    price Z (exp t) ≤ Z.rank * ENNReal.ofReal (t+log 3) := by
  rw [price, ← Z.image_ball, h_image]
  constructor
  · refine le_trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
      (Z.obj.h_ball_lower (exp_pos t) (show (0:ℝ)<1/2 by norm_num))
    conv_lhs => rw [← log_exp t]
    exact log_le_log (exp_pos _) (by linarith [exp_pos t])
  · refine (Z.obj.h_ball_upper (exp_pos t) (show (0:ℝ)<1/2 by norm_num)).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    conv_rhs => rw [← log_exp t, ← log_mul (exp_pos _).ne' (by norm_num)]
    exact log_le_log (by positivity) (by linarith [add_one_le_exp t])

private theorem catch_coins (hz : PathStable Z) (hr : 0 ≤ r) :
    (Z.part ⊓ B r) ⊓ (Λ + B (1/2)) ≤ coins Z (r+1/2) + B (1/2) := by
  let b := B (1/2)
  have pay : Λ ⊓ (Z.part + b) ≤ Z.part := by
    rw [← Part.image_preimage, round_eq hz (by norm_num), Part.image_preimage]
    exact inf_le_right
  rintro U x ⟨⟨hx,hb⟩,h⟩
  rw [Part.add_apply] at h ⊢
  refine h.mono ?_
  rintro V a ⟨y,z,hy,hz,e⟩
  refine ⟨y,z,⟨hy,pay ⟨hy,?_⟩,R.W.arch.gauge.add_ball hr (by norm_num) ?_⟩,hz,e⟩
  all_goals
    rw [← add_neg_cancel_right y z,e]
    apply Part.mem_add
    · first | exact Z.part.res a hx | exact (B r).res a hb
    · have n := Part.mem_neg hz
      rw [R.W.arch.gauge.neg_ball] at n
      exact n

theorem price_le (hz : PathStable Z) (hr : 0 ≤ r) :
    price Z r ≤ h (B 1) (B (1/2)) + h (coins Z (r+1/2)) ⊥ := by
  refine (h_triangle_inf _ (Λ + B (1/2)) _).trans (add_le_add ?_ ?_)
  · refine (h_mono_left (le_top.trans (R.V_round _)) _).trans ?_
    simpa using h_add_add_le Λ (B 1) Λ (B (1/2))
  · refine (h_mono_left (catch_coins hz hr) _).trans ?_
    simpa using h_add_add_le (coins Z (r+1/2)) (B (1/2)) ⊥ (B (1/2))

theorem shrink_fee (R : Realization) (r : ℝ) :
    h (R.W.arch.ball r) (R.W.arch.ball (1/2)) ≠ ∞ := by
  obtain ⟨t,h,ht⟩ := ((R.W.finite.isLC (1/2) (by norm_num) 1 one_pos).and
    (Filter.eventually_ge_atTop r)).exists
  exact ((h_mono (R.W.arch.gauge.ball_mono ht) le_rfl).trans_lt
    (h.trans_lt ENNReal.ofReal_lt_top)).ne

theorem width (hz : PathStable Z) : (screen Z).Width R.q.up Z.dim := by
  obtain ⟨d,w⟩ := R.base_width.exists_of_le (screen_le hz)
  suffices ENNReal.ofReal d = Z.rank by
    rw [← Ban.Space.toReal_rank, ← this, ENNReal.toReal_ofReal w.nonneg]
    exact w
  apply le_antisymm
  · apply Ban.slope_le (a:=log 3) (c:=0) (by simp)
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    rw [zero_add]
    refine le_trans ?_ (coins_le.trans (price_scale Z ht).2)
    rw [count_aux hz w, ENNReal.ofReal_mul w.nonneg]
    gcongr
    exact (rate ht le_rfl (by linarith [exp_pos t])).1
  · have fee : h (B 1) (B (1/2)) ≠ ∞ :=
      shrink_fee _ _
    apply Ban.slope_le (a:=log 201) fee
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    refine (price_scale Z ht).1.trans ((price_le hz (exp_pos t).le).trans ?_)
    rw [count_aux hz w, ENNReal.ofReal_mul w.nonneg]
    gcongr
    exact (rate ht (by linarith) (by linarith [add_one_le_exp t])).2

theorem count (hz : PathStable Z) (r : ℝ) :
    h (coins Z r) ⊥ = ENNReal.ofReal (Z.dim * log (⌊r⌋₊+1)) :=
  count_aux hz (width hz) r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
