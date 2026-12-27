module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Clash.Setup.Trial


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

open Real Topology

namespace Wallet

variable (b : Wallet)

def rounds (i : ℕ) := ⌈b.B i * log (b.p i)⌉₊

lemma number (i) : 0 < b.p i := (exp_pos _).trans_le (b.lo i)

lemma size_log (i) : 1 ≤ log (b.p i) := (le_log_iff_exp_le (b.number i)).mpr (b.lo i)

lemma big (i) : 1 ≤ (b.B i : ℝ) := by exact_mod_cast b.pos i

lemma large' : Tendsto (fun i => (b.B i:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp b.large

lemma enough (i) : (b.B i:ℝ) ≤ b.rounds i :=
  (le_mul_of_one_le_right (by positivity) (b.size_log i)).trans (Nat.le_ceil _)

lemma many (i) : 1 ≤ (b.rounds i:ℝ) := (b.big i).trans (b.enough i)

lemma positive (i) : 0 < (b.rounds i:ℝ) := zero_lt_one.trans_le (b.many i)

lemma grows : Tendsto (fun i => (b.rounds i:ℝ)) atTop atTop :=
  tendsto_atTop_mono b.enough b.large'

lemma slow : Tendsto (fun i => log (b.rounds i) / b.B i) atTop (𝓝 0) := by
  have h := ((b.large'.const_div_atTop (log 2)).add
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp b.large')).add b.small
  simp only [Function.comp_def,id_eq,add_zero,← add_div] at h
  refine squeeze_zero (fun i => div_nonneg (log_nonneg (b.many i)) (by positivity)) ?_ h
  intro i
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have l : 0 < log (b.p i) := zero_lt_one.trans_le (b.size_log i)
  have u := zero_lt_one.trans_le (b.big i)
  rw [← log_mul (by norm_num) u.ne', ← log_mul (by positivity) l.ne']
  apply log_le_log (b.positive i)
  refine (Nat.ceil_lt_add_one (mul_pos u l).le).le.trans ?_
  linarith only [one_le_mul_of_one_le_of_one_le (b.big i) (b.size_log i)]

lemma vanishes {c : ℝ} (hc : 0 < c) :
    Tendsto (fun i => b.p i * exp (-c*b.rounds i)) atTop (𝓝 0) := by
  have h : Tendsto (fun i => c*b.rounds i - log (b.p i)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (b.grows.const_mul_atTop (half_pos hc))
    filter_upwards [ (b.large'.const_mul_atTop (half_pos hc)).eventually (eventually_ge_atTop 1)]
      with i hi
    have low := (le_mul_of_one_le_left
      (zero_le_one.trans (b.size_log i)) hi)
    have e : b.B i * log (b.p i) ≤ b.rounds i := Nat.le_ceil _
    linarith only [low, mul_le_mul_of_nonneg_left e (half_pos hc).le]
  refine (tendsto_exp_neg_atTop_nhds_zero.comp h).congr (fun i => ?_)
  rw [Function.comp_apply,neg_sub,sub_eq_add_neg,exp_add,exp_log (b.number i),neg_mul]

end Wallet

namespace Clash

universe d v
variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {t : Stats C} {D : Clash.{d,v} σ t}

namespace Setup

variable (p : D.Setup)

lemma gap_limit :
    Tendsto (fun i => p.gap (p.b.rounds i)) atTop (𝓝 (p.ε/p.a)) := by
  have h := ((tendsto_sqrt_atTop.comp p.b.grows).inv_tendsto_atTop
    |>.const_add p.ε).div_const p.a
  rw [add_zero] at h
  refine h.congr (fun i => ?_)
  symm
  rw [gap,mul_comm p.a,div_mul_eq_div_div]
  rw [add_div (_*_), mul_div_cancel_right₀ _ (p.b.positive i).ne', sqrt_div_self]
  rfl

lemma decay_limit :
    Tendsto (fun i => p.b.p i * p.k * p.decay (p.b.rounds i)) atTop (𝓝 0) := by
  have h := (p.b.vanishes (sq_pos_of_pos p.pos)).mul_const (p.k * t.e D.U.quot)
  rw [zero_mul] at h
  exact h.congr (fun i => by rw [decay]; ring)

lemma fee_limit :
    Tendsto (fun i => (D.K + 2/p.a * p.fee (p.b.rounds i)) / p.b.B i) atTop (𝓝 0) := by
  have hr := ((p.b.large'.const_div_atTop 1).add p.b.slow).const_mul (1+(p.levels : ℝ))
  have h := (p.b.large'.const_div_atTop D.K).add
    (((p.b.large'.const_div_atTop p.H).add hr).const_mul (2/p.a))
  simpa only [fee, Run.rent,add_zero,mul_zero,← add_div,← mul_div_assoc] using h

end Setup

lemma impossible [Uncountable I] (D : Clash.{d,v} σ t) : False := by
  obtain ⟨p⟩ := D.setup
  have h := ((p.gap_limit.mul_const D.price).add p.decay_limit).add p.fee_limit
  rw [add_zero,add_zero,mul_comm _ D.price] at h
  exact p.small.not_ge (ge_of_tendsto' h
    (fun i => p.inequality (Nat.cast_pos.mp (p.b.positive i)) i))

end Clash
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
