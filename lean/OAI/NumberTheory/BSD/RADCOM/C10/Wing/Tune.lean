module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Rotor
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Defs

/-!
# Numerical setup for the rotor

First pick slack η, then short parameter θ. This file also calculates
exit ranks, lower bounds on long lengths, payment scale τ and the higher
penalty T.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing

abbrev Leaves (D : Type) (n : ℕ) := D × Fin n

def factor (s : Kit) (D : Type) [Fintype D] (r : ℝ) : ℝ :=
  r ^ (s.a * Fintype.card D)

theorem factor_pos (s : Kit) (D : Type) [Fintype D] {r : ℝ} (h : 0 < r) :
    0 < factor s D r := pow_pos h _

variable {s : Kit} {D : Type} [Fintype D]

structure Tune (s : Kit) (p : Params D) where
  η : ℝ
  θ : ℝ
  η_pos : 0 < η
  η_le : η ≤ 1
  budget : 32 * η ≤ p.ε
  θ_pos : 0 < θ
  θ_le : θ ≤ p.c / 4
  slack : factor s D (1 / (1 - θ)) ≤ 1 + η

open Filter Topology in
theorem exists_tune (s : Kit) (p : Params D) : Nonempty (Tune s p) := by
  obtain ⟨η,hη,h₁,hε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 32 * η ≤ p.ε :=
    ⟨min 1 (p.ε / 32), lt_min zero_lt_one (by linarith only [p.ε_pos]), min_le_left ..,
      by linarith only [min_le_right 1 (p.ε / 32)]⟩
  have h : ContinuousAt (fun θ => factor s D (1 / (1 - θ))) 0 := by
    unfold factor
    fun_prop (disch := simp)
  have hs : ∀ᶠ θ : ℝ in 𝓝[>] 0, factor s D (1 / (1 - θ)) ≤ 1 + η :=
    h.continuousWithinAt.eventually (ge_mem_nhds (by simpa [factor]))
  have hc : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Set.Ioc 0 (p.c / 4) :=
    Ioc_mem_nhdsGT (by linarith only [p.c_pos])
  obtain ⟨θ, hs, hl, hu⟩ := (hs.and hc).exists
  exact ⟨⟨η,θ,hη,h₁,hε,hl,hu,hs⟩⟩

def lengths (s : Kit) (D : Type) (n : ℕ) (r : ℝ) (k : Leaves D n) : ℝ :=
  Sweep.length s.a r k.2

omit [Fintype D] in
theorem lengths_pos (s : Kit) (n : ℕ) (r : ℝ) (k : Leaves D n) : 0 < lengths s D n r k :=
  Sweep.length_pos ..

theorem prod_lengths {n} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ∏ k, lengths s D n r k = factor s D r := by
  rw [Fintype.prod_prod_type]
  simp [lengths, Sweep.prod_length _ hn hr, factor, pow_mul]

variable {p : Params D}

namespace Tune

variable (a : Tune s p)

def r₀ : ℝ := (1 - a.θ) * p.R + a.θ

def u : ℝ := 1 - a.θ

def w (r : ℝ) : ℝ := r - a.θ

def step : ℝ := a.u * p.δ

def τ (n : ℕ) : ℝ := a.step / n

def long (n : ℕ) := lengths s D n a.r₀
def short (n : ℕ) := lengths s D n a.θ

theorem θ_one : a.θ < 1 := by linarith only [a.θ_le,p.c_le]

theorem u_pos : 0 < a.u := sub_pos.mpr a.θ_one

theorem u_le : a.u ≤ 1 := sub_le_self _ a.θ_pos.le

theorem w_pos {r} (hr : 1 ≤ r) : 0 < a.w r :=
  sub_pos.mpr (a.θ_one.trans_le hr)

theorem step_pos : 0 < a.step := mul_pos a.u_pos p.δ_pos

theorem step_le : a.step ≤ p.δ := mul_le_of_le_one_left p.δ_pos.le a.u_le

theorem τ_pos {n} (hn : 0 < n) : 0 < a.τ n := div_pos a.step_pos (by positivity)

theorem κ_mem {r} (hr : 1 ≤ r) :
    factor s D (r / a.w r) ∈ Set.Icc 1 (1 + a.η) := by
  have lo : 1 ≤ r / a.w r := (one_le_div (a.w_pos hr)).mpr (sub_le_self _ a.θ_pos.le)
  refine ⟨one_le_pow₀ lo, le_trans (pow_le_pow_left₀ (zero_le_one.trans lo) ?_ _) a.slack⟩
  rw [div_le_div_iff₀ (a.w_pos hr) (sub_pos.mpr a.θ_one)]
  unfold w
  linarith only [mul_le_mul_of_nonneg_right hr a.θ_pos.le]

theorem r₀_two : 2 ≤ a.r₀ := by
  unfold r₀
  linarith only [mul_le_mul_of_nonneg_left p.le_R (sub_nonneg.mpr a.θ_one.le),
    a.θ_le,p.c_le]

theorem r₀_one : 1 ≤ a.r₀ := one_le_two.trans a.r₀_two

theorem r₀_pos : 0 < a.r₀ := zero_lt_one.trans_le a.r₀_one

theorem factor_r₀ : factor s D a.r₀ ≤ p.bound s := by
  refine pow_le_pow_left₀ a.r₀_pos.le ?_ _
  have h : 1 ≤ p.R := by linarith only [p.le_R]
  unfold r₀
  linarith only [mul_le_mul_of_nonneg_left h a.θ_pos.le]

theorem shift₀ : a.step / a.w a.r₀ = p.z := by
  rw [w,r₀,add_sub_cancel_right,step]
  exact mul_div_mul_left _ _ a.u_pos.ne'

theorem shift₁ : a.step / a.w 1 = p.δ := by
  change a.u * p.δ / a.u = _
  field_simp [a.u_pos.ne']

theorem long_one (n) : 1 ≤ a.long n :=
  fun _ => Sweep.one_le_length _ a.r₀_one _

theorem length_lower {n} (i : Fin n) :
    (1 / 2) / n ≤ Sweep.length s.a a.r₀ i - 1 := by
  have rate : 1 / 2 ≤ Sweep.rate a.r₀ (i / n) := by
    unfold Sweep.rate
    rw [le_div_iff₀ (Sweep.path_pos a.r₀_pos (Sweep.frac_mem i))]
    unfold Sweep.path
    linarith only [a.r₀_two,
      mul_le_mul_of_nonneg_right (Sweep.frac_mem i).2 (sub_nonneg.mpr a.r₀_one)]
  rw [le_sub_iff_add_le, add_comm]
  apply le_trans _ (Sweep.length_lower _ a.r₀_pos _)
  gcongr
  exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast s.pos)).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right rate (by positivity)) (by positivity))

theorem slack_t {n} (hn : 0 < n) :
    a.τ n * p.t ≤ 1 ∧ (∀ k, a.τ n * p.t ≤ a.long n k - 1) ∧
      Fintype.card (Leaves D n) * (a.τ n * p.t) ≤ p.c / 4 := by
  have np : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have st := mul_nonneg a.step_pos.le p.t_nonneg
  have h := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a.step_le p.t_nonneg) (by positivity)).trans p.small
  have st' : a.step * p.t ≤ 1 / 2 := calc
    _ ≤ a.step * p.t * (Fintype.card D + 1 : ℝ) :=
      le_mul_of_one_le_right st (by simp)
    _ ≤ _ := h.trans (by linarith only [p.c_le])
  rw [τ, div_mul_eq_mul_div]
  refine ⟨(div_le_self st np).trans (st'.trans (by norm_num)), fun k =>
    (div_le_div_of_nonneg_right st' (by positivity)).trans (a.length_lower k.2), ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc,
    mul_div_cancel₀ _ (by positivity)]
  linarith only [h,st]

structure High (n : ℕ) (T : ℝ) : Prop where
  gt : p.t < T
  large : 1 ≤ a.τ n * T
  length (k) : a.long n k - 1 ≤ a.τ n * T

theorem exists_high {n} (hn : 0 < n) : ∃ T, a.High n T := by
  obtain ⟨H,hH⟩ := (Set.finite_range (a.long n)).bddAbove
  obtain ⟨T,hT⟩ := exists_gt (max p.t (max 1 H / a.τ n))
  have h : max 1 H ≤ a.τ n * T :=
    (div_le_iff₀' (a.τ_pos hn)).mp ((le_max_right ..).trans hT.le)
  exact ⟨T,(le_max_left ..).trans_lt hT,(le_max_left ..).trans h, fun k =>
    ((sub_le_self _ zero_le_one).trans (hH (Set.mem_range_self k))).trans
      ((le_max_right ..).trans h)⟩

/-- Sufficiently large height provides the query width. -/
structure Tall (n : ℕ) (d : ℝ) : Prop where
  one : 1 ≤ d * s.a
  long (k) : a.long n k ≤ d * s.a

theorem Tall.short {n d} (h : a.Tall n d) (k) : a.short n k ≤ d * s.a :=
  (Sweep.length_le_one _ a.θ_one.le _).trans h.one

open Filter in
theorem eventually_tall (n) : ∀ᶠ d in atTop, a.Tall n d := by
  obtain ⟨H,hH⟩ := (Set.finite_range (a.long n)).bddAbove
  filter_upwards [eventually_ge_atTop (max 1 H / s.a)] with d hd
  have h := (div_le_iff₀ (by exact_mod_cast s.pos)).mp hd
  exact ⟨(le_max_left ..).trans h, fun k =>
    (hH (Set.mem_range_self k)).trans ((le_max_right ..).trans h)⟩

end Tune

end OAI.NumberTheory.BSD.RADCOM.C10.Wing
