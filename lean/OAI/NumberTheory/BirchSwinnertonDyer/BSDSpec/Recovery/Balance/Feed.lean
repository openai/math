module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Flux
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget

/-!
# Injecting prime energy into the balanced system
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance
open Finset Real Filter Topology
set_option autoImplicit false

open Complex (I)
open Moment

variable (T U : Target)

@[expose] public def lead (Y : ℝ) (n : ℕ) : ℂ :=
  ((T.flux n : ℂ) - U.flux n) * Complex.exp (-I*Y*log n)

lemma lead_norm (Y n) : ‖lead T U Y n‖ = |T.flux n - U.flux n| := by
  rw [lead, ← Complex.ofReal_sub]
  generalize log n = x
  rw [norm_mul,Complex.norm_real,norm_eq_abs,Complex.norm_exp]
  simp

lemma flux_bound {n : ℕ} (hn : 1 ≤ n) :
    |T.flux n| * exp (log n / 2) ≤ 2*(T.g:ℝ)*log n := by
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  by_cases h : IsPrimePow n
  swap
  · rw [T.flux_zero h,abs_zero,zero_mul]
    exact mul_nonneg (by positivity) (log_nonneg n1)
  obtain ⟨p,k,hp',hk,rfl⟩ := h
  have hp := Nat.prime_iff.mpr hp'
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have p0 : 0 < (p:ℝ) := by linarith
  have le : log p ≤ log (p^k : ℕ) :=
    log_le_log p0 (by rw [Nat.cast_pow]; exact le_self_pow₀ p1 hk.ne')
  rw [T.flux_primePow hp hk, abs_div, abs_mul, abs_neg, abs_of_nonneg (log_nonneg p1),
    abs_of_pos (by linarith : 0 < ((p^k:ℕ):ℝ)),
    exp_half, exp_log (by linarith)]
  calc
    _ ≤ log p * (2*T.g * √p^k) / (p^k:ℕ) * √(p^k:ℕ) := by
      have := log_nonneg p1
      gcongr
      exact T.trace_bound p k
    _ = 2*T.g*log p := by
      have e : √p^k = √((p:ℝ)^k) := by
        apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
        rw [sq_sqrt (by positivity), pow_right_comm, sq_sqrt p0.le]
      rw [Nat.cast_pow,e]
      field_simp
      rw [sq_sqrt (by positivity)]
    _ ≤ _ := by gcongr

public lemma exp_room {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ ℓ in atTop, C * ℓ ≤ exp (a * ℓ) := by
  have hit : Tendsto (fun x => a*x) atTop atTop := tendsto_id.const_mul_atTop ha
  have lim : Tendsto (fun ℓ => C * ℓ * exp (-(a*ℓ))) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hit).const_mul (C/a)
    rw [mul_zero] at h
    exact h.congr' (.of_forall fun ℓ => by rw [Function.comp_apply, pow_one]; field_simp)
  filter_upwards [lim.eventually (ge_mem_nhds zero_lt_one)] with ℓ h
  rw [exp_neg, ← div_eq_mul_inv,div_le_one (exp_pos _)] at h
  exact h

lemma early {a : ℝ} (ha : 0 < a) : ∀ᶠ ℓ in atTop, ∀ Y n, n ∈ terms ℓ →
    ‖lead T U Y n‖ ≤ exp (a*ℓ - log n / 2) := by
  filter_upwards [exp_room ha (16*((T.g:ℝ)+U.g))] with ℓ big Y n hn
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have log_le : log n ≤ 8*ℓ :=
    (log_le_iff_le_exp (by positivity)).mpr ((Nat.cast_le.mpr hn2).trans
      (Nat.floor_le (exp_pos _).le))
  rw [lead_norm, exp_sub, le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ (|T.flux n| + |U.flux n|) * exp (log n / 2) :=
      mul_le_mul_of_nonneg_right (abs_sub _ _) (exp_pos _).le
    _ ≤ 2*((T.g:ℝ)+U.g) * log n := by linarith [flux_bound T hn1,flux_bound U hn1]
    _ ≤ 2*((T.g:ℝ)+U.g) * (8*ℓ) := by gcongr
    _ ≤ _ := by linarith

lemma ample {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b + 50*a ≤ 1/2) :
    ∀ᶠ ℓ in atTop, Room a b ℓ := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (4/a),
    eventually_ge_atTop (slope a), exp_room ha 16] with ℓ high wide tall many
  exact ⟨ha,hb,h,high,(div_le_iff₀' ha).mp wide, by linarith [add_one_le_exp (50*ℓ)], many⟩

public lemma feed (hne : ¬ T.A.Isogenous U.A)
    (g : ℕ) (hg : 1 ≤ g) (ht : T.g ≤ g) (hu : U.g ≤ g)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : b + 50*a ≤ 1/2)
    (goal : 1/2-b < 1 / (16*(g:ℝ)^2)) :
    ∀ᶠ ℓ in atTop, ∀ Y, Ready a b ℓ (lead T U Y) := by
  obtain ⟨c,hc,hv⟩ := Prime.energy T U hne g hg ht hu (1/2-b) (by linarith) goal
  obtain ⟨v₀,hv₀⟩ := eventually_atTop.1 hv
  filter_upwards [eventually_ge_atTop v₀, eventually_ge_atTop (4 * exp (slope a) / c),
    ample ha hb h, early T U ha] with ℓ lv tall room sm Y
  refine ⟨room, sm Y, (fun n hn => by rw [lead,T.flux_zero hn,U.flux_zero hn]; simp), ?_⟩
  rintro v ⟨vlo,vhi⟩
  obtain ⟨s,hs,en⟩ := hv₀ v (by linarith [room.high])
  refine ⟨s,fun n hn => ?_,?_⟩
  · obtain ⟨p,lo,hi⟩ := hs n hn
    exact ⟨mem_Icc.mpr ⟨p.pos, Nat.le_floor ((log_le_iff_le_exp
      (Nat.cast_pos.mpr p.pos)).mp (by linarith [room.high]))⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

  · simp_rw [energy, lead_norm,sq_abs]
    rw [show slope a - 2*b*v = slope a + (-(1-2*(1/2-b)))*v by ring,
      exp_add, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) en
    rw [← div_le_iff₀' hc]
    linarith [room.high]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance
