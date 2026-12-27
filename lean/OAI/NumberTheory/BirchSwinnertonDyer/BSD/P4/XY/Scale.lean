module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.BridgeGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Packet scales

All depend on the asymptotic index `n : ℕ`, which measures the log-size of the
payload in the entropy argument. Three window depths, the longest still
quasipolynomial in `n`. Also a grid size `mesh`, now much larger (log
quasipolynomial), and the denominator scaling.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

/-- Crop for the final error comparison. Superpolynomial in `n`. -/
abbrev d : ℕ → ℕ := Hol.N

/-- Intermediate prefix (of Y). Superpolynomial in `d`. -/
def t (n : ℕ) : ℕ := Hol.N (d n) + d n + n + 10

/-- Full prefix. -/
def g (n : ℕ) : ℕ := t n ^ 2

/-- Grid scaling. -/
def mesh (n : ℕ) : ℕ := 2 ^ (d n ^ 30)

/-- Y denominator. -/
def scale (n : ℕ) : ℝ := (mesh n : ℝ) ^ 2

local notation "pc" => fun n : ℕ => ell n

section pos
variable (n : ℕ)

lemma d_pos : 0 < d n := Hol.N_pos _
lemma t_pos : 0 < t n := by unfold t; omega
lemma g_pos : 0 < g n := pow_pos (t_pos _) _
lemma mesh_pos : 0 < mesh n := pow_pos (by decide) _
lemma scale_pos : 0 < scale n := pow_pos (by exact_mod_cast mesh_pos n) _

lemma one_le_scale : 1 ≤ scale n := one_le_pow₀ (by exact_mod_cast mesh_pos n)

lemma le_d : n ≤ d n := by
  by_cases hn : 3 ≤ n
  · have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog := (Real.le_log_iff_exp_le hn0).mpr (Real.exp_one_lt_three.le.trans hn')
    have : (n : ℝ) ≤ Real.exp (Real.log n ^ 4) :=
      (Real.log_le_iff_le_exp hn0).mp (le_self_pow₀ hlog (by decide))
    exact_mod_cast (this.trans (Hol.D_le_N n) : (n : ℝ) ≤ d n)
  by_cases h : n ≤ 1
  · exact h.trans (d_pos n)
  have : n = 2 := by omega
  subst n
  have hb : 1 < Real.exp (Real.log (2 : ℕ) ^ 4) := by
    rw [Real.one_lt_exp_iff]
    norm_num
    positivity
  exact_mod_cast (hb.trans_le (Hol.D_le_N 2) : (1 : ℝ) < d 2)

lemma d_le_t : d n ≤ t n := by unfold t; omega
lemma le_t : n ≤ t n := (le_d _).trans (d_le_t _)
lemma t_le_g : t n ≤ g n := le_self_pow₀ (show 1 ≤ t n from t_pos _) (by decide)
lemma d_le_g : d n ≤ g n := (d_le_t _).trans (t_le_g _)
lemma le_g : n ≤ g n := (le_d _).trans (d_le_g _)

lemma g_le_d_t : g n ≤ d (t n) := by
  have ht : (10 : ℝ) ≤ t n := by unfold t; push_cast; linarith
  have hp : (0 : ℝ) < t n := by linarith
  have hlog : 2 ≤ Real.log (t n) := by
    rw [Real.le_log_iff_exp_le hp, show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have h : (g n : ℝ) ≤ Hol.D (t n) := by
    unfold g Hol.D
    rw [Nat.cast_pow, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    push_cast
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (hlog.trans (le_self_pow₀ (by linarith) (by decide)))
      (by linarith)
  exact_mod_cast (h.trans (Hol.D_le_N _) : (g n : ℝ) ≤ d (t n))

end pos

lemma tendsto_d : Tendsto d atTop atTop := Hol.tendsto_N
lemma tendsto_t : Tendsto t atTop atTop := tendsto_atTop_mono le_t tendsto_id
lemma tendsto_g : Tendsto g atTop atTop := tendsto_atTop_mono le_g tendsto_id
lemma tendsto_pc : Tendsto pc atTop atTop := tendsto_ell_atTop.comp tendsto_natCast_atTop_atTop

lemma log_mesh (n : ℕ) : Real.log (mesh n) = (d n : ℝ)^30 * Real.log 2 := by
  simp only [mesh, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

lemma poly_pc : Poly (fun n : ℕ => (n : ℝ)) pc :=
  Moderate.refl _

lemma d_poly : Poly (fun n => (d n : ℝ)) (fun n => (n : ℝ)) := by
  refine (Poly.refl _).of_le' fun n => ?_
  simpa using le_d n

lemma d_poly_pc : Poly (fun n => (d n : ℝ)) pc :=
  d_poly.trans poly_pc

lemma moderate_id : Moderate pc (fun n => (n : ℝ)) := Poly.refl _

lemma poly_log : Poly pc (fun n => Real.log n) := by
  refine (Poly.refl _).of_le' fun n => ?_
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]
  unfold ell
  apply Real.log_le_log (by positivity)
  rw [abs_of_nonneg (by positivity)]
  linarith

lemma moderate_d : Moderate pc (fun n => (d n : ℝ)) := by
  refine ((Moderate.const _ 2).mul (poly_log.pow 4).exp).of_le' fun n => ?_
  rw [abs_of_nonneg (by positivity)]
  exact Hol.N_le _

lemma moderate_t : Moderate pc (fun n => (t n : ℝ)) := by
  unfold t
  push_cast
  exact ((((moderate_d.comp d).mono moderate_d).add moderate_d).add moderate_id).add
    (Moderate.const _ 10)

lemma moderate_g : Moderate pc (fun n => (g n : ℝ)) := by
  unfold g
  push_cast
  exact moderate_t.pow 2

lemma moderate_mesh : Moderate (fun n => (d n : ℝ)) (fun n => (mesh n : ℝ)) := by
  refine (((Poly.refl _).pow 30).mul (Poly.const _ (Real.log 2))).exp.congr fun n => ?_
  rw [← log_mesh, Real.exp_log (by exact_mod_cast mesh_pos n)]

lemma moderate_scale : Moderate (fun n => (d n : ℝ)) scale := moderate_mesh.pow 2

lemma pow_le_d (C : ℝ) (k : ℕ) : ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^k ≤ d n := by
  filter_upwards [Hol.pow_le_D C k] with n h
  exact h.trans (Hol.D_le_N _)

lemma pow_le_t (C : ℝ) (k : ℕ) : ∀ᶠ n : ℕ in atTop, C * (d n : ℝ)^k ≤ t n := by
  filter_upwards [tendsto_d.eventually (pow_le_d C k)] with n h
  refine h.trans ?_
  exact_mod_cast (show d (d n) ≤ t n by unfold t d; omega)

lemma pow_le_mul_d (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^k ≤ ε * d n := by
  filter_upwards [pow_le_d ε⁻¹ k] with n h
  exact (inv_mul_le_iff₀ hε).mp h

lemma pow_le_mul_t (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (d n : ℝ)^k ≤ ε * t n := by
  filter_upwards [pow_le_t ε⁻¹ k] with n h
  exact (inv_mul_le_iff₀ hε).mp h

lemma poly_le_mul_d {α : Type*} {n : α → ℕ} {y : α → ℝ}
    (hy : Poly (fun i => (n i : ℝ)) y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in comap n atTop, y i ≤ ε * d (n i) := by
  have ht : Tendsto n (comap n atTop) atTop := tendsto_comap
  obtain ⟨k,hk⟩ := hy.eventually_lt_pow (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [hk, ht.eventually (pow_le_mul_d k hε)] with i h h'
  exact (le_abs_self _).trans (h.le.trans h')

lemma poly_le_mul_t {α : Type*} {n : α → ℕ} {y : α → ℝ}
    (hy : Poly (fun i => (d (n i) : ℝ)) y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in comap n atTop, y i ≤ ε * t (n i) := by
  have ht : Tendsto n (comap n atTop) atTop := tendsto_comap
  obtain ⟨k,hk⟩ := hy.eventually_lt_pow
    (tendsto_natCast_atTop_atTop.comp (tendsto_d.comp ht))
  filter_upwards [hk, ht.eventually (pow_le_mul_t k hε)] with i h h'
  exact (le_abs_self _).trans (h.le.trans h')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
