module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Collision.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Collision.Finite
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

namespace Collision
open Real Filter Topology

private def energyAt (r : ℝ) (n : ℕ) : ℕ := ⌊r*n⌋₊ ^ 2

private lemma energy_lim {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => energyAt r n / (n:ℝ)^2) atTop (𝓝 (r^2)) := by
  simpa only [Function.comp_def, energyAt, Nat.cast_pow, div_pow] using
    ((tendsto_nat_floor_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop).pow 2

private lemma energy_bound {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, energyAt r n ≤ n^3 := by
  filter_upwards [(energy_lim hr).eventually (gt_mem_nhds (show r^2 < r^2+1 by linarith)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r^2+1)),
    eventually_gt_atTop 0] with n hn hk hn0
  change energyAt r n / (n:ℝ)^2 < _ at hn
  have h := (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp (hn.le.trans hk)
  rw [← pow_succ'] at h
  exact_mod_cast h

private def Rate (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => log (N (n^2)) / n) atTop (𝓝 c)

private lemma log_lim {c t : ℝ} (hc : 0 < c) (h : Rate c) (ht : 0 < t) :
    Tendsto (fun n => log (N (energyAt (t/c) n)) / n) atTop (𝓝 t) := by
  have hr := div_pos ht hc
  have ha : Tendsto (fun n : ℕ => ⌊t/c*n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  have H := (h.comp ha).mul
    ((tendsto_nat_floor_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop)
  rw [mul_div_cancel₀ _ hc.ne'] at H
  apply H.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  dsimp [Function.comp_def, energyAt]
  rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]

private lemma log_loss :
    Tendsto (fun n : ℕ => log ((n:ℝ)^7) / n) atTop (𝓝 0) := by
  simp_rw [log_pow, mul_div_assoc]
  simpa [Function.comp_def] using
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
      ((7:ℕ):ℝ))

private lemma wire {c t r : ℝ} (hc : 0 < c) (h : Rate c) (ht : 0 < t) (hr : t < r) :
    ∀ᶠ n : ℕ in atTop,
      (2*(n^3)^2+1) * ⌈exp (n*t)⌉₊ ≤ N (energyAt (r/c) n) := by
  filter_upwards [(log_loss.add (tendsto_const_nhds (x := t))).eventually_lt
    (log_lim hc h (ht.trans hr)) (by simpa), eventually_ge_atTop 6] with n hn hn6
  have hn6' : (6:ℝ) ≤ n := by exact_mod_cast hn6
  have hn0 : (0:ℝ) < n := by linarith
  have := N_pos (energyAt (r/c) n)
  suffices (2*((n:ℝ)^3)^2+1) * ⌈exp (n*t)⌉₊ ≤ (N (energyAt (r/c) n) : ℝ) by
    exact_mod_cast this
  calc
    _ ≤ (2*((n:ℝ)^3)^2+1) * (2*exp (n*t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he : 1 ≤ exp (n*t) := one_le_exp_iff.mpr (by positivity)
      linarith [Nat.ceil_lt_add_one (exp_pos (n*t)).le]
    _ ≤ (n:ℝ)^7 * exp (n*t) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : (1:ℝ) ≤ (n:ℝ)^6 := one_le_pow₀ (by linarith)
      nlinarith
    _ ≤ _ := by
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_exp]
      field_simp at hn
      linarith

private lemma rank {c p r : ℝ} (hc : 0 < c) (h : Rate c) (hr : 0 < r) (hp : r < p) :
    ∀ᶠ n : ℕ in atTop, ∀ e ≤ n^3,
      N (energyAt (r/c) n) * (e+1) ≤ ⌊exp (n*p)⌋₊ := by
  filter_upwards [((log_lim hc h hr).add log_loss).eventually_lt
    (tendsto_const_nhds (x := p)) (by simpa), eventually_ge_atTop 2] with n hn hn2
  intro e he
  have hn0 : 0 < n := by omega
  have : e + 1 ≤ n^7 := calc
    _ ≤ n^4 := by
      have : 1 ≤ n^3 := Nat.one_le_pow _ _ hn0
      nlinarith
    _ ≤ _ := Nat.pow_le_pow_right hn0 (by decide)
  refine (Nat.mul_le_mul_left _ this).trans (Nat.le_floor ?_)
  have := N_pos (energyAt (r/c) n)
  push_cast
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp]
  rw [← add_div, div_lt_iff₀ (by positivity)] at hn
  linarith

theorem eventually_crosses_core {t u p q : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hp : 0 < p) (hq : 0 < q)
    (h : 2 * (t^2 + u^2) < p^2 + q^2) :
    ∀ᶠ n : ℕ in atTop, Crosses
      (Fin ⌈Real.exp (n*t)⌉₊) (Fin ⌈Real.exp (n*u)⌉₊)
      ⌊Real.exp (n*p)⌋₊ ⌊Real.exp (n*q)⌋₊ := by
  obtain ⟨c,hc,hc'⟩ := exists_rate
  have H : ∀ᶠ d : ℝ in 𝓝[>] 0,
      2*((t+d)^2 + (u+d)^2) < (p-d)^2 + (q-d)^2 := by
    have h1 : Continuous (fun d => 2*((t+d)^2 + (u+d)^2)) := by fun_prop
    have h2 : Continuous (fun d => (p-d)^2 + (q-d)^2) := by fun_prop
    exact ((h1.tendsto 0).eventually_lt (h2.tendsto 0) (by simpa)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨d,hd,hd0,hpd,hqd⟩ := (H.and ((eventually_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)).and
     (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hq))))).exists
  change 0 < d at hd0
  have ht' := add_pos ht hd0
  have hu' := add_pos hu hd0
  have hp' := sub_pos.mpr hpd
  have hq' := sub_pos.mpr hqd
  have hd' : 2*(((t+d)/c)^2 + ((u+d)/c)^2) < ((p-d)/c)^2 + ((q-d)/c)^2 := by
    simp only [div_pow, ← add_div, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hd (by positivity)
  have E := (((energy_lim (div_pos ht' hc)).add (energy_lim (div_pos hu' hc))).const_mul 2
    ).eventually_lt ((energy_lim (div_pos hp' hc)).add (energy_lim (div_pos hq' hc))) hd'
  filter_upwards [eventually_gt_atTop 0, E,
    energy_bound (div_pos ht' hc), energy_bound (div_pos hu' hc),
    wire hc hc' ht (lt_add_of_pos_right _ hd0), wire hc hc' hu (lt_add_of_pos_right _ hd0),
    rank hc hc' hp' (sub_lt_self _ hd0), rank hc hc' hq' (sub_lt_self _ hd0)]
    with n hn en te ue wt wu rp rq
  refine crosses_of_energy te ue wt wu ?_ (rp _ te) (rq _ te)
  rw [← add_div, ← add_div, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right (by positivity)] at en
  exact_mod_cast en.le

end Collision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
