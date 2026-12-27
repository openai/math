module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.CorrectArea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Record
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.LocalLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Ray

/-!
# Corrected potential and derivative

Regularized potentials and their list of logarithmic singularities.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Complex Filter Metric Set
open scoped Topology

def region (H : ℕ) : Set ℂ := {z | ‖z‖ ≤ 3 * H ∨ 1 ≤ z.re}

def poles (T : Target) (H : ℕ) : Finset ℂ :=
  (T.spectrum.finite (3 * H)).toFinset

lemma mem_poles {T : Target} {H : ℕ} {z : ℂ} :
    z ∈ poles T H ↔ ‖z‖ ≤ 3 * H ∧ z ∈ T.poles := by
  rw [poles, Set.Finite.mem_toFinset, mem_inter_iff, mem_closedBall_zero_iff]

def ringChunk (t : ℕ → ℤ) (H d : ℕ) : Sheet :=
  (Finset.Icc (- (H:ℤ)^3) ((H:ℤ)^3)).toList.map (fun k => (site d k, a t d))

def ringPoles (t : ℕ → ℤ) (H N : ℕ) : Sheet :=
  (List.range N).flatMap (ringChunk t H)

def firstSheet (T : Target) (H : ℕ) : Sheet :=
  (poles T H).toList.map fun z => (z, T.m z)

/-- The full list of locations and residues for the corrected
derivative in `region`, allowing zero-weight and extra terms
outside `region`. -/
def ledger (T : Target) (H N : ℕ) : Sheet :=
  firstSheet T H ++ ringPoles (tr T) H N

lemma ringPoles_congr {t u : ℕ → ℤ} {N : ℕ} (h : ∀ m < N, t m = u m) (H : ℕ) :
    ringPoles t H N = ringPoles u H N := by
  unfold ringPoles
  apply List.flatMap_congr
  intro d hd
  unfold ringChunk
  rw [a_congr h (List.mem_range.mp hd)]

lemma ringPoles_re {t : ℕ → ℤ} {H N : ℕ} {p : ℂ × ℝ} (hp : p ∈ ringPoles t H N) :
    p.1.re = -1 := by
  obtain ⟨_,_,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
  exact site_re _ _

lemma ledger_mem {T : Target} {H N : ℕ} {p : ℂ × ℝ} (hp : p ∈ ledger T H N) :
    p.1 ∈ T.poles ∨ p.1.re = -1 := by
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact .inl (mem_poles.mp (Finset.mem_toList.mp hz)).2
  · exact .inr (ringPoles_re h)

open InnerProductSpace

lemma evalSum_ledger (T : Target) (H N : ℕ) (f : ℂ → ℂ) :
    evalSum (ledger T H N) f = (∑ z ∈ poles T H, (T.m z : ℂ) * f z) +
      evalSum (ringPoles (tr T) H N) f := by
  rw [ledger, firstSheet, evalSum_append, evalSum_toList]
  simp only [real_smul]

lemma evalSum_ringPoles (t : ℕ → ℤ) (H N : ℕ) (f : ℂ → ℂ) :
    evalSum (ringPoles t H N) f =
      ∑ d ∈ Finset.range N, ∑ k ∈ Finset.Icc (- (H:ℤ)^3) ((H:ℤ)^3),
        (a t d : ℂ) * f (site d k) := by
  unfold ringPoles
  induction N with
  | zero => simp [evalSum_nil]
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, evalSum_append, ih, Finset.sum_range_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ringChunk, evalSum_toList]
    simp only [real_smul, ofReal_ratCast]

def adjustment (t : ℕ → ℤ) (N : ℕ) (z : ℂ) : ℝ :=
  ∑ d ∈ Finset.range N, a t d * regLog (fun w => 1 - twist d w) z

def potential (T : Target) (N : ℕ) (z : ℂ) : ℝ :=
  T.v z + adjustment (tr T) N z

variable {T : Target} {H N d : ℕ} {z : ℂ}

lemma ledger_left {p : ℂ × ℝ} (hp : p ∈ ledger T H N) : p.1.re ≤ 1/2 :=
  (ledger_mem hp).elim
    (fun h => not_lt.mp (fun h' => Set.disjoint_left.mp T.spectrum.avoids h h'))
    (fun e => by rw [e]; norm_num)

lemma first_mass (T : Target) (hz : z ∈ region H) :
    evalSum (firstSheet T H) (pulse z) = T.m z := by
  rw [firstSheet, evalSum_toList, Finset.sum_eq_single z]
  · simp [pulse]
  · intro w _ hne; simp [pulse, Ne.symm hne]
  · intro hn
    have : T.m z = 0 := by
      by_contra h
      have hp := T.mem_poles.mpr h
      rcases hz with hz|hz
      · exact hn (mem_poles.mpr ⟨hz,hp⟩)
      · exact Set.disjoint_left.mp T.spectrum.avoids hp
          (show 1/2 < z.re from lt_of_lt_of_le (by norm_num) hz)
    simp [this]

/-- Even though zero may not be listed, its weight is recovered. -/
lemma ledger_center (T : Target) (H N : ℕ) :
    evalSum (ledger T H N) (pulse 0) = T.A.rank := by
  change evalSum (firstSheet T H ++ _) _ = _
  rw [evalSum_append, first_mass T (by left; simp), T.spectrum.center.1]
  rw [evalSum_zero, add_zero]
  intro p hp
  exact ite_eq_right (fun e => by simpa [← e] using ringPoles_re hp)

private lemma record_initial (T : Target) (H : ℕ) :
    Record (region H) T.v T.Q (firstSheet T H) where
  regular z hz := by
    rw [first_mass T hz]
    exact T.harmonic_reg z
  current z hz ha := by
    have hp : z ∉ T.poles := by
      rw [T.mem_poles, ← first_mass T hz]
      exact not_not.mpr (evalSum_zero _ _ (fun p hp => ite_eq_right (ha p hp)))
    exact ⟨T.spectrum.harmonic _ hp, (T.spectrum.wirtinger _ hp).symm⟩

private lemma site_unique (hd : 1 < d) : Function.Injective (site d) := by
  intro k l h
  have : (k : ℂ) *(2 * Real.pi * I) = (l : ℂ) * (2 * Real.pi * I) := by
    rw [← site_mul hd, h, site_mul hd]
  have hn : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  exact_mod_cast mul_right_cancel₀ hn this

private lemma coverage (hH : 6 ≤ H) (hd : 1 < d) (hd' : d ≤ H^2)
    {k : ℤ} (hz : site d k ∈ region H) :
    k ∈ Finset.Icc (- (H:ℤ)^3) ((H:ℤ)^3) := by
  have h6 : (6:ℝ) ≤ H := by exact_mod_cast hH
  have hs : ‖site d k‖ ≤ 3*H := by
    rcases hz with hz|hz
    · exact hz
    · rw [site_re] at hz; linarith
  rw [Finset.mem_Icc, ← abs_le]
  have hd0 : 0 < d := by omega
  suffices |(k:ℝ)| ≤ (H:ℝ)^3 by exact_mod_cast this
  calc
    _ ≤ _ := index_bound hd k
    _ ≤ 3*H * Real.log ((H:ℝ)^2) := by
      have := rate_pos hd
      gcongr
      exact_mod_cast hd'
    _ ≤ 3*H * (2*H) := by
      rw [Real.log_pow]; norm_num
      gcongr
      exact Real.log_le_self (by positivity)
    _ = 6 * (H:ℝ)^2 := by ring
    _ ≤ _ := by rw [pow_succ' _ 2]; gcongr

lemma twist_analytic (d : ℕ) (z : ℂ) : AnalyticAt ℂ (twist d) z :=
  (((analyticAt_const.add analyticAt_id).neg).mul analyticAt_const).cexp

private def D (d : ℕ) (z : ℂ) := 1 - twist d z

private lemma D_analytic (d : ℕ) (z : ℂ) : AnalyticAt ℂ (D d) z :=
  analyticAt_const.sub (twist_analytic d z)

private lemma D_deriv (d : ℕ) (z : ℂ) :
    deriv (D d) z = Real.log d * twist d z := by
  have h1 : HasDerivAt (fun w : ℂ => 1+w) 1 z := (hasDerivAt_id' z).const_add 1
  exact (((h1.neg.mul_const (Real.log d:ℂ)).cexp.const_sub 1).congr_deriv
    (by simp only [twist, Pi.neg_apply]; ring)).deriv

private lemma factor_current (h : twist d z ≠ 1) :
    Current (regLog (D d)) z (train d z) := by
  have := regLog_current (D_analytic d z) (sub_ne_zero.mpr (Ne.symm h))
  rw [D_deriv] at this
  exact this

private lemma factor_zero (hd : 1 < d) (h : twist d z = 1) :
    HarmonicAt (fun w => regLog (D d) w - Real.log ‖w-z‖) z :=
  regLog_zero (D_analytic d z) (sub_eq_zero.mpr h.symm)
    (by rw [D_deriv, h, mul_one]; exact ofReal_ne_zero.mpr (rate_pos hd).ne')

private lemma record_chunk (t : ℕ → ℤ) (hH : 6 ≤ H) (hd' : d ≤ H^2) :
    Record (region H) ((a t d:ℝ) • regLog (D d))
      (fun z => (a t d:ℂ) * train d z) (ringChunk t H d) := by
  by_cases hd : 1 < d
  swap
  · have h : ¬ IsPrimePow d := fun hp => hd hp.one_lt
    simp only [ringChunk, a_zero h, Rat.cast_zero, zero_mul, zero_smul]
    refine ⟨fun z _ => ?_, fun z _ _ => Current.const 0 z⟩
    rw [evalSum_toList]
    simp only [zero_smul, Finset.sum_const_zero, zero_mul, Pi.zero_apply, sub_zero]
    exact harmonicAt_const 0
  constructor
  · intro z hz
    rw [ringChunk, evalSum_toList]
    dsimp only
    by_cases h : twist d z = 1
    · obtain ⟨k,rfl⟩ := site_of_twist hd h
      rw [Finset.sum_eq_single_of_mem k (coverage hH hd hd' hz)]
      · rw [pulse, ite_eq_left rfl, smul_eq_mul, mul_one]
        simpa [Pi.smul_def, mul_sub] using
          (factor_zero hd h).const_smul (c := (a t d:ℝ))
      · intro l _ hne
        rw [pulse, ite_eq_right (fun he => hne (site_unique hd he.symm)), smul_zero]
    · rw [Finset.sum_eq_zero]
      · simp only [zero_mul, sub_zero]
        exact (factor_current h).harmonic.const_smul
      · intro k _
        have : z ≠ site d k := by rintro rfl; exact h (twist_site hd _)
        rw [pulse, ite_eq_right this, smul_zero]
  · intro z hz ha
    rw [← ofReal_ratCast]
    refine Current.smul (factor_current (fun e => ?_)) _
    obtain ⟨k,rfl⟩ := site_of_twist hd e
    exact ha (_, _) (List.mem_map.mpr
      ⟨k, Finset.mem_toList.mpr (coverage hH hd hd' hz), rfl⟩) rfl

private lemma record_ring (t : ℕ → ℤ) (hH : 6 ≤ H) {N : ℕ} (hN : N ≤ H^2) :
    Record (region H) (adjustment t N) (correction t N) (ringPoles t H N) := by
  unfold adjustment correction ringPoles
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact Record.zero _
  | succ N ih =>
    simp only [Finset.sum_range_succ, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h : N ≤ H^2 := N.le_succ.trans hN
    exact (ih h).add (record_chunk t hH h)

lemma corrected (T : Target) (hH : 6 ≤ H) (hN : N ≤ H^2) :
    Record (region H) (potential T N) (Q T N) (ledger T H N) :=
  (record_initial T H).add (record_ring _ hH hN)

private lemma anchor (T : Target) (N : ℕ) (z : ℂ) :
    Tendsto (fun t : ℝ => potential T N (z+t)) atTop (𝓝 0) := by
  have hx : Tendsto (fun t : ℝ => (z+t).re) atTop atTop := by
    simpa using tendsto_atTop_add_const_left _ z.re tendsto_id
  have h₁ : Tendsto (fun t : ℝ => T.v (z+t)) atTop (𝓝 0) := by
    obtain ⟨C,h⟩ := T.v_bound
    have e := Real.tendsto_exp_atBot.comp ((tendsto_neg_atBot_iff.mpr hx).atBot_div_const
      (by norm_num : (0:ℝ) < 2)) |>.const_mul C
    rw [mul_zero] at e
    refine squeeze_zero_norm' ?_ e
    exact (hx.eventually (eventually_ge_atTop 1)).mono (fun t ht => h _ ht)
  have h₂ (d : ℕ) : Tendsto (fun t : ℝ => (a (tr T) d:ℝ) * regLog (D d) (z+t)) atTop (𝓝 0) := by
    by_cases hd : IsPrimePow d
    swap
    · simp [a_zero hd]
    have h : Tendsto (fun t : ℝ => twist d (z+t)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_twist]
      exact Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atBot_iff.mpr (tendsto_atTop_add_const_left _ 1 hx)).atBot_mul_const
          (rate_pos hd.one_lt))
    have e : Tendsto (fun t : ℝ => D d (z+t)) atTop (𝓝 1) := by
      simpa using! h.const_sub 1
    have l := (e.norm.log (by simp)).const_mul (a (tr T) d:ℝ)
    rw [norm_one, Real.log_one, mul_zero] at l
    apply l.congr'
    filter_upwards [e.eventually_ne one_ne_zero] with t ht
    rw [regLog, ite_eq_right ht]
  have h := h₁.add (tendsto_finsetSum (Finset.range N) (fun d _ => h₂ d))
  rw [Finset.sum_const_zero, add_zero] at h
  exact h

lemma right_away (T : Target) (H N : ℕ) (hz : 1 ≤ z.re) : Away (ledger T H N) z := by
  rintro p hp rfl
  linarith [ledger_left hp]

lemma potential_decay (T : Target) (N : ℕ) (z : ℂ) (hN : 2 ≤ N) (hz : 1 ≤ z.re) :
    |potential T N z| ≤ 2 * (340 * amp T) * Real.exp ((1-z.re) * Real.log N) := by
  have := amp_pos T
  have hp (t : ℝ) (ht : 0 ≤ t) : 1 ≤ (z+t).re := by rw [add_re, ofReal_re]; linarith
  have k (t : ℝ) (ht : 0 ≤ t) :=
    (corrected T (by omega : 6 ≤ N+6) (by nlinarith : N ≤ (N+6)^2)).current _
      (.inr (hp t ht)) (right_away T _ _ (hp t ht))
  refine anchored (by positivity) ?_ (fun t ht => (k t ht).harmonic) (fun t ht => ?_) (anchor T N z)
  · have : (2:ℝ) ≤ N := by exact_mod_cast hN
    refine (le_trans ?_ (Real.log_le_log (by norm_num) this))
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  · rw [(k t ht).value, sub_sub, ← ofReal_re t, ← add_re]
    exact Q_decay T N _ hN (hp t ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
