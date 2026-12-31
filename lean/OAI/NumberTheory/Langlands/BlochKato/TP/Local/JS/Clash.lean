module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Lift

/-!
# Tests detecting impossible lags

We are given an adjugate estimate (cost C) and an incompatible lag at some
large alphabet degree f. We prepare depth clashes. One side can die on
a window while the other reaches the final whole unit of duration; we
need the window not too long for the adjugate estimate to detect this.

All incompatible lags can be detected in bounded windows due to strict
phase separation and discreteness of lags. Thus we may take f sufficiently
large, detecting them all.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Real Filter

variable {p : ℕ} [Fact p.Prime]

/-- A y-pin of duration t can be covered by an x-pin of duration
fx+exp(-l)*t, and conversely an x-pin of duration S by y-pin
of duration fy+exp(h)*S.

Clash for x and y Teich elements of depths u and v: on specified
phases, on an x-window of duration S, one stops and the other
can reach final unit-duration tail. Includes some slack. -/
def Clash (U V : Sector p) (l h fx fy S u v : ℝ) : Prop :=
  ((∀ r ∈ U, S+1 ≤ r.h * u) ∧
    ∃ t, 1 ≤ t ∧ (∀ r ∈ V, r.h * v ≤ t-1) ∧ fx + exp (-l)*t ≤ S-1) ∨
  ((∀ r ∈ U, r.h * u ≤ S-2) ∧ (∀ r ∈ V, fy + exp h*S + 1 ≤ r.h * v))

private lemma magnify_left {r a b : ℝ} (hr : 1 < r) (ha : 0 < a) (hb : 0 < b)
    (z : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ i : ℤ, b*r^i < a → z ≤ (a-b*r^i) * H := by
  obtain ⟨n, hlo, hhi⟩ := exists_mem_Ioc_zpow (div_pos ha hb) hr
  have pos := sub_pos.mpr ((lt_div_iff₀' hb).mp hlo)
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually
    (eventually_ge_atTop z)] with H hH i hi
  have lt := (zpow_lt_zpow_iff_right₀ hr).mp (((lt_div_iff₀' hb).mpr hi).trans_le hhi)
  refine hH.trans (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl ?_) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left ((zpow_right_strictMono₀ hr).monotone (by omega)) hb.le

private lemma magnify_right {r a b : ℝ} (hr : 1 < r) (ha : 0 < a) (hb : 0 < b)
    (z : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ i : ℤ, a < b*r^i → z ≤ (b*r^i-a) * H := by
  obtain ⟨n, hlo, hhi⟩ := exists_mem_Ico_zpow (div_pos ha hb) hr
  have pos := sub_pos.mpr ((div_lt_iff₀' hb).mp hhi)
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually
    (eventually_ge_atTop z)] with H hH i hi
  have lt := (zpow_lt_zpow_iff_right₀ hr).mp (hlo.trans_lt ((div_lt_iff₀' hb).mpr hi))
  refine hH.trans (mul_le_mul_of_nonneg_right (sub_le_sub ?_ le_rfl) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left ((zpow_right_strictMono₀ hr).monotone (by omega)) hb.le

/-- Phases force a clash at every incompatible lag. -/
def Separate (U V : Sector p) (l h : ℝ) (bad : ℤ → Prop) : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    (∀ r ∈ U, r.h ∈ Set.Icc a b) ∧ (∀ r ∈ V, r.h ∈ Set.Icc c d) ∧
    ∀ i, bad i →
      exp (-l) * d * (p:ℝ)^i < a ∨ exp h * b < c * (p:ℝ)^i

variable {U V : Sector p} {l h : ℝ} {bad : ℤ → Prop}

private lemma select (sep : Separate U V l h bad) (fx fy : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ H : ℕ, ∀ i, bad i →
      ∃ S : ℝ, 2 ≤ S ∧ S ≤ M ∧ Clash U V l h fx fy S H ((p:ℝ)^i*H) := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hu,hv,miss⟩ := sep
  obtain ⟨H,left,right,big⟩ :=
    ((magnify_left hp ha (mul_pos (exp_pos (-l)) hd) (fx + exp (-l) + 2)).and
    ((magnify_right hp (mul_pos (exp_pos h) hb) hc (fy + 2*exp h + 1)).and
      ((tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually (eventually_ge_atTop 3)))).exists
  have big' : 3 ≤ a * H := big
  refine ⟨max (a*H-1) (b*H+2), le_max_of_le_right (by positivity), H, ?_⟩
  intro i hi
  have hw : 0 ≤ (p:ℝ)^i*H := by positivity
  rcases miss i hi with e|e
  · refine ⟨a*H-1, by linarith only [big'], le_max_left .., .inl ⟨?_, ?_⟩⟩
    · intro r hr
      rw [sub_add_cancel]
      exact mul_le_mul_of_nonneg_right (hu r hr).1 (by positivity)
    · refine ⟨d * ((p:ℝ)^i*H) + 1, le_add_of_nonneg_left (mul_nonneg hd.le hw),
        fun r hr => ?_, ?_⟩
      · rw [add_sub_cancel_right]
        exact mul_le_mul_of_nonneg_right (hv r hr).2 hw
      · linarith only [left i e]
  · refine ⟨b*H+2, le_add_of_nonneg_left (by positivity), le_max_right .., .inr ⟨?_, ?_⟩⟩
    · intro r hr
      rw [add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_right (hu r hr).2 (by positivity)
    · intro r hr
      linarith only [right i e, mul_le_mul_of_nonneg_right (hv r hr).1 hw]

private lemma big_degree (p : ℕ) [Fact p.Prime] (z : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ f : ℕ, n ∣ f ∧ 4 ≤ p^f ∧ z * (p:ℝ)^(f/2) < (p:ℝ)^f := by
  have h : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max 4 z) (one_lt_pow₀ h hn.ne')
  rw [← pow_mul, max_lt_iff] at hk
  refine ⟨n*k + n*k, dvd_add (dvd_mul_right ..) (dvd_mul_right ..), ?_, ?_⟩
  · have := hk.1.le.trans (pow_le_pow_right₀ h.le (Nat.le_add_right (n*k) (n*k)))
    exact_mod_cast this
  · rw [show (n*k + n*k)/2 = n*k by omega, pow_add]
    exact mul_lt_mul_of_pos_right hk.2 (by positivity)

def Prepared (α : ClosureHom ℚ ℚ_[p]) (K : GField)
    (U V : Sector p) (l h fx fy : ℝ) (bad : ℤ → Prop) (C : ℝ) (f : ℕ) : Prop :=
  ∀ i : ℤ, i.natAbs ≤ f/2 → bad i →
    ∃ (S : ℝ) (j : ℕ) (c : TiltO p),
      2 ≤ S ∧ C * (p:ℝ)^i.natAbs * S < (p:ℝ)^f ∧
      C * (S+1) ≤ (p:ℝ)^j ∧ Lift α K c ∧ c ≠ 0 ∧
      Clash U V l h fx fy S (tv (c ^ (p^(j+f)*ex p i))) (tv (c ^ (p^(j+f)*ey p i)))

/-- For an inequality constant C, compatible-degree requirement n,
any previous level, we can prepare all tests in a single suitable
cyclotomic-containing level. -/
lemma prepare (α : ClosureHom ℚ ℚ_[p]) (K₀ : GField)
    (sep : Separate U V l h bad) (fx fy : ℝ)
    {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 0 < n) :
    ∃ (f : ℕ) (K : GField),
      n ∣ f ∧ K₀ ≤ K ∧ GField.cyclo (p^f-1) ≤ K ∧ 4 ≤ p^f ∧
      Prepared α K U V l h fx fy bad C f := by
  have hp := (Fact.out : p.Prime).pos
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨M,hM,H,test⟩ := select sep fx fy
  obtain ⟨f,dvd,size,large⟩ := big_degree p (C*M) hn
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (C*(M+1)) hp1
  let r : ℤ := (f/2 : ℕ)
  let I := Set.Icc (-r) r
  have ev := eventually_all.mpr fun i : I =>
    Lift.eventually_scale α H (m := p^(j+f)*ex p i)
      (mul_pos (pow_pos hp _) (ex_pos _))
  obtain ⟨K,hK,cyclo,scale⟩ :=
    ((eventually_ge_atTop K₀).and
      ((eventually_ge_atTop (GField.cyclo (p^f-1))).and ev)).exists
  refine ⟨f,K,dvd,hK,cyclo,size,?_⟩
  intro i hi miss
  obtain ⟨S,hS,hSM,clash⟩ := test i miss
  obtain ⟨c,lift,nz,val⟩ := scale ⟨i, by constructor <;> dsimp [r] <;> omega⟩
  change ((p^(j+f)*ex p i : ℕ) : ℝ) * tv c = H at val
  refine ⟨S,j,c,hS,?_,?_,lift,nz,?_⟩
  · rw [mul_right_comm]
    refine lt_of_le_of_lt ?_ large
    exact mul_le_mul (mul_le_mul_of_nonneg_left hSM hC)
      (pow_le_pow_right₀ hp1.le hi) (by positivity) (by positivity)
  · exact (mul_le_mul_of_nonneg_left (add_le_add hSM le_rfl) hC).trans hj.le
  · have val' : ((p^(j+f)*ey p i : ℕ) : ℝ) * tv c = (p:ℝ)^i * H := by
      rw [← val, Nat.cast_mul, Nat.cast_mul, ey_eq]
      ring
    rw [tv_pow nz, val, tv_pow nz, val']
    exact clash

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
