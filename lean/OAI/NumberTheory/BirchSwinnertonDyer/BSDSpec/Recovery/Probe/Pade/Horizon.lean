module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Pacing

/-!
# Rates and horizon

If we achieve the accuracy for every horizon complying with
a finite-range linear count budget, that implies the claimed
adaptive rates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade
open Filter Real

/-- Minimum trial scale. -/
def start (b : ℕ) : ℕ := b.log2.log2

def width (b t : ℕ) : ℝ := log b * t / 2

/-- Maximum radius charged in units of trial scale. -/
def D : ℝ := 64 * (2^20 * 512) * 32

def Funded (T : Target) (b t : ℕ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → r ≤ D * t → T.count r ≤ r * (log b / (16*D))

def Horizon (T : Target) (s : ℕ → ℕ) : Prop :=
  ∀ᶠ b in atTop, start b ≤ s b ∧ s b ≤ b ∧ Funded T b (s b)

variable {T : Target} {s : ℕ → ℕ} {b t t' : ℕ}

lemma Dpos : 0 < D := by unfold D; positivity

lemma Funded.mono (h : Funded T b t) (le : t' ≤ t) : Funded T b t' :=
  fun r hr r' => h r hr (r'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le) Dpos.le))

lemma exp_width (hb : 2 ≤ b) (t : ℕ) : Real.exp (width b t) ≤ B (bits b t) 1 := by
  have b0 : (0:ℝ) < b := by exact_mod_cast show 0 < b by omega
  have h1 : (1:ℝ) ≤ b.log2 := by
    rw [Nat.log2_eq_log_two]; exact_mod_cast Nat.log_pos (by decide) hb
  have le : log b / 2 ≤ b.log2 * log 2 := by
    have l := log_le_log b0 (show (b:ℝ) ≤ 2^(b.log2+1) by
      exact_mod_cast Nat.lt_log2_self.le)
    rw [log_pow] at l
    push_cast at l
    nlinarith only [l, mul_nonneg (sub_nonneg.mpr h1) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  rw [B_one, bits, ← log_le_log_iff (by positivity) (by positivity),
    log_exp, log_pow, width, Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_right le (show (0:ℝ) ≤ t by positivity)]

private lemma l2 : Tendsto Nat.log2 atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2^k)] with b hb
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by decide) hb

lemma tendsto_start : Tendsto start atTop atTop := l2.comp l2

private lemma large (K : ℝ) : ∀ᶠ b : ℕ in atTop, K ≤ start b :=
  (tendsto_natCast_atTop_atTop.comp tendsto_start).eventually (eventually_ge_atTop _)

lemma Horizon.pace (h : Horizon T s) : Pace (fun b => width b (s b)) := by
  constructor
  · filter_upwards [h, eventually_gt_atTop 0] with b hb b0
    have le : log b * s b ≤ (b:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul
        ((log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one))
        (by exact_mod_cast hb.2.1) (by positivity) (by positivity)
    unfold width
    linarith only [le, sq_nonneg (b:ℝ)]
  · intro c
    filter_upwards [h, large (2*c), eventually_ge_atTop 1] with b hb s0 b1
    have le := mul_le_mul_of_nonneg_left
      (s0.trans (Nat.cast_le.mpr hb.1))
      (log_nonneg (by exact_mod_cast b1 : (1:ℝ) ≤ b))
    unfold width
    linarith only [le]

private lemma high : Tendsto (fun b : ℕ => log b) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma log2_le (hb : 0 < b) : b.log2 * log 2 ≤ log b := by
  rw [← log_pow, Nat.log2_eq_log_two]
  exact log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hb.ne')

private lemma le_slow {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, start b ≤ c * log b ^ a := by
  have p : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop 0, l2.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp l2).eventually
      ((isLittleO_log_rpow_atTop ha).bound
        (show 0 < log 2 * c * log 2 ^ a by positivity))]
    with b b0 b1 le
  dsimp only [Function.comp_apply] at le
  rw [Real.norm_of_nonneg (rpow_nonneg (by positivity) _)] at le
  apply le_of_mul_le_mul_right _ p
  apply (log2_le b1).trans
  apply ((Real.le_norm_self _).trans le).trans
  rw [mul_assoc (_ * c), ← mul_rpow p.le (by positivity),
    mul_comm _ (log 2), ← mul_assoc _ c (log _ ^ _)]
  gcongr
  rw [mul_comm]
  exact log2_le b0

private lemma funded_of_tail {G : ℝ → ℝ}
    (tail : ∀ᶠ r : ℝ in atTop, T.count r ≤ r * G r) :
    ∀ᶠ b : ℕ in atTop, ∀ t : ℕ,
      (∀ r : ℝ, 1 ≤ r → r ≤ D*t → G r ≤ log b / (16*D)) → Funded T b t := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp tail
  let c := T.count M
  filter_upwards [high.eventually (eventually_ge_atTop (c * (16*D)))]
    with b hb t ht r hr hr'
  rcases le_total M r with hm|hm
  · exact (hM r hm).trans (mul_le_mul_of_nonneg_left (ht r hr hr') (by linarith))
  · have le : T.count r ≤ c :=
      Nat.cast_le.mpr (Set.ncard_le_ncard
        (Set.inter_subset_inter_left _ (Metric.closedBall_subset_closedBall hm))
        (T.spectrum.finite M))
    have c0 : 0 ≤ c := Nat.cast_nonneg _
    have cp : c ≤ log b / (16 * D) :=
      (le_div_iff₀ (mul_pos (by norm_num) Dpos)).mpr hb
    exact (le.trans cp).trans (le_mul_of_one_le_left (c0.trans cp) hr)

private lemma logpow (d : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, c * log b ^ d ≤ (b:ℝ) ^ a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop d ha).bound (inv_pos.mpr hc))]
    with b hb
  rw [Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg b) a),
    le_inv_mul_iff₀ hc] at hb
  exact le_trans (by gcongr; apply Real.le_norm_self) hb

private lemma build_horizon {z : ℕ → ℝ} {G : ℝ → ℝ}
    (tail : ∀ᶠ r : ℝ in atTop, T.count r ≤ r * G r)
    (ok : ∀ᶠ b in atTop, start b ≤ z b ∧ z b ≤ b ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ D * z b → G r ≤ log b / (16*D)) :
    ∃ s, Horizon T s ∧ ∀ᶠ b : ℕ in atTop, log b * z b / 4 ≤ width b (s b) := by
  have d := Dpos
  refine ⟨fun b => ⌊z b⌋₊, ?_, ?_⟩
  · filter_upwards [ok, funded_of_tail tail] with b hb h
    have l := Nat.floor_le ((Nat.cast_nonneg (start b)).trans hb.1)
    exact ⟨Nat.le_floor hb.1, Nat.cast_le.mp (l.trans hb.2.1),
      h _ (fun r hr hr' => hb.2.2 _ hr (hr'.trans (by gcongr)))⟩
  · filter_upwards [ok, large 2, eventually_ge_atTop 1] with b hb lb b1
    have le : z b ≤ 2 * ⌊z b⌋₊ := by linarith only [Nat.lt_floor_add_one (z b), hb.1, lb]
    unfold width
    linarith only [mul_le_mul_of_nonneg_left le
      (log_nonneg (by exact_mod_cast b1 : (1:ℝ) ≤ b))]

lemma slow {σ : ℝ} (hs : 1 < σ) (hcnt : T.count =O[atTop] fun r => r ^ σ) :
    ∃ s, Horizon T s ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
      c * log b ^ (1 + 1/(σ-1)) ≤ width b (s b) := by
  have hp : 0 < σ-1 := by linarith
  have d := Dpos
  let a : ℝ := 1/(σ-1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C, hC, h⟩ := hcnt.exists_pos
  have tail : ∀ᶠ r : ℝ in atTop, T.count r ≤ r * (C * r^(σ-1)) := by
    filter_upwards [eventually_gt_atTop 0, h.bound] with r hr h
    rw [Real.norm_of_nonneg (rpow_nonneg hr.le _)] at h
    apply ((Real.le_norm_self _).trans h).trans_eq
    rw [mul_left_comm r, rpow_sub_one hr.ne']
    field_simp
  let c := (16*D*C)⁻¹ ^ a / D
  have hc : 0 < c := by unfold c; positivity
  let z : ℕ → ℝ := fun b => c * log b ^ a
  have ok : ∀ᶠ b in atTop, start b ≤ z b ∧ z b ≤ b ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ D*z b → C * r^(σ-1) ≤ log b / (16*D) := by
    filter_upwards [le_slow ha hc, logpow a zero_lt_one hc, eventually_ge_atTop 1]
      with b hb hzb b1
    refine ⟨hb, by simpa [z] using hzb, fun r hr rz => ?_⟩
    have l := log_nonneg (by exact_mod_cast b1 : (1:ℝ) ≤ b)
    have ez : D*z b = ((16*D*C)⁻¹ * log b)^a := by
      rw [mul_rpow (by positivity) l]
      unfold z c
      rw [← mul_assoc, mul_div_cancel₀ _ d.ne']
    apply (mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) rz hp.le) hC.le).trans_eq
    rw [ez]
    unfold a
    rw [one_div, rpow_inv_rpow (by positivity) hp.ne']
    field_simp
  obtain ⟨s, hor, g⟩ := build_horizon tail ok
  refine ⟨s, hor, c/4, by positivity, ?_⟩
  filter_upwards [g, eventually_gt_atTop 1] with b hb b1
  rw [rpow_add (log_pos (by exact_mod_cast b1)), rpow_one]
  apply le_trans _ hb
  unfold z a
  exact le_of_eq (by ring)

lemma fast (hcnt : Tight T) :
    ∃ s, Horizon T s ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ c : ℝ, 0 < c → ∀ᶠ b : ℕ in atTop,
        (b:ℝ) ^ δ ≤ c * width b (s b) := by
  have d := Dpos
  obtain ⟨C, hC, h⟩ := hcnt.exists_pos
  have tail : ∀ᶠ r : ℝ in atTop, T.count r ≤ r * (C * log r) := by
    filter_upwards [eventually_ge_atTop 1, h.bound] with r hr h
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (log_nonneg hr))] at h
    rw [mul_left_comm]
    exact (Real.le_norm_self _).trans h
  let δ := min 1 (1/(16*D*C))
  have hd : 0 < δ := by unfold δ; positivity
  let z : ℕ → ℝ := fun b => (b:ℝ)^δ / D
  have ok : ∀ᶠ b in atTop, start b ≤ z b ∧ z b ≤ b ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ D*z b → C * log r ≤ log b / (16*D) := by
    filter_upwards [le_slow zero_lt_one zero_lt_one, logpow 1 hd d,
      eventually_ge_atTop 1] with b hb hzb b1
    have b1 : (1:ℝ) ≤ b := by exact_mod_cast b1
    rw [one_mul] at hb
    refine ⟨hb.trans ((le_div_iff₀' d).mpr hzb), ?_, fun r hr rz => ?_⟩
    · exact (div_le_self (by positivity) (by unfold D; norm_num)).trans
        ((rpow_le_rpow_of_exponent_le b1 (min_le_left ..)).trans (by simp))
    · have b0 : (0:ℝ) < b := by linarith only [b1]
      unfold z at rz
      rw [mul_div_cancel₀ _ d.ne'] at rz
      have lr := log_le_log (by linarith) rz
      rw [log_rpow b0] at lr
      apply (mul_le_mul_of_nonneg_left
        (lr.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (log_nonneg b1)))
        hC.le).trans_eq
      field_simp
  obtain ⟨s, hor, g⟩ := build_horizon tail ok
  refine ⟨s, hor, δ, hd, fun c hc => ?_⟩
  filter_upwards [g, high.eventually (eventually_ge_atTop (4*D/c))] with b hb l
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hc.le)
  calc
    _ = c * ((4*D/c) * z b / 4) := by unfold z; field_simp
    _ ≤ _ := by
      have : 0 ≤ z b := by unfold z; positivity
      gcongr

lemma accurate_of_horizon {disk : Disk} {f : ℕ → Forecast}
    (h : ∀ s, Horizon T s →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        Within T disk (Real.exp (-c * width b (s b))) (f b)) :
    Accurate T disk f := by
  constructor
  · intro σ hs hcnt
    obtain ⟨s, hor, c, hc, g⟩ := slow hs hcnt
    obtain ⟨d, hd, j⟩ := h s hor
    refine ⟨d*c, by positivity, ?_⟩
    filter_upwards [g, j] with b hb hj
    apply hj.mono
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hd.le
  · intro hcnt
    obtain ⟨s, hor, δ, hd, g⟩ := fast hcnt
    obtain ⟨c, hc, j⟩ := h s hor
    refine ⟨δ, hd, ?_⟩
    filter_upwards [g c hc, j] with b hb hj
    exact hj.mono (by rwa [Real.exp_le_exp, neg_mul, neg_le_neg_iff])

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade
