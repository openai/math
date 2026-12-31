module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Length
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Allowance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Room.Dyadic

/-!
# Integrated bound at all large orders

Here we transfer from order m≥q very close to q, taking m a power
of two times a power of three.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

open Real (log exp)
open Filter Set

/-! ## Rounding orders -/

private def stamp (i j : ℕ) : ℝ := (i:ℝ) * log 2 + j * log 3

private theorem stamp_exp (i j : ℕ) :
    exp (stamp i j) = 3^j * 2^i := by
  rw [stamp, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num), Real.exp_log (by norm_num), mul_comm]

private theorem stamp_ne (i k : ℕ) {j l : ℕ} (h : j < l) :
    stamp i j ≠ stamp k l := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_lt h
  intro e
  have e' := congrArg exp e
  rw [stamp_exp, stamp_exp] at e'
  have e'' : (3:ℕ)^j * 2^i = 3^(j+p+1) * 2^k := by exact_mod_cast e'
  rw [pow_succ, pow_add, mul_assoc, mul_assoc] at e''
  have hd : 3 ∣ 2^i := by
    rw [Nat.eq_of_mul_eq_mul_left (by positivity) e'']
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact (by decide : ¬3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)


private theorem exists_close {ε : ℝ} (hε : 0 < ε) :
    ∃ i j k l, stamp k l - stamp i j ∈ Ioo 0 ε := by
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  have h' : 0 < log 3 := Real.log_pos (by norm_num)
  let q := fun n : ℕ => ⌊n * log 3 / log 2⌋₊
  let f := fun n : ℕ => n * log 3 - q n * log 2
  have hf (n) : f n ∈ Icc 0 (log 2) := by
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ h).mp (Nat.floor_le (by positivity))), ?_⟩
    have := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one (n * log 3 / log 2))
    unfold f q
    linarith
  obtain ⟨_, _, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hf
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
  have e := hn n le_rfl (n+1) (Nat.le_succ n)
  rw [Real.dist_eq, abs_lt] at e
  have eq : stamp (q (φ (n+1))) (φ n) - stamp (q (φ n)) (φ (n+1)) =
      (f ∘ φ) n - (f ∘ φ) (n+1) := by
    dsimp only [stamp, f, Function.comp_apply]
    ring
  rw [← eq] at e
  rcases (stamp_ne (q (φ (n+1))) (q (φ n)) (hφ (Nat.lt_succ_self n))).lt_or_gt with h|h
  · exact ⟨_, _, _, _, sub_pos.mpr h, by linarith⟩
  · exact ⟨_, _, _, _, sub_pos.mpr h, e.2⟩


private theorem approx_stamp (I : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in atTop, ∃ i j, I ≤ i ∧ 0 < j ∧ stamp i j ∈ Icc y (y+ε) := by
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨i,j,k,l,hg⟩ := exists_close hε
  let g := stamp k l - stamp i j
  let n := ⌈log 2 / g⌉₊
  let b := stamp I 1 + n * stamp i j
  filter_upwards [eventually_ge_atTop b] with y hy
  let u := ⌊(y-b)/log 2⌋₊
  let z := b + u * log 2
  have hz : 0 ≤ y-z := by
    have hu : (u:ℝ) * log 2 ≤ y-b := (le_div_iff₀ h).mp (Nat.floor_le
      (div_nonneg (sub_nonneg.mpr hy) h.le))
    unfold z
    linarith
  have hz' : y-z ≤ log 2 := by
    have hu : y-b < (u+1 : ℝ)*log 2 := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)
    unfold z; linarith
  let m := ⌈(y-z)/g⌉₊
  have hg0 : 0 < g := hg.1
  have hmn : m ≤ n := Nat.ceil_mono (div_le_div_of_nonneg_right hz' hg0.le)
  refine ⟨I+u+(n-m)*i+m*k, 1+(n-m)*j+m*l, by omega, by omega, ?_⟩
  have eq : stamp (I+u+(n-m)*i+m*k) (1+(n-m)*j+m*l) = z + m*g := by
    unfold z b g stamp
    push_cast [Nat.cast_sub hmn]
    ring

  rw [eq]
  have h₁ : y-z ≤ m*g := (div_le_iff₀ hg0).mp (Nat.le_ceil _)
  have h₂ : ((m:ℝ)-1)*g < y-z :=
    (lt_div_iff₀ hg0).mp (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity)))
  constructor <;> linarith [show g < ε from hg.2]

private theorem round_order (I : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∃ i j, I ≤ i ∧ 0 < j ∧ q ≤ 3^j * 2^i ∧
      3^j * 2^i ≤ (q : ℝ) * (1+ε) := by
  have ht : Tendsto (fun q : ℕ => log q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (approx_stamp I
    (Real.log_pos (show 1 < 1+ε by linarith)))] with q hq hr
  obtain ⟨i,j,hi,hj,h₁,h₂⟩ := hr
  rw [← Real.exp_le_exp, Real.exp_log (by positivity), stamp_exp] at h₁
  rw [← Real.exp_le_exp, stamp_exp, Real.exp_add, Real.exp_log (by positivity),
    Real.exp_log (by positivity)] at h₂
  exact ⟨i,j,hi,hj, by exact_mod_cast h₁, h₂⟩


/-! ## Changing order -/

namespace Room

private def resize (R : Room) (c : ℝ) (hc : 0 < c) : Room :=
  { R with u := R.u / c, hu := div_pos R.hu hc }

variable (R : Room) {q m N : ℕ} (hq : 0 < q) (hm : q ≤ m) (hn : 0 < N)
  {s : ℝ} (hs : 0 < s) {I : ℝ} (hW : log N ≤ I*q)

include hq hm hn hs hW

private theorem resize_B {c : ℝ} (hc : 0 < c) (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
    (hsmall : (c-1) * (100*I+3*s) ≤ 1)
    (eqc : (m:ℝ) = c*q)
    {x y : ℝ} (hx : -4 ≤ x) (hxy : x < y) (ht : y-x ≤ 1) :
    R.B q x y N s ≤ c * (R.resize c hc).B m x y N s + q := by
  let T := R.resize c hc
  have hm0 : 0 < m := hq.trans_le hm
  have fm (z) : T.freq m z = R.freq q z := by
    change m * (R.u / c) * exp z = _
    rw [eqc, freq]
    field_simp
  rw [← sub_le_iff_le_add, ← div_le_iff₀' hc]
  apply T.le_B hm0 hxy hn
  intro Y hy
  have hy' : R.packet q x y N Y := by
    have h := T.S.weaken (T.valid hm0 hxy hn) hy hq hm le_rfl (T.freq_mono hm0 hxy) le_rfl
    rw [fm, fm] at h
    exact h

  have pW : R.p x y * R.d * log N ≤ 100 * (I*q) :=
    mul_le_mul (R.p_mul_le hx) hW (log_side hn) (by norm_num)
  have pp := R.p_nonneg hxy
  have ec : c*T.u = R.u := by change c*(R.u/c) = _; field_simp
  rw [div_le_iff₀' hc, sub_le_iff_le_add]
  refine (R.B_le hq hxy hn hs.le hy').trans ?_
  have rate : (c+1)*(y-x) ≤ 3 :=
    (mul_le_of_le_one_right (by positivity) ht).trans (by linarith)
  unfold F D
  rw [show T.p x y = R.p x y from rfl, show T.d = R.d from rfl, eqc]
  linear_combination
    (c-1)*(R.p x y+s) * R.ent_le hq hxy hn hy' +
    (c-1)*pW + (c-1)*s*q*rate + (q:ℝ)*hsmall - Y.height*ec

end Room


/--
For any fixed slope, normalized length-integrated B is at most an
absolute-in-slope constant once the order is large enough. Threshold
uniform in systems and d,C.
-/
theorem eventually_integrated (s : ℝ) (hs : 0 < s) {I : ℝ} (hI : 1 ≤ I) :
    ∀ᶠ q : ℕ in atTop, ∀ {N : ℕ}, 0 < N → log N ≤ I * q →
    ∀ (R : Room), R.h = 2*R.l → ∀ {z}, |z| ≤ 3 →
      R.J q z 0.60 N s ≤ 400 * A R.d R.C * q := by
  obtain ⟨i₀,hi₀⟩ := pow_unbounded_of_one_lt (Real.sqrt s ^ 3) one_lt_two
  have huge : 1 ≤ 100*I+3*s := by linarith
  have pos := zero_lt_one.trans_le huge
  filter_upwards [eventually_gt_atTop 0, round_order (i₀+1) (one_div_pos.mpr pos)]
    with q hq hr
  obtain ⟨i,j,hi,hj,hm,hms⟩ := hr
  intro N hn hW R broad z hz
  let m : ℕ := 3^j * 2^i
  have hm0 : 0 < m := by unfold m; positivity
  have hsi : Real.sqrt s ^ 3 ≤ 2 ^ i :=
    hi₀.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  let c : ℝ := (m:ℝ) / q
  have hc : 0 < c := by unfold c; positivity
  have q0 : (0:ℝ) < q := by positivity
  have hc1 : 1 ≤ c := (one_le_div q0).mpr (Nat.cast_le.mpr hm)

  have hc3 : c-1 ≤ 1/(100*I+3*s) := by
    rw [sub_le_iff_le_add', show c = _ / _ from rfl, div_le_iff₀' q0]
    simpa [m] using hms
  have hc2 : c ≤ 2 := by linarith [one_div_le_one_div_of_le zero_lt_one huge]
  have eqc : (m:ℝ) = c*q := (div_mul_cancel₀ _ q0.ne').symm
  let T := R.resize c hc
  have hint : R.J q z 0.60 N s ≤ c * T.J m z 0.60 N s + 0.60*q := by
    have hu (t : ℝ) (ht : t ∈ Ioo 0 0.60) :
        R.mid q z N s t ≤ c * T.mid m z N s t + q := by
      rw [Room.mid, Room.mid, ite_eq_left ht.1, ite_eq_left ht.1]
      apply R.resize_B hq hm hn hs hW hc hc1 hc2 ((le_div_iff₀ pos).mp hc3) eqc
      · linarith [(abs_le.mp hz).1, ht.2]
      · linarith [ht.1]
      · linarith [ht.2]
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (R.integrable hq hn hs.le) (((T.integrable hm0 hn hs.le).const_mul c).add
        intervalIntegrable_const) hu
    rw [intervalIntegral.integral_add ((T.integrable hm0 hn hs.le).const_mul c)
      intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at hh
    exact hh

  have high : T.J m z 0.60 N s ≤ 82 * A R.d R.C * (c*q) := by
    rw [← eqc]
    unfold m
    push_cast
    exact T.J_pow_three_two broad hz (by norm_num) le_rfl (by omega) hj hs hsi N hn
  refine hint.trans ?_
  have ha := R.A_pos
  calc
    _ ≤ c * (82 * A R.d R.C * (c*q)) + 0.60*q :=
      add_le_add (mul_le_mul_of_nonneg_left high hc.le) le_rfl
    _ ≤ 2 * (82 * A R.d R.C * (2*q)) + 0.60*q := by gcongr
    _ = (328 * A R.d R.C + 0.60)*q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [A_one R.hd R.hC]) q0.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
