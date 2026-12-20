module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Defs

/-! Producing two shrinking chambers. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Paired.Chamber
open Filter Topology

def r (n : ℕ) : ℚ := (n + 2 : ℚ)⁻¹
def u (n : ℕ) : ℝ := ((r n : ℝ)) ^ 2

lemma r_pos (n : ℕ) : 0 < r n := by unfold r; positivity
lemma u_pos (n : ℕ) : 0 < u n := pow_pos (Rat.cast_pos.mpr (r_pos n)) _

lemma small (n : ℕ) : u n ≤ 0.54 := by
  have h : (r n : ℝ) ≤ 2⁻¹ := by
    unfold r
    push_cast
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  unfold u
  exact (pow_le_pow_left₀ (Rat.cast_nonneg.mpr (r_pos n).le) h 2).trans (by norm_num)

lemma lim_u : Tendsto u atTop (𝓝 0) := by
  have h : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
    simp only [r, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  unfold u
  simpa using h.pow 2

def target (x : ℝ) : ℝ := Real.sqrt (Real.exp x)

lemma target_pos (x : ℝ) : 0 < target x := by unfold target; positivity

lemma target_sq (x : ℝ) : target x ^ 2 = Real.exp x :=
  Real.sq_sqrt (Real.exp_pos _).le

lemma approx (x : ℝ) (n : ℕ) :
    ∃ z : ℚ, max 0 (target x - u n) < z ∧ (z : ℝ) < target x :=
  exists_rat_btwn (max_lt (target_pos x) (sub_lt_self _ (u_pos n)))

def z (x : ℝ) (n : ℕ) : ℚ := (approx x n).choose

def factor (x : ℝ) (n : ℕ) : ℝ := (z x n : ℝ) ^ 2

lemma z_pos (x : ℝ) (n : ℕ) : 0 < (z x n : ℝ) :=
  (max_lt_iff.mp (approx x n).choose_spec.1).1

lemma factor_pos (x : ℝ) (n : ℕ) : 0 < factor x n := pow_pos (z_pos x n) _

lemma factor_le (x : ℝ) (n : ℕ) : factor x n ≤ Real.exp x := by
  rw [← target_sq]
  exact pow_le_pow_left₀ (z_pos x n).le (approx x n).choose_spec.2.le _

lemma lim_factor (x : ℝ) : Tendsto (factor x) atTop (𝓝 (Real.exp x)) := by
  have low := tendsto_const_nhds (x := target x) |>.sub lim_u
  rw [sub_zero] at low
  rw [← target_sq]
  unfold factor
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
    (fun n => (max_lt_iff.mp (approx x n).choose_spec.1).2.le)
    (fun n => (approx x n).choose_spec.2.le)).pow 2

variable (x : ℝ) {a : ℝ} (ha : 0 < a)

def make (n : ℕ) : Chamber where
  B := ⟨.ofEll x (u n) (u_pos n) (small n), a * (u n)^2, by positivity⟩
  ry := r n
  rz := z x n * r n
  e := (factor x n - u n) * u n

lemma make_s (n : ℕ) : ((make x ha n).s : ℝ) = u n := by
  unfold make s u
  simp

lemma make_c (n : ℕ) : ((make x ha n).c : ℝ) = factor x n * u n := by
  unfold make c factor u
  simp [mul_pow]

lemma make_e (n : ℕ) : (make x ha n).e = (factor x n - u n) * u n := rfl

lemma make_h (n : ℕ) : (make x ha n).B.h = a * (u n)^2 := rfl

lemma make_ell (n : ℕ) : (make x ha n).B.ell = u n :=
  Band.ell_ofEll _ _ (u_pos n) (small n)

lemma make_lo (n : ℕ) : (make x ha n).B.nuLo = Real.exp x := rfl

lemma lim_hi : Tendsto (fun n => (make x ha n).B.nuHi) atTop (𝓝 (Real.exp x)) := by
  change Tendsto (fun n => Real.exp (x + u n)) _ _
  simpa using ((tendsto_const_nhds (x := x)).add lim_u).rexp

def floorTerm (n : ℕ) : ℝ :=
  factor x n - u n - (make x ha n).B.nuHi * (a * u n)

lemma floor_eq (n : ℕ) :
    (make x ha n).e - (make x ha n).B.nuHi * (make x ha n).B.h =
      floorTerm x ha n * u n := by
  rw [make_e, make_h, floorTerm]
  ring

lemma lim_floor : Tendsto (floorTerm x ha) atTop (𝓝 (Real.exp x)) := by
  unfold floorTerm
  simpa using ((lim_factor x).sub lim_u).sub ((lim_hi x ha).mul (lim_u.const_mul a))

lemma lim_mass : Tendsto (fun n => (make x ha n).B.mass) atTop (𝓝 0) := by
  simp only [Box.mass, make_h, make_ell]
  simpa using ((lim_u.pow 2).const_mul a).mul lim_u

lemma good_make : ∀ᶠ n in atTop, (make x ha n).Good := by
  have q : ∀ᶠ n in atTop,
      (make x ha n).B.nuHi / 4 + factor x n / 4 < floorTerm x ha n :=
    ((lim_hi x ha).div_const 4 |>.add ((lim_factor x).div_const 4)).eventually_lt
      (lim_floor x ha) (by linarith [Real.exp_pos x])
  filter_upwards [q, (lim_mass x ha).eventually (gt_mem_nhds zero_lt_one)] with n h m
  have u0 := u_pos n
  refine
    { mass_pos := (make x ha n).B.mass_pos.mpr (mul_pos ha (pow_pos u0 _))
      mass_le := m.le
      ry_pos := r_pos n
      rz_pos := mul_pos (Rat.cast_pos.mp (z_pos x n)) (r_pos n)
      scale := ?_
      level := ?_
      quarter := ?_ }
  · rw [make_c, make_lo, make_s]
    exact mul_le_mul_of_nonneg_right (factor_le x n) u0.le
  · rw [make_e, make_c]
    exact mul_lt_mul_of_pos_right (sub_lt_self _ u0) u0
  · rw [floor_eq, make_s, make_c]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.le u0.le)
    exact le_of_eq (by ring)

lemma shrinks_make : Shrinks atTop (make x ha) where
  good := good_make x ha
  s := by simpa only [make_s] using lim_u
  c := by simpa only [make_c, mul_zero] using (lim_factor x).mul lim_u
  packet A := by
    simp only [make_lo, make_h, make_ell, make_s]
    have t := ((lim_u.const_mul a).add (lim_u.mul_const A)).const_mul (Real.exp x)
    simp only [mul_zero,zero_mul,add_zero] at t
    apply t.congr
    intro n
    rw [sq, ← mul_assoc a, mul_div_cancel_right₀ _ (u_pos n).ne']
  ratio := by
    simp only [make_s, make_c, mul_div_mul_right _ _ (u_pos _).ne']
    simpa using! (lim_hi x ha).div (lim_factor x) (Real.exp_pos _).ne'
  low := by
    simp only [floor_eq, make_c, mul_div_mul_right _ _ (u_pos _).ne']
    simpa using! (lim_floor x ha).div (lim_factor x) (Real.exp_pos _).ne'

lemma shrinks_mono {L L' : Filter ℕ} {K} (h : Shrinks L K) (le : L' ≤ L) :
    Shrinks L' K where
  good := h.good.filter_mono le
  s := h.s.mono_left le
  c := h.c.mono_left le
  packet A := (h.packet A).mono_left le
  ratio := h.ratio.mono_left le
  low := h.low.mono_left le

/-- Two aligned shrinking chambers with common vertical scale. -/
public lemma exists_shrinks (p : Nat.Primes) {L : Filter ℕ} (h : L ≤ atTop) :
    ∃ K K', Shrinks L K ∧ Shrinks L K' ∧ ∀ n, (K n).Double (K' n) p := by
  refine ⟨make 0 zero_lt_one, make (logPrime p) zero_lt_two,
    shrinks_mono (shrinks_make ..) h, shrinks_mono (shrinks_make ..) h, fun n => ?_⟩
  exact
    { root := rfl
      band := by ext <;> simp [make, add_comm]
      thick := by rw [make_h, make_h, one_mul] }

end OAI.NumberTheory.BSD.RADCOM.Paired.Chamber
