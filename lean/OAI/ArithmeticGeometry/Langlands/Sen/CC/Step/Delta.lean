module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Orthogonal
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Gap

/-!
# Action on finite stages

For a sufficiently small gamma, the difference operator gains a bit
on a fixed stage. The estimate will be strong enough to deduce its
invertibility between stages.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF FF.B

variable {p : ℕ} [hp : Fact p.Prime] {n b : ℕ}

/-- Chosen cyclotomic parameter. -/
structure Step (g : Gp p) (b : ℕ) : Prop where
  large : 2 ≤ b
  value : cycloQ ℚ_[p] p g = 1 + p ^ b

namespace Step

variable [Theory] [Estimates] {I : Region} [Good I] {g : Gp p}

omit [Estimates] in
lemma smul_Y (hg : Step g b) (n : ℕ) :
    g • Y p I (n+b) = Y p I (n+b) * Y p I n := by
  rw [smul_Y_nat I _ (k := 1 + p^b) (by rw [hg.value]; push_cast; rfl),
    pow_add, pow_one, Y_add]

omit [Theory] [Estimates] in
private lemma q_sq (p : ℕ) [hp : Fact p.Prime] {s : ℝ} (hs : 0 < s)
    {n m : ℕ} (h : n+1 ≤ m) :
    q p n s ≤ q p m s * q p m s := by
  rw [← sq, ← q_succ]
  exact (pow_le_pow_left₀ (q_pos ..).le (q_mono p hs h) _).trans
    (pow_le_pow_of_le_one (q_pos ..).le (q_lt p _ hs).le hp.out.two_le)

variable (hg : Step g b) (h : High p I n)
include hg h

private lemma mon_gain {s} (hs : s ∈ I) (k : ℤ) :
    let M := (h.mono (Nat.le_add_right n b)).mon k
    gauss s (diff g M) ≤ q p (n+1) s * q p (n+b) s * gauss s M := by
  have hm := h.mono (Nat.le_add_right n b)
  let r := q p (n+1) s * q p (n+b) s
  have hr : 0 < r := mul_pos (q_pos ..) (q_pos ..)
  let P (x : A p I) := gauss s (diff g x) ≤ r * gauss s x
  have p1 : P (hm.mon 1) := by
    unfold P
    have he : diff g (T p I (n+b)) = Y p I (n+b) * T p I n := by
      rw [T, T, diff_apply, smul_sub, hg.smul_Y, smul_one, sub_sub_sub_cancel_right,
        mul_sub, mul_one]
    rw [hm.mon_one, he, gauss_mul, gauss_Y _ _ hs, one_mul, h.gauss_T hs, hm.gauss_T hs]
    unfold r
    rw [mul_assoc]
    have := hg.large
    exact (q_sq p (I.pos hs) le_rfl).trans (mul_le_mul_of_nonneg_left
      (q_sq p (I.pos hs) (by omega)) (q_pos ..).le)
  have pn (k : ℕ) : P (hm.mon k) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, hm.mon_zero]
      simpa [P, diff_apply] using hr.le
    | succ k ih =>
      let x := hm.mon k
      let y := hm.mon 1
      have e : diff g (x*y) = diff g x * g • y + x * diff g y := by
        simp only [diff_apply, smul_mul']; ring
      rw [Nat.cast_succ, hm.mon_add]
      change gauss s (diff g (x*y)) ≤ _
      rw [e, gauss_mul]
      refine (gauss_add ..).trans (max_le ?_ ?_)
      · rw [gauss_mul, gauss_smul_galois _ _ hs, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ih (gauss_nonneg ..)
      · rw [gauss_mul, mul_left_comm r]
        exact mul_le_mul_of_nonneg_left p1 (gauss_nonneg ..)
  cases k with
  | ofNat k => exact pn k
  | negSucc k =>
    let x := hm.mon (Int.negSucc k)
    let y := hm.mon k.succ
    have xy : x*y = 1 := by
      unfold x y
      rw [← hm.mon_add, show Int.negSucc k + k.succ = 0 by omega, hm.mon_zero]
    have gy : 0 < gauss s y := gauss_pos s (right_ne_zero_of_mul (xy.symm ▸ one_ne_zero))
    have he : diff g x * g • y = -(x * diff g y) := by
      rw [diff_apply, diff_apply, sub_mul, ← smul_mul', xy, smul_one, mul_sub, xy, neg_sub]
    change gauss s (diff g x) ≤ r * gauss s x
    refine (mul_le_mul_iff_left₀ gy).mp ?_
    conv_lhs => rw [← gauss_smul_galois g y hs, ← gauss_mul, he, gauss_neg, gauss_mul]
    rw [mul_assoc, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (pn _) (gauss_nonneg ..)

lemma gain {s} (hs : s ∈ I) {x} (hx : x ∈ stage p I (n+b)) :
    gauss s (diff g x) ≤ q p (n+1) s * q p (n+b) s * gauss s x := by
  have hm := h.mono (Nat.le_add_right n b)
  have cd : Continuous (diff g : A p I →+ _) := by
    change Continuous fun x : A p I ↦ g • x - x
    fun_prop
  let r := q p (n+1) s * q p (n+b) s
  have hr : 0 ≤ r := (mul_pos (q_pos ..) (q_pos ..)).le
  have cl : IsClosed {x : A p I | gauss s (diff g x) ≤ r * gauss s x} :=
    isClosed_le ((continuous_gauss s).comp cd) (continuous_const.mul (continuous_gauss s))
  refine closure_minimal ?_ cl (hm.dense_mon hx)
  rintro _ ⟨c, rfl⟩
  simp only [Set.mem_ofPred_eq, map_sum]
  refine gauss_sum_le (mul_nonneg hr (gauss_nonneg ..)) fun k hk ↦ ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm.pure_bound hs _ c hk) hr)
  rw [diff_apply, smul_comm, ← smul_sub, gauss_smul, gauss_smul, mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (mon_gain hg h hs k) (norm_nonneg _)

/-- Difference operator has norm below 1 on this stage. -/
lemma contracts :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ stage p I (n+b), ‖diff g x‖ ≤ r * ‖x‖ := by
  obtain ⟨a, ha, e, -, bd⟩ := bounds I
  refine ⟨_, q_pos p (n+b) a, q_lt p _ (I.pos ha), fun x hx ↦
    (norm_le_iff ..).mpr fun s hs ↦ (hg.gain h hs hx).trans ?_⟩
  refine mul_le_mul ?_ (gauss_le_norm _ hs) (gauss_nonneg ..) (q_pos ..).le
  exact (mul_le_of_le_one_left (q_pos ..).le (q_lt p _ (I.pos hs)).le).trans
    ((q_anti p _).antitone (bd s hs).1)

lemma stable {x} (hx : x ∈ stage p I (n+b)) : g • x ∈ stage p I (n+b) := by
  have hm := h.mono (Nat.le_add_right n b)
  let R := stage p I (n+b)
  let f := galois I g
  have ct : Continuous f := continuous_const_smul g
  let t := T p I (n+b)
  have ht : t ∈ R := T_mem _ _ _
  have hft : f t ∈ R := by
    rw [show f t = g • (Y p I (n+b)-1) from rfl, smul_sub, hg.smul_Y, smul_one]
    exact R.sub_mem (R.mul_mem (Y_mem _ _ _)
      (h.stage_mono (Nat.le_add_right n b) (Y_mem _ _ _))) R.one_mem
  refine stage_le (R.comap f) ((stage_closed ..).preimage ct) hft ?_ hx
  rw [Subalgebra.mem_comap, map_inverse f hm.unit]
  refine (inverse_near_mem R (stage_closed ..) hft hm.unit (Ti_mem _ _ _) ?_).2
  intro s hs
  exact (hg.gain h hs ht).trans_lt
    (mul_lt_of_lt_one_left (gauss_pos s hm.unit.ne_zero)
      ((mul_le_of_le_one_right (q_pos ..).le (q_lt p _ (I.pos hs)).le).trans_lt (q_lt p _ (I.pos hs))))

end Step

end OAI.ArithmeticGeometry.Langlands.Sen.CC
