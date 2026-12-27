module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Plan
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open NumberField
open Filter Topology Arch

namespace Radix

/-- Generators matching any target log sizes whose weighted sum is in the
right range to within one digit. -/
structure Balancer (p : Radix) where
  C : ℝ
  C_ge : 1 ≤ C
  gen : (m : ℕ) → (InfinitePlace p.E → ℝ) → p.Gen m
  bounds (m : ℕ) (U : InfinitePlace p.E → ℝ) :
    |(∑ j : InfinitePlace p.E, j.mult * U j) - m * Real.log p.q| ≤ Real.log p.q →
    ∀ j,
      ‖(gen m U).arch j‖ ≤ C * Real.exp (U j) ∧
      ‖(gen m U).arch j‖⁻¹ ≤ C * Real.exp (- U j)

lemma Gen.log_sum {p : Radix} {m} (g : p.Gen m) :
    ∑ j : InfinitePlace p.E, j.mult * Real.log ‖g.arch j‖ = m * Real.log p.q := by
  have e : ∏ j : InfinitePlace p.E, ‖g.arch j‖ ^ j.mult = (p.q : ℝ)^m := by
    simp only [Gen.arch, embed_norm]
    have h := InfinitePlace.prod_eq_abs_norm (g.val : p.E)
    apply h.trans
    rw [← Nat.cast_pow, q, ← map_pow, Ideal.span_singleton_pow,
      ← Ideal.span_singleton_eq_span_singleton.mpr g.assoc, Ideal.absNorm_span_singleton,
      ← Algebra.coe_norm_int]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← Real.log_pow, ← e, Real.log_prod (by
    intro j _
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (g.arch_ne j)))]
  simp only [Real.log_pow]

open NumberField.Units NumberField.Units.dirichletUnitTheorem

open scoped Classical in
-- Round all but one component modulo the unit lattice.
private lemma net (E : Type) [Field E] [NumberField E] :
    ∃ R : ℝ, 0 < R ∧ ∀ x : InfinitePlace E → ℝ, ∃ u : (𝓞 E)ˣ,
      ∀ j : InfinitePlace E, j ≠ w₀ →
        |j.mult * Real.log (j u) + x j| ≤ R := by
  let b := (basisUnitLattice E).ofZLatticeBasis ℝ
  obtain ⟨R,r,H⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_pos_norm_le
  refine ⟨R,r,fun x => ?_⟩
  let y : logSpace E := fun j => x j
  obtain ⟨⟨z,zmem⟩,hz⟩ := (ZSpan.exist_unique_vadd_mem_fundamentalDomain b y).exists
  change z + y ∈ _ at hz
  unfold b at zmem
  rw [Module.Basis.ofZLatticeBasis_span] at zmem
  obtain ⟨u,_,rfl⟩ := zmem
  exact ⟨u.toMul, fun j hj => (norm_le_pi_norm (logEmbedding E u + y) ⟨j,hj⟩).trans (H _ hz)⟩

private lemma fill_hole {ι : Type} [Fintype ι] (i : ι)
    {R q : ℝ} (r : 0 < R) (h : 0 < q) (f : ι → ℝ)
    (off : ∀ j, j ≠ i → |f j| ≤ R)
    (tot : |∑ j, f j| ≤ q) (j) : |f j| ≤ R + q + Fintype.card ι * R := by
  classical
  by_cases hi : j = i
  · subst j
    let s := Finset.univ.erase i
    calc
      _ = |(∑ j, f j) - ∑ j ∈ s, f j| := by
          rw [Finset.sum_erase_eq_sub (h := Finset.mem_univ i), sub_sub_cancel]
      _ ≤ q + s.card * R := by
          refine (abs_sub _ _).trans (add_le_add tot ((Finset.abs_sum_le_sum_abs ..).trans ?_))
          simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := s)
            (fun j hj => off j (Finset.mem_erase.mp hj).1)
      _ ≤ _ := add_le_add (le_add_of_nonneg_left r.le)
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.card_le_univ) r.le)
  · exact (off j hi).trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))

instance (p : Radix) : Nonempty p.Balancer := by
  classical
  obtain ⟨R,r,unit⟩ := net p.E
  let A := R + Real.log p.q + Fintype.card (InfinitePlace p.E) * R
  have hA : 0 < A := by unfold A; have := p.log_pos; positivity
  have get (m : ℕ) (U : InfinitePlace p.E → ℝ) :
      ∃ g : p.Gen m, |(∑ j : InfinitePlace p.E, j.mult * U j) - m * Real.log p.q|
        ≤ Real.log p.q → ∀ j,
        ‖g.arch j‖ ≤ Real.exp A * Real.exp (U j) ∧
        ‖g.arch j‖⁻¹ ≤ Real.exp A * Real.exp (- U j) := by
    let g₀ := p.standard m
    obtain ⟨u,hu⟩ := unit (fun j => j.mult * (Real.log ‖g₀.arch j‖ - U j))
    let g : p.Gen m := ⟨g₀.val * u, Associated.symm ⟨u,rfl⟩⟩
    refine ⟨g, fun hc => ?_⟩
    let f := fun j : InfinitePlace p.E => j.mult * (Real.log ‖g.arch j‖ - U j)
    have off (j) (hj : j ≠ w₀) : |f j| ≤ R := by
      have e : ‖g.arch j‖ = ‖g₀.arch j‖ * j u := by
        rw [Gen.arch, Gen.arch, show g.val = g₀.val * u from rfl, map_mul,
          Pi.mul_apply, norm_mul, embed_norm (u:𝓞 p.E)]
      unfold f
      rw [e, Real.log_mul (norm_ne_zero_iff.mpr (g₀.arch_ne j)) (pos_at_place u j).ne',
        add_comm (Real.log ‖g₀.arch j‖), add_sub_assoc, mul_add]
      exact hu j hj
    have tot : |∑ j, f j| ≤ Real.log p.q := by
      simp only [f, mul_sub, Finset.sum_sub_distrib, g.log_sum, abs_sub_comm (_ * _)]
      exact hc
    intro j
    have hf : |f j| ≤ A := fill_hole w₀ r p.log_pos f off tot j
    unfold f at hf
    rw [abs_mul, Nat.abs_cast] at hf
    have hm : (1 : ℝ) ≤ j.mult := by exact_mod_cast j.mult_pos
    obtain ⟨lo, hi⟩ := abs_le.mp ((le_mul_of_one_le_left (abs_nonneg _) hm).trans hf)
    have hp := norm_pos_iff.mpr (g.arch_ne j)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.log_le_iff_le_exp hp,
      ← Real.log_le_iff_le_exp (inv_pos.mpr hp), Real.log_inv]
    exact ⟨by linarith, by linarith⟩
  choose g hg using get
  exact ⟨Real.exp A, Real.one_le_exp hA.le, g, hg⟩

def balancer (p : Radix) : p.Balancer := Classical.ofNonempty

end Radix

namespace Plan

variable (p : Plan)

/-- Fixed slack constant for generator estimates. -/
def slack := p.balancer.C ^ 2

lemma slack_ge : 1 ≤ p.slack := by
  exact one_le_pow₀ p.balancer.C_ge

open scoped Classical in
/-- Concentrate at the chosen place. -/
def focus (m : ℕ) : p.Gen m :=
  p.balancer.gen m fun j =>
    if j = p.star then (m : ℝ) / p.d * Real.log p.q else 0

private lemma cpos : 0 < p.balancer.C := zero_lt_one.trans_le p.balancer.C_ge

private lemma c_le : p.balancer.C ≤ p.slack := le_self_pow₀ p.balancer.C_ge (by decide)

open scoped Classical in
private lemma focus_est (m : ℕ) (j : InfinitePlace p.E) :
    let H := if j = p.star then (m : ℝ) / p.d * Real.log p.q else 0
    0 ≤ H ∧ H ≤ m * Real.log p.q ∧
      ‖(p.focus m).arch j‖ ≤ p.balancer.C * Real.exp H ∧
      ‖(p.focus m).arch j‖⁻¹ ≤ p.balancer.C * Real.exp (-H) := by
  have hd : 0 < p.d := zero_lt_one.trans_le p.d_ge
  have hq := p.log_pos
  dsimp only
  refine ⟨by split <;> positivity, ?_, p.balancer.bounds m _ ?_ j⟩
  · split
    · exact mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg _) p.d_ge) hq.le
    · positivity
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← d, ← mul_assoc, mul_div_cancel₀ _ hd.ne', sub_self, abs_zero]
    exact hq.le

private lemma focus_inv (m) : ‖(p.focus m).arch⁻¹‖ ≤ p.slack := by
  classical
  suffices h : ‖(p.focus m).arch⁻¹‖ ≤ p.balancer.C from h.trans p.c_le
  rw [pi_norm_le_iff_of_nonneg p.cpos.le]
  intro j
  rw [Pi.inv_apply, norm_inv]
  obtain ⟨h,-,-,g⟩ := p.focus_est m j
  exact g.trans (mul_le_of_le_one_right p.cpos.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)))

open scoped Classical in
private lemma focus_div (m l : ℕ) (j) :
    ‖(p.focus (m+l)).arch j / (p.focus m).arch j‖ ≤
      p.slack * Real.exp (if j = p.star then (l:ℝ) / p.d * Real.log p.q else 0) := by
  rw [norm_div, div_eq_mul_inv]
  obtain ⟨-,-,f,-⟩ := p.focus_est (m+l) j
  obtain ⟨-,-,-,g⟩ := p.focus_est m j
  apply (mul_le_mul f g (by positivity) (by have := p.cpos; positivity)).trans
  rw [mul_mul_mul_comm, ← sq, ← Real.exp_add, ← slack, Nat.cast_add]
  split
  · rw [add_div, add_mul, add_comm (_ * _), add_neg_cancel_right]
  · rw [neg_zero, add_zero]

variable (n : ℕ)

/-- Generator for the hidden word. -/
def main : p.Gen (p.b n) := p.focus _

/-- Generator splitting off the high response digits. -/
def rowGen (i) : p.Gen (p.tail n i) := p.focus _

/-- Generator splitting off the near tested high digits. -/
def lowGen : p.Gen (p.low n) :=
  (p.main n).mul (p.balancer.gen _ fun j => p.κ j * Real.log (p.X n))

/-- Generator for translation precision. -/
def speed : p.Gen (p.s n) :=
  p.balancer.gen _ fun _ => p.K * Real.log (p.X n)

/-- Grid normalization. -/
def unit : Arch p.E := (p.speed n).arch / (p.main n).arch

lemma unit_ne (j) : p.unit n j ≠ 0 := by
  exact div_ne_zero ((p.speed n).arch_ne j) ((p.main n).arch_ne j)

private lemma main_bound : ‖(p.main n).arch‖ ≤ p.balancer.C * p.X n := by
  classical
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg p.cpos.le (p.X_pos n).le)]
  intro j
  obtain ⟨-,h,f,-⟩ := p.focus_est (p.b n) j
  apply f.trans
  apply mul_le_mul_of_nonneg_left _ p.cpos.le
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans p.one_lt_real)]
  exact p.pow_b_le n

lemma main_le : ‖(p.main n).arch‖ ≤ p.slack * p.X n := by
  exact (p.main_bound n).trans (mul_le_mul_of_nonneg_right p.c_le (p.X_pos n).le)

lemma main_inv : ‖(p.main n).arch⁻¹‖ ≤ p.slack := by
  exact p.focus_inv _

lemma row_inv (i) : ‖(p.rowGen n i).arch⁻¹‖ ≤ p.slack := by
  exact p.focus_inv _

lemma main_row (i) :
    ‖(p.main n).arch / (p.rowGen n i).arch‖ ≤ p.slack * p.fee n i := by
  classical
  have hs := zero_le_one.trans p.slack_ge
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hs (zero_le_one.trans (p.fee_ge n i)))]
  intro j
  have h := p.focus_div (p.tail n i) (p.e n i) j
  rw [tail_add] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hs
  split
  · rw [fee, Real.rpow_def_of_pos (zero_lt_one.trans p.one_lt_real), mul_comm]
  · rw [Real.exp_zero]
    exact p.fee_ge n i

lemma main_row_off (i) {j} (hj : j ≠ p.star) :
    ‖(p.main n).arch j / (p.rowGen n i).arch j‖ ≤ p.slack := by
  classical
  have h := p.focus_div (p.tail n i) (p.e n i) j
  rw [tail_add, _root_.ite_eq_right hj, Real.exp_zero, mul_one] at h
  exact h

private lemma gen_X_inv (d : ℝ) (hd : 0 ≤ d)
    (t : InfinitePlace p.E → ℝ)
    (e : ∑ j : InfinitePlace p.E, j.mult * t j = d) (j) :
    ‖(p.balancer.gen ⌊d * p.score n⌋₊ (fun j => t j * Real.log (p.X n))).arch j‖⁻¹ ≤
      p.balancer.C * p.X n ^ (-t j) := by
  rw [Real.rpow_def_of_pos (p.X_pos n), mul_neg, mul_comm (Real.log _)]
  refine (p.balancer.bounds _ _ ?_ j).2
  simp only [← mul_assoc, ← Finset.sum_mul, e]
  rw [← p.score_mul, ← mul_assoc, ← sub_mul, abs_mul, abs_of_pos p.log_pos,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hd (p.score_pos n).le)))]
  exact mul_le_of_le_one_left p.log_pos.le (by linarith [Nat.lt_floor_add_one (d * p.score n)])

private lemma speed_bound :
    ‖(p.speed n).arch⁻¹‖ ≤ p.balancer.C * p.X n ^ (-p.K) := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg p.cpos.le (Real.rpow_nonneg (p.X_pos n).le _))]
  intro j
  rw [Pi.inv_apply, norm_inv]
  refine p.gen_X_inv n ((deg p.E : ℝ) * p.K)
    (mul_nonneg (Nat.cast_nonneg _) (by linarith [p.K_ge])) (fun _ => p.K) ?_ j
  rw [deg, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]

lemma main_low (j) :
    ‖(p.main n).arch j / (p.lowGen n).arch j‖ ≤
      p.slack * p.X n ^ (-p.κ j) := by
  let g := p.balancer.gen ⌊p.kappa * p.score n⌋₊ (fun j => p.κ j * Real.log (p.X n))
  have hg : ‖g.arch j‖⁻¹ ≤ p.balancer.C * p.X n ^ (-p.κ j) :=
    p.gen_X_inv n p.kappa p.kappa_pos.le p.κ rfl j
  have e : (p.lowGen n).arch = (p.main n).arch * g.arch := map_mul embed _ _
  rw [e, Pi.mul_apply, ← div_div, div_self ((p.main n).arch_ne j),
    one_div, norm_inv]
  exact hg.trans (mul_le_mul_of_nonneg_right p.c_le (Real.rpow_nonneg (p.X_pos n).le _))

lemma speed_inv : ‖(p.speed n).arch⁻¹‖ ≤ p.slack * p.X n ^ (-p.K) := by
  exact (p.speed_bound n).trans (mul_le_mul_of_nonneg_right p.c_le
    (Real.rpow_nonneg (p.X_pos n).le _))

lemma unit_inv : ‖(p.unit n)⁻¹‖ ≤ p.slack * p.X n ^ (1 - p.K) := by
  rw [unit, inv_div, div_eq_mul_inv]
  refine (norm_mul_le _ _).trans ((mul_le_mul (p.main_bound n) (p.speed_bound n)
    (norm_nonneg _) (mul_nonneg p.cpos.le (p.X_pos n).le)).trans ?_)
  rw [mul_mul_mul_comm, sub_eq_add_neg, Real.rpow_add (p.X_pos n),
    Real.rpow_one, slack, sq]

/-! ## Carry caps -/

/-- Box radius for all carry arguments. -/
def radius := p.B n ^ (1000 * p.u)

/-- One cap covering all carry and fixed refinement lists. -/
def cap := (box p.E (p.radius n)).card ^ (2 * p.u) * p.q ^ p.loss

lemma radius_ge : 1 ≤ p.radius n := by
  exact one_le_pow₀ (p.one_le_B n)

lemma box_pos : 0 < (box p.E (p.radius n)).card := by
  exact Finset.card_pos.mpr ⟨0, mem_box.mpr (by
    rw [map_zero,norm_zero]
    exact zero_le_one.trans (p.radius_ge n))⟩

lemma box_le_cap : (box p.E (p.radius n)).card ≤ p.cap n := by
  exact (le_self_pow₀ (p.box_pos n) (mul_ne_zero (by decide) p.u_pos.ne')).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos p.q) _))

lemma cap_pos : 0 < p.cap n := by
  exact (p.box_pos n).trans_le (p.box_le_cap n)

lemma cap_small :
    Tendsto (fun n => Real.log (p.cap n) / (Real.log p.q * p.score n))
      atTop (𝓝 0) := by
  simp only [mul_comm (Real.log _), score_mul]
  let d : ℕ := 2*p.u
  let k : ℕ := 1000*p.u
  have h := (((Real.tendsto_log_atTop.comp p.X_tendsto).const_div_atTop
    (Real.log (apron p.E))).add (p.slow.const_mul (k : ℝ))).const_mul (deg p.E : ℝ)
  have H := (h.const_mul (d : ℝ)).add ((Real.tendsto_log_atTop.comp p.X_tendsto).const_div_atTop
    (p.loss * Real.log p.q))
  simp only [Function.comp_apply, mul_zero, add_zero] at H
  apply squeeze_zero _ _ H
  · intro n
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.cap_pos n)) (p.log_X_pos n).le
  intro n
  simp only [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (p.log_X_pos n).le
  have ha : 0 < apron p.E := by linarith [apron_ge p.E]
  have hb := p.B_pos n
  have hq := zero_lt_one.trans p.one_lt_real
  rw [← Real.log_pow, ← Real.log_mul ha.ne' (pow_pos hb _).ne',
      ← Real.log_pow, ← Real.log_pow, ← Real.log_pow,
      ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (Nat.cast_pos.mpr (p.cap_pos n))
  rw [cap, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  gcongr
  exact box_card _ (p.radius_ge n)

/-- Common large-scale hypotheses in finite calculations. -/
structure Good : Prop where
  B : 100 ≤ p.B n
  apron : Arch.apron p.E ≤ p.B n
  r : p.r ≤ p.B n
  u : p.u ≤ p.B n
  mb : ‖(p.main n).arch⁻¹‖ ≤ p.B n
  rb (i) : ‖(p.rowGen n i).arch⁻¹‖ ≤ p.B n
  unit : ‖(p.unit n)⁻¹‖ ≤ 1

lemma eventually_good : ∀ᶠ n in atTop, p.Good n := by
  have lim : Tendsto (fun n => p.slack * p.X n ^ (1 - p.K)) atTop (𝓝 0) := by
    have := zero_lt_one.trans_le p.slack_ge
    monomial_speed p.scale [p.K_ge]
  filter_upwards [p.B_tendsto.eventually (eventually_ge_atTop 100),
    p.B_tendsto.eventually (eventually_ge_atTop (apron p.E)),
    p.B_tendsto.eventually (eventually_ge_atTop (p.r : ℝ)),
    p.B_tendsto.eventually (eventually_ge_atTop (p.u : ℝ)),
    p.B_tendsto.eventually (eventually_ge_atTop p.slack),
    lim.eventually (ge_mem_nhds zero_lt_one)] with n B ap r u hs hu
  exact ⟨B, ap, r, u, (p.main_inv n).trans hs,
    fun i => (p.row_inv n i).trans hs, (p.unit_inv n).trans hu⟩

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
