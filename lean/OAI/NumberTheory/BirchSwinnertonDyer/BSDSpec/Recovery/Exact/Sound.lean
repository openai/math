module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact.Exact
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Soundness of expression language
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact

open Filter Topology Set

namespace UnitDisk
variable {K : Type*} [NormedField K]

structure Holds (f : K → K) (r : ℝ) : Prop where
  small x (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ r
  lip x y (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖f x - f y‖ ≤ r * ‖x-y‖

variable {f g : K → K} {r s : ℝ}

lemma Holds.nn (hf : Holds f r) : 0 ≤ r :=
  (norm_nonneg _).trans (hf.small 0 (by simp))

lemma Holds.mono (hf : Holds f r) (hrs : r ≤ s) : Holds f s where
  small _ hx := (hf.small _ hx).trans hrs
  lip _ _ hx hy := (hf.lip _ _ hx hy).trans (by gcongr)

lemma Holds.zero : Holds (fun _ : K => 0) 0 := by constructor <;> simp

lemma Holds.add (hf : Holds f r) (hg : Holds g s) : Holds (fun x => f x + g x) (r+s) where
  small _ hx := (norm_add_le ..).trans (add_le_add (hf.small _ hx) (hg.small _ hx))
  lip x y hx hy := by
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le ..).trans (add_le_add (hf.lip _ _ hx hy) (hg.lip _ _ hx hy))

lemma Holds.mul (hf : Holds f r) {a : K} (h : ‖a‖ ≤ s) :
    Holds (fun x => a * f x) (s * r) where
  small _ hx := by
    rw [norm_mul]
    exact mul_le_mul h (hf.small _ hx) (norm_nonneg _) ((norm_nonneg _).trans h)
  lip _ _ hx hy := by
    rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul h (hf.lip _ _ hx hy) (norm_nonneg _) ((norm_nonneg _).trans h)

lemma Holds.pow (i : ℕ) : Holds (fun x : K => x ^ i) (i+1:ℝ) where
  small _ hx := by
    rw [norm_pow]
    exact (pow_le_one₀ (norm_nonneg _) hx).trans (by simp)
  lip x y hx hy := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ, show x^i*x-y^i*y=(x^i-y^i)*x+y^i*(x-y) by ring,
        Nat.cast_succ, add_mul, one_mul]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul, norm_mul, norm_pow]
      exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy))

lemma Holds.scale (hf : Holds f r) {a : K} (ha : 0 < ‖a‖) (h : 2*r ≤ ‖a‖) :
    Holds (fun x => f x / a) (1/2) := by
  simp_rw [div_eq_inv_mul]
  apply (hf.mul le_rfl).mono
  rw [norm_inv, inv_mul_le_iff₀ ha]
  linarith

lemma Holds.root [CompleteSpace K] (hf : Holds f (1/2)) :
    ∃! x, ‖x‖ ≤ 1 ∧ f x = x := by
  let s := {x : K | ‖x‖ ≤ 1}
  have h : IsComplete s := (isClosed_le continuous_norm continuous_const).isComplete
  have k : MapsTo f s s := fun _ hx => (hf.small _ hx).trans (by norm_num)
  have c : ContractingWith (1/2) (k.restrict _ _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa only [Subtype.dist_eq, dist_eq_norm_sub, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] using! hf.lip _ _ x.property y.property
  obtain ⟨x,hx,e,_⟩ := c.exists_fixedPoint' h k (show 0 ∈ s by simp [s]) (edist_ne_top _ _)
  refine ⟨x,⟨hx,e⟩, fun y ⟨hy,ey⟩ => ?_⟩
  have := hf.lip y x hy hx
  rw [e.eq, ey] at this
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  linarith

lemma Holds.iter (hf : Holds f (1/2)) {x : K} (h : ‖x‖ ≤ 1 ∧ f x = x) (n : ℕ) :
    ‖f^[n] 0‖ ≤ 1 ∧ dist x (f^[n] 0) ≤ (1/2)^n := by
  induction n with
  | zero => simpa using h.1
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    refine ⟨(hf.small _ ih.1).trans (by norm_num), ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0:ℝ) ≤ 1/2))
    simpa only [h.2, dist_eq_norm_sub] using hf.lip _ _ h.1 ih.1

end UnitDisk

open UnitDisk

namespace Scalar

variable (s : Scalar)

def weight : ℚ := (s.2.2.map fun (i,a) => (i+1 : ℚ) * |a|).sum

lemma scale_pos : 0 < s.scale := lt_of_lt_of_le zero_lt_one (le_max_left ..)

lemma holds : Holds s.step (1/2) := by
  have h : 0 < (s.scale : ℝ) := by exact_mod_cast s.scale_pos
  refine Holds.scale (r := s.weight) ?_ (norm_pos_iff.mpr h.ne') ?_
  · unfold weight
    induction s.2.2 with
    | nil => simpa using Holds.zero (K := ℝ)
    | cons e l ih =>
      obtain ⟨i,a⟩ := e
      simp only [List.map_cons, List.sum_cons]
      rw [Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_add, Rat.cast_one, Rat.cast_natCast]
      rw [mul_comm _ |(a:ℝ)|]
      exact ((Holds.pow _).mul le_rfl).add ih
  · rw [Real.norm_of_nonneg h.le]
    exact_mod_cast (le_max_right .. : 2*s.weight ≤ s.scale)

lemma unique : ∃! x, |x| ≤ 1 ∧ s.step x = x := s.holds.root

def x : ℝ := Classical.epsilon fun x => |x| ≤ 1 ∧ s.step x = x

lemma fixed : |s.x| ≤ 1 ∧ s.step s.x = s.x :=
  Classical.epsilon_spec s.unique.exists

lemma value_bound : |s.value| ≤ s.bound := by
  unfold value bound
  push_cast
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) s.fixed.1

open Polynomial in
lemma algebraic : IsAlgebraic ℚ s.value := by
  suffices hx : IsAlgebraic ℚ s.x from
    (isAlgebraic_algebraMap s.1).add ((isAlgebraic_algebraMap s.2.1).mul hx)
  let P : ℚ[X] := (s.2.2.map fun (i,a) => C a * X^i).sum * C (s.scale⁻¹)
  have eval (y : ℝ) : aeval y P = s.step y := by
    simp [P, step, div_eq_mul_inv, map_list_sum, Function.comp_def]
  refine ⟨P-X, sub_ne_zero.mpr ?_, ?_⟩
  · intro h
    have := s.holds.small 1 (by simp)
    rw [← eval, h, aeval_X, norm_one] at this
    norm_num at this
  · rw [map_sub, eval, s.fixed.2, aeval_X, sub_self]

end Scalar

namespace Poly

variable (P : Poly) {t : ℂ}

lemma holds (ht : ‖t‖ ≤ 32) : Holds (P.eval t) P.weight := by
  induction P with
  | nil => simpa [weight] using! Holds.zero (K := ℂ)
  | cons e l ih =>
    obtain ⟨i,j,s⟩ := e
    change Holds (fun y => t^i * y^j * s.value + eval l t y)
      ((32^i * (j+1) * s.bound + weight l : ℚ) : ℝ)
    push_cast
    apply Holds.add _ ih
    simp_rw [mul_comm _ (s.value:ℂ)]
    rw [mul_comm _ (s.bound:ℝ)]
    refine ((Holds.pow _).mul ?_).mul ?_
    · rw [norm_pow]
      gcongr
    · rw [Complex.norm_real]
      exact s.value_bound

def scale : ℚ := max 1 (2 * P.weight)

lemma half (ht : ‖t‖ ≤ 32) : Holds (P.small t) (1/2) := by
  have h : (1:ℝ) ≤ P.scale := by exact_mod_cast (le_max_left .. : 1 ≤ P.scale)
  have e : ‖(P.scale:ℂ)‖ = P.scale := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine (P.holds ht).scale (a := (P.scale:ℂ)) (by rw [e]; linarith) ?_
  rw [e]
  exact_mod_cast (le_max_right .. : 2 * P.weight ≤ P.scale)

lemma analytic {y : ℂ → ℂ} (hy : AnalyticAt ℂ y t) :
    AnalyticAt ℂ (fun z => P.eval z (y z)) t := by
  induction P with
  | nil => exact analyticAt_const
  | cons e l ih =>
    obtain ⟨i,j,s⟩ := e
    change AnalyticAt ℂ (fun z => z^i * y z^j * s.value + eval l z (y z)) t
    exact (by fun_prop : AnalyticAt ℂ (fun z => z^i * y z^j * s.value) t).add ih

lemma analytic_small {y : ℂ → ℂ} (hy : AnalyticAt ℂ y t) :
    AnalyticAt ℂ (fun z => P.small z (y z)) t :=
  (P.analytic hy).div_const

open scoped ComplexConjugate

lemma conj_eval (t : ℝ) (y : ℂ) : conj (P.eval t y) = P.eval t (conj y) := by
  simp [eval, map_list_sum, Function.comp_def]

lemma conj_small (t : ℝ) (y : ℂ) : conj (P.small t y) = P.small t (conj y) := by
  simp [small, conj_eval]

end Poly

namespace Branch

variable (b : Branch) {t : ℂ}

lemma holds (ht : ‖t‖ ≤ 32) : Holds (b.step t) (1/2) :=
  b.1.half ht

def y (t : ℂ) : ℂ := Classical.epsilon fun y => ‖y‖ ≤ 1 ∧ b.step t y = y

lemma fixed (ht : ‖t‖ ≤ 32) : ‖b.y t‖ ≤ 1 ∧ b.step t (b.y t) = b.y t :=
  Classical.epsilon_spec (b.holds ht).root.exists

lemma y_unique (ht : ‖t‖ ≤ 32) {y : ℂ} (hy : ‖y‖ ≤ 1 ∧ b.step t y = y) :
    b.y t = y := (b.holds ht).root.unique (b.fixed ht) hy

lemma denom_ge (ht : ‖t‖ ≤ 32) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    1/2 ≤ ‖b.denom t y‖ := by
  unfold denom
  have h := norm_sub_le (1 + b.2.1.small t y) (b.2.1.small t y)
  rw [add_sub_cancel_right, norm_one] at h
  linarith [(b.2.1.half ht).small y hy]

lemma safe (ht : ‖t‖ ≤ 32) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    b.denom t y ≠ 0 ∧ ‖b.h t y‖ ≤ b.bound := by
  have d := b.denom_ge ht hy
  have hd : 0 < ‖b.denom t y‖ := by linarith
  refine ⟨norm_pos_iff.mp hd, ?_⟩
  unfold bound h
  push_cast
  rw [norm_div]
  have h := (b.2.2.holds ht).small y hy
  rw [div_le_iff₀ hd]
  nlinarith [norm_nonneg (b.2.2.eval t y)]

lemma fn_bound (ht : ‖t‖ ≤ 32) : ‖b.fn t‖ ≤ b.bound :=
  (b.safe ht (b.fixed ht).1).2

lemma analytic_y (ht : ‖t‖ < 32) : AnalyticAt ℂ b.y t := by
  let u : ℕ → ℂ → ℂ := fun n z => (b.step z)^[n] 0
  let S := {z : ℂ | ‖z‖ < 32}
  have hS : IsOpen S := isOpen_lt continuous_norm continuous_const
  have h : TendstoUniformlyOn u b.y atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [h0.eventually_lt_const hε] with n hn z hz
    have hz' := le_of_lt (show ‖z‖ < 32 from hz)
    exact ((b.holds hz').iter (b.fixed hz') n).2.trans_lt hn
  apply (h.tendstoLocallyUniformlyOn.differentiableOn _ hS).analyticAt (hS.mem_nhds ht)
  exact .of_forall fun n z _ => (show AnalyticAt ℂ (u n) z from by
    induction n with
    | zero => exact analyticAt_const
    | succ n ih =>
      simp_rw [u, Function.iterate_succ_apply']
      exact b.1.analytic_small ih).differentiableAt.differentiableWithinAt

lemma analytic_fn (ht : ‖t‖ < 32) : AnalyticAt ℂ b.fn t := by
  have h := b.analytic_y ht
  exact (b.2.2.analytic h).div (analyticAt_const.add (b.2.1.analytic_small h))
    (b.safe ht.le (b.fixed ht.le).1).1

open scoped ComplexConjugate

lemma conj_y (t : ℝ) (ht : ‖(t:ℂ)‖ ≤ 32) : conj (b.y t) = b.y t := by
  refine Eq.symm (b.y_unique ht ⟨by simpa using (b.fixed ht).1, ?_⟩)
  simpa [step, Poly.conj_small] using congrArg conj (b.fixed ht).2

lemma sound : b.Sound where
  root _ ht := (b.holds (ht.trans (by norm_num))).root
  interior _ _ ht hy := ((b.holds (ht.trans (by norm_num))).small _ hy).trans_lt (by norm_num)
  contraction _ _ _ ht hy hz := by
    refine ((b.holds (ht.trans (by norm_num))).lip _ _ hy hz).trans ?_
    exact le_of_eq (by ring)
  safe _ _ ht hy := b.safe (ht.trans (by norm_num)) hy
  analytic _ ht := b.analytic_fn (ht.trans_lt (by norm_num))
  real t ht := by
    have ht' : ‖(t:ℂ)‖ ≤ 32 := by rw [Complex.norm_real]; exact ht.trans (by norm_num)
    rw [← Complex.conj_eq_iff_im]
    change conj (b.h t (b.y t)) = _
    simp [h, denom, Poly.conj_eval, Poly.conj_small, b.conj_y t ht']
    rfl

end Branch

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact
