module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Chant
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Phase averaging, from unique factorization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open scoped ComplexConjugate

lemma circle_cont : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val

namespace Phase

scoped instance : MeasurableSpace Circle := borel _
scoped instance : BorelSpace Circle := ⟨rfl⟩

def wheel : Measure Circle := Measure.haarMeasure ⊤

instance : wheel.IsMulLeftInvariant := by unfold wheel; infer_instance

instance : IsProbabilityMeasure wheel :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

lemma int_cpt {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma integral_zero {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] (f : G → ℂ)
    (hm : ∀ x y, f (x*y) = f x * f y) {x : G} (hx : f x ≠ 1) :
    ∫ y, f y ∂μ = 0 := by
  have h := integral_mul_left_eq_self (μ := μ) f x
  simp only [hm, integral_const_mul] at h
  exact (mul_left_eq_self₀.mp h).resolve_left hx

abbrev Ω (q : Pitch) := q.Pool → Circle
def fair (q : Pitch) : Measure (Ω q) := Measure.pi fun _ => wheel

instance (q : Pitch) : IsProbabilityMeasure (fair q) := by unfold fair; infer_instance
instance (q : Pitch) : (fair q).IsMulLeftInvariant := by unfold fair; infer_instance

variable {q : Pitch}

/-- Character of a single key in the model. -/
def fingering (k : q.Key) : C(Ω q, ℂ) :=
  ⟨fun z => (z k.1 : ℂ) ^ (k.2.val + 1), (circle_cont.comp (continuous_apply (A := fun _ => Circle) k.1)).pow _⟩

def path (q : Pitch) (y : ℝ) : Ω q :=
  fun v => Circle.exp (-y * tick v.val)

theorem path_cont : Continuous (path q) := by
  unfold path
  fun_prop

theorem fingering_path (k : q.Key) (y : ℝ) :
    fingering k (path q y) = wave y (q.freq k) := by
  obtain ⟨v,j⟩ := k
  change ((Circle.exp (-y * tick v.val) ^ (j.val + 1) : Circle) : ℂ) = _
  rw [← Circle.exp_natCast_mul, Circle.coe_exp, wave, q.freq_eq]
  congr 1
  push_cast
  ring


/-! Products/conjugates of key phases come from pairs of positive integers with
multiplicative bounds. This is where unique factorization enters. -/

private def echo (n : ℕ) (z : Ω q) : Circle :=
  ∏ v : q.Pool, z v ^ n.factorization (base v.val)

private lemma echo_mul_left {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (z : Ω q) :
    echo (n*m) z = echo n z * echo m z := by
  simp only [echo, Nat.factorization_mul hn.ne' hm.ne', Finsupp.add_apply, pow_add,
    Finset.prod_mul_distrib]

private lemma echo_mul_right (n : ℕ) (x y : Ω q) :
    echo n (x*y) = echo n x * echo n y := by
  simp only [echo, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

private lemma echo_power (v : q.Pool) (j : ℕ) (z : Ω q) :
    echo (base v.val ^ j) z = z v ^ j := by
  rw [echo, (base_prime _).factorization_pow, Fintype.prod_eq_single v, Finsupp.single_eq_same]
  intro w hw
  rw [Finsupp.single_eq_of_ne, pow_zero]
  exact (fun h => hw (q.pool_injective (base_injective h)))

private lemma echo_one (z : Ω q) : echo 1 z = 1 := by simp [echo]

private def Mono (d : ℝ) (f : C(Ω q, ℂ)) : Prop :=
  ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n ≤ Real.exp d ∧ m ≤ Real.exp d ∧
    (∀ z, f z = ((echo n z / echo m z : Circle) : ℂ)) ∧
    ∀ y, f (path q y) = wave y (Real.log n - Real.log m)

private theorem mono_one : Mono 0 (1 : C(Ω q, ℂ)) :=
  ⟨1, 1, by simp [wave]⟩

private theorem mono_fingering (k : q.Key) (h : q.freq k ≤ q.cap) :
    Mono q.cap (fingering k) := by
  obtain ⟨v,j⟩ := k
  let n := base v.val ^ (j.val+1)
  have hn : 0 < n := pow_pos (base_prime _).pos _
  have l : Real.log n = q.freq (v,j) := by simp [n, Real.log_pow, q.freq_eq, tick]
  have b : n ≤ Real.exp q.cap := by
    rwa [← Real.log_le_iff_le_exp (by positivity), l]
  refine ⟨n, 1, hn, Nat.one_pos, b, (Nat.cast_le.mpr hn).trans b, fun z => ?_, ?_⟩
  · rw [echo_one, echo_power, div_one]
    rfl
  · simp [l, fingering_path]

section
variable {c d : ℝ} {f g : C(Ω q, ℂ)}

private theorem Mono.conj (hf : Mono c f) : Mono c (star f) := by
  obtain ⟨n,m,hn,hm,bn,bm,e,p⟩ := hf
  refine ⟨m,n,hm,hn,bm,bn,fun z => ?_, fun y => ?_⟩
  · rw [ContinuousMap.star_apply, e, RCLike.star_def, ← Circle.coe_inv_eq_conj, inv_div]
  · rw [ContinuousMap.star_apply, p, RCLike.star_def, wave, wave, ← Complex.exp_conj]
    congr 1
    simp only [Complex.ofReal_sub, map_mul, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring

private theorem Mono.mul (hf : Mono c f) (hg : Mono d g) :
    Mono (c+d) (f*g) := by
  obtain ⟨n,m,hn,hm,bn,bm,e,p⟩ := hf
  obtain ⟨u,v,hu,hv,bu,bv,k,s⟩ := hg
  refine ⟨n*u,m*v,Nat.mul_pos hn hu,Nat.mul_pos hm hv,?_,?_,fun z => ?_,fun y => ?_⟩
  · rw [Nat.cast_mul, Real.exp_add]; gcongr
  · rw [Nat.cast_mul, Real.exp_add]; gcongr
  · rw [ContinuousMap.mul_apply, e, k, echo_mul_left hn hu, echo_mul_left hm hv,
      ← Circle.coe_mul, div_mul_div_comm]
  · rw [ContinuousMap.mul_apply, p, s, wave, wave, wave, ← Complex.exp_add,
      Nat.cast_mul, Nat.cast_mul, Real.log_mul, Real.log_mul]
    · congr 1
      push_cast
      ring
    all_goals positivity

end

private lemma gap_one {n m : ℕ} (hm : 0 < m) (hn : m < n) :
    (n : ℝ)⁻¹ ≤ Real.log n - Real.log m := by
  have hp : 0 < n := hm.trans hn
  rw [← Real.log_div (by positivity) (by positivity)]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  have : (m:ℝ) + 1 ≤ n := by exact_mod_cast hn
  field_simp
  linarith

private lemma gap {d : ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (bn : n ≤ Real.exp d) (bm : m ≤ Real.exp d) (h : n ≠ m) :
    (Real.exp d)⁻¹ ≤ |Real.log n - Real.log m| := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [abs_sub_comm]
    exact (inv_anti₀ (by positivity) bm).trans
      ((gap_one hn h).trans (le_abs_self _))
  · exact (inv_anti₀ (by positivity) bn).trans
      ((gap_one hm h).trans (le_abs_self _))

private lemma wave_not_one (t : ℝ) (ht : t ≠ 0) :
    ∃ y, wave y t ≠ 1 := by
  refine ⟨-Real.pi / t, ?_⟩
  rw [wave, show -(Complex.I * ((-Real.pi / t : ℝ):ℂ))*t = Real.pi*Complex.I by
    push_cast
    have : (t:ℂ) ≠ 0 := by exact_mod_cast ht
    field_simp, Complex.exp_pi_mul_I]
  norm_num

private lemma wave_average {T H d t : ℝ} (hH : 0 < H) (h : (Real.exp d)⁻¹ ≤ |t|) :
    ‖∫ y, wave y t ∂ordinates T H‖ ≤ H⁻¹ * (2 * Real.exp d) := by
  have p : 0 < |t| := lt_of_lt_of_le (by positivity) h
  let c : ℂ := -Complex.I*t
  have cn : ‖c‖ = |t| := by simp [c]
  have e (y) : wave y t = Complex.exp (c*y) := by
    rw [wave]; congr 1; dsimp [c]; ring
  have u (y : ℝ) : ‖Complex.exp (c*y)‖ = 1 := by simp [c,Complex.norm_exp]
  rw [integral_ord hH, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [e]
  rw [integral_exp_mul_complex (norm_pos_iff.mp (cn.symm ▸ p)), norm_div, cn]
  calc
    _ ≤ 2 / (Real.exp d)⁻¹ := by
      gcongr
      exact (norm_sub_le ..).trans (by rw [u, u]; norm_num)
    _ = _ := div_inv_eq_mul ..

@[no_expose] private def difference (T H : ℝ) : C(Ω q, ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∫ y, f (path q y) ∂ordinates T H) - ∫ z, f z ∂fair q
  map_add' f g := by
    simp only [ContinuousMap.add_apply]
    rw [integral_add,
      integral_add (int_cpt f.continuous) (int_cpt g.continuous)]
    · abel
    · exact int_ord (f.continuous.comp path_cont)
    · exact int_ord (g.continuous.comp path_cont)
  map_smul' c f := by simp [mul_sub, integral_const_mul]

private lemma difference_mono {T H d : ℝ} (hH : 0 < H) {f : C(Ω q, ℂ)} (hf : Mono d f) :
    ‖difference T H f‖ ≤ H⁻¹ * (2 * Real.exp d) := by
  change ‖(∫ y, f (path q y) ∂ordinates T H) - ∫ z, f z ∂fair q‖ ≤ _
  obtain ⟨n,m,hn,hm,bn,bm,e,p⟩ := hf
  by_cases he : n = m
  · have := prob_ord T hH
    simp_rw [e, he, div_self', Circle.coe_one, integral_const, probReal_univ, sub_self, norm_zero]
    positivity
  have b := gap hn hm bn bm he
  obtain ⟨y,hy⟩ := wave_not_one _ (abs_pos.mp (lt_of_lt_of_le (by positivity) b))
  rw [integral_zero f _ (show f (path q y) ≠ 1 by rwa [p]), sub_zero]
  · simp_rw [p]
    exact wave_average hH b
  · intro x z
    rw [e, e, e, echo_mul_right, echo_mul_right, ← Circle.coe_mul, div_mul_div_comm]

variable (a : q.Key → ℂ)

/-- The real random phase model. -/
def solo (v : q.Pool) (z : Circle) : ℝ :=
  (∑ j : q.Slot, a (v,j) * (z:ℂ) ^ (j.val+1)).re

def chorus (z : Ω q) : ℝ := ∑ v, solo a v (z v)

theorem solo_continuous (v : q.Pool) : Continuous (solo a v) := by
  have := circle_cont
  unfold solo
  fun_prop

theorem chorus_continuous : Continuous (chorus a) :=
  continuous_finsetSum _ fun v _ => (solo_continuous a v).comp (continuous_apply _)

theorem chorus_eq (z : Ω q) :
    chorus a z = (∑ k, a k * fingering k z).re := by
  rw [chorus, Fintype.sum_prod_type, Complex.re_sum]
  rfl

theorem chorus_path (y : ℝ) : chorus a (path q y) = (song q a y).re := by
  simp_rw [chorus_eq, fingering_path]
  rfl

private def play : C(Ω q, ℂ) := ⟨fun z => chorus a z, Complex.continuous_ofReal.comp (chorus_continuous a)⟩

private theorem play_mul (g : C(Ω q, ℂ)) :
    play a * g = ∑ k,
      ((a k / 2) • (fingering k * g) + (conj (a k) / 2) • (star (fingering k) * g)) := by
  ext z : 1
  rw [ContinuousMap.sum_apply]
  change (chorus a z : ℂ) * g z = _
  rw [chorus_eq, Complex.re_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Complex.re_eq_add_conj, map_mul]
  change _ = (a k/2) * (fingering k z * g z) +
    (conj (a k)/2) * (conj (fingering k z) * g z)
  ring

private theorem difference_pow {T H : ℝ} (hH : 0 < H) (ha : ∀ k, a k ≠ 0 → q.freq k ≤ q.cap)
    (n : ℕ) {d : ℝ} {f : C(Ω q, ℂ)} (hf : Mono d f) :
    ‖difference T H (play a ^ n * f)‖ ≤
      (∑ k, ‖a k‖)^n * (H⁻¹ * (2 * Real.exp (n*q.cap + d))) := by
  induction n generalizing d f with
  | zero => simpa using difference_mono (T := T) hH hf
  | succ n ih =>
    rw [pow_succ', mul_assoc, play_mul, map_sum, pow_succ', mul_assoc,
      Nat.cast_succ, add_one_mul, add_assoc, Finset.sum_mul]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun k _ => ?_))
    by_cases hk : a k = 0
    · simp [hk]
    rw [map_add, map_smul, map_smul, mul_left_comm (fingering k), mul_left_comm (star (fingering k))]
    refine (norm_add_le ..).trans ?_
    simp only [norm_smul, norm_div, Complex.norm_conj, Complex.norm_ofNat]
    have m := mono_fingering k (ha k hk)
    have p : 0 ≤ ‖a k‖ / 2 := by positivity
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih (m.mul hf)) p)
      (mul_le_mul_of_nonneg_left (ih (m.conj.mul hf)) p)).trans ?_
    rw [← add_mul, add_halves]

/-- Moment comparison to the phase model. -/
theorem compare {T H : ℝ} (hH : 0 < H) (ha : ∀ k, a k ≠ 0 → q.freq k ≤ q.cap)
    (n : ℕ) :
    |(∫ y, (song q a y).re ^ n ∂ordinates T H) - ∫ z, chorus a z ^ n ∂fair q| ≤
      (∑ k, ‖a k‖)^n * (H⁻¹ * (2 * Real.exp (n*q.cap))) := by
  have h := difference_pow a (T := T) hH ha n mono_one
  rw [add_zero, mul_one] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    ← integral_complex_ofReal, ← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, ← chorus_path]
  exact h

/-! ## Orthogonality -/

lemma zpow_zero {k : ℤ} (hk : k ≠ 0) : ∫ z : Circle, ((z ^ k : Circle) : ℂ) ∂wheel = 0 := by
  apply integral_zero _ _ (x := Circle.exp (Real.pi / k))
  · rw [← Circle.exp_intCast_mul, mul_div_cancel₀, Ne, Circle.coe_eq_one]
    · exact Circle.exp_pi_ne_one
    · exact_mod_cast hk
  · intro x y
    rw [mul_zpow, Circle.coe_mul]

lemma spin_zero (c : ℂ) {i : ℕ} (hi : 0 < i) :
    ∫ z : Circle, c * (z:ℂ)^i ∂wheel = 0 := by
  rw [integral_const_mul]
  have h := zpow_zero (k := i) (by positivity)
  simp only [zpow_natCast, Circle.coe_pow] at h
  rw [h, mul_zero]

lemma spin_pair (c : ℂ) (i j : ℕ) :
    ∫ z : Circle, c * ((z:ℂ)^i * conj ((z:ℂ)^j)) ∂wheel =
      if i = j then c else 0 := by
  rw [integral_const_mul]
  have e (z : Circle) :
      (z:ℂ)^i * conj ((z:ℂ)^j) = ((z ^ ((i:ℤ)-j) : Circle) : ℂ) := by
    rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, Circle.coe_mul,
      Circle.coe_inv_eq_conj]
    rfl
  simp_rw [e]
  split
  · subst j; simp
  · rw [zpow_zero (by omega), mul_zero]

private lemma wheel_re {f : Circle → ℂ} (hf : Continuous f) :
    (∫ z, (f z).re ∂wheel) = (∫ z, f z ∂wheel).re := integral_re (int_cpt hf)

attribute [local fun_prop] circle_cont

lemma wheel_pair (c d : ℂ) {i : ℕ} (hi : 0 < i) (j : ℕ) :
    ∫ z : Circle, (c * (z:ℂ)^i).re * (d * (z:ℂ)^j).re ∂wheel =
      if i = j then (c * conj d).re / 2 else 0 := by
  have e (u : ℂ) :
      (c * u^i).re * (d * u^j).re =
        ((c*d * u^(i+j) + c*conj d * (u^i * conj (u^j))) / 2).re := by
    trans ((c * u^i) * ↑(d * u^j).re).re
    · symm; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    congr 1
    rw [Complex.re_eq_add_conj, pow_add, map_mul]
    ring
  simp_rw [e]
  rw [wheel_re, integral_div, integral_add, spin_zero _ (by omega), spin_pair]
  · split <;> simp
  · exact int_cpt (by fun_prop)
  · exact int_cpt (by fun_prop)
  · fun_prop

variable (v : q.Pool)

theorem solo_mean : ∫ z, solo a v z ∂wheel = 0 := by
  unfold solo
  rw [wheel_re, integral_finsetSum]
  · simp only [spin_zero _ (Nat.succ_pos _), Finset.sum_const_zero, Complex.zero_re]
  · exact fun _ _ => int_cpt (by fun_prop)
  · fun_prop

theorem solo_var : ∫ z, solo a v z ^ 2 ∂wheel =
    ∑ j, ‖a (v,j)‖^2 / 2 := by
  simp only [solo, Complex.re_sum, sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finsetSum]
    · simp only [wheel_pair _ _ (Nat.succ_pos _)]
      rw [Fintype.sum_eq_single j]
      · rw [ite_eq_left rfl, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq]
      · intro k hk
        exact ite_eq_right (fun h => hk (Fin.ext (Nat.succ.inj h)))
    · exact fun _ _ => int_cpt (by fun_prop)
  · exact fun _ _ => int_cpt (by fun_prop)

theorem solo_bound (z : Circle) : |solo a v z| ≤ ∑ j, ‖a (v,j)‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le ..).trans ?_)
  simp

end Phase
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
