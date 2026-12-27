module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price.Margins
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.MixedAt
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Local Euler logarithm
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price

open Abelian Trace Moon Sonar Real Filter MeasureTheory
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
open scoped ComplexConjugate


lemma disk {x : ℂ} (h : ‖x‖ ≤ 1/2) :
    ‖Complex.log (1+x) - x‖ ≤ ‖x‖^2 := by
  refine (Complex.norm_log_one_add_sub_self_le (by linarith : ‖x‖ < 1)).trans ?_
  have i : (1-‖x‖)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left i (sq_nonneg _)

/-! ## Local logarithms -/

private def chip (v : FinitePrime K) (z : ℝ) : ℂ :=
  sizeAt (-(2+z)) v

private def tray (v : FinitePrime K) (s : Multiset ℂ) (z : ℝ) : ℂ :=
  (s.map fun x => -Complex.log (1 - x * chip v z)).sum

variable {v : FinitePrime K} {z : ℝ}

private lemma chip_bound {x : ℂ} (hz : 0 ≤ z) (hx : ‖x‖ = q v) :
    ‖x * chip v z‖ ≤ (q v : ℝ)⁻¹ := by
  rw [norm_mul,hx,chip,Complex.norm_real,Real.norm_of_nonneg (size_pos ..).le]
  unfold sizeAt
  nth_rw 1 [← Real.rpow_one (q v : ℝ)]
  rw [← Real.rpow_add (qp v), ← Real.rpow_neg_one]
  exact size_mono _ (by linarith)

private lemma chip_half {x : ℂ} (hz : 0 ≤ z) (hx : ‖x‖ = q v) :
    ‖x * chip v z‖ ≤ 1/2 :=
  (chip_bound hz hx).trans (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (q_two v))

private lemma slit {x : ℂ} (hz : 0 ≤ z) (hx : ‖x‖ = q v) :
    1 - x * chip v z ∈ Complex.slitPlane := by
  left
  rw [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr (((Complex.re_le_norm _).trans (chip_half hz hx)).trans_lt (by norm_num))

private lemma contSize (v : FinitePrime K) : Continuous fun z => sizeAt z v :=
  continuous_const.rpow continuous_id (fun _ => .inl (qp v).ne')

private lemma tray_est (hz : 0 ≤ z) {s : Multiset ℂ} (hs : ∀ x ∈ s, ‖x‖ = q v) :
    ContinuousAt (tray v s) z ∧
      ‖tray v s z - s.sum * chip v z‖ ≤ s.card * sizeAt (-2) v := by
  induction s using Multiset.induction with
  | empty => unfold tray; simp [continuousAt_const]
  | @cons x s ih =>
    simp only [Multiset.mem_cons,forall_eq_or_imp] at hs
    obtain ⟨j,k⟩ := ih hs.2
    have eq : tray v (x ::ₘ s) = fun u => -Complex.log (1 - x*chip v u) + tray v s u := by
      ext u : 1
      simp [tray]
    rw [eq]
    have c : Continuous (chip v) := by
      have := contSize v
      unfold chip
      fun_prop
    have k' : ContinuousAt (fun u => 1 - x*chip v u) z := by fun_prop
    refine ⟨(k'.clog (slit hz hs.1)).neg.add j,?_⟩
    rw [Multiset.sum_cons,add_mul,add_sub_add_comm,Multiset.card_cons,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul, add_comm (_*_)]
    refine (norm_add_le ..).trans (add_le_add ?_ k)
    let y := x * chip v z
    have b := disk (x := -y) (by rw [norm_neg]; exact chip_half hz hs.1)
    change ‖-Complex.log (1 + -y) - y‖ ≤ _
    rw [← norm_neg,neg_sub',neg_neg]
    refine b.trans ?_
    rw [norm_neg,sizeAt,rpow_neg (qp v).le,rpow_two, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (chip_bound hz hs.1) _


variable {V : Rho (Galois K)}

private def stack (v : FinitePrime K) (V : Rho (Galois K)) :=
  V.roots (geometric (canonical K) v)

private lemma stack_norm (h : EvenPlace V v) :
    ∀ x ∈ stack v V, ‖x‖ = q v := by
  unfold EvenPlace at h
  intro x hx
  simpa using h.norm x hx (.id _)

private lemma tray_real (hz : 0 ≤ z) (h : EvenPlace V v) :
    ((tray v (stack v V) z).re : ℂ) = tray v (stack v V) z := by
  have p := stack_norm h
  have t : (stack v V).map (conj) = stack v V := by
    unfold EvenPlace at h
    apply h.mixedAt.map_eq
    intro x hx
    obtain ⟨r,rfl⟩ := IntermediateField.mem_bot.mp hx
    simp
  apply Complex.conj_eq_iff_re.mp
  unfold tray
  rw [map_multiset_sum]
  congr 1
  conv_rhs => rw [← t]
  rw [Multiset.map_map,Multiset.map_map]
  refine Multiset.map_congr rfl (fun x hx => ?_)
  simp only [Function.comp_apply,map_neg, ← Complex.log_conj _
    (Complex.slitPlane_arg_ne_pi (slit hz (p x hx)))]
  simp [chip]

private lemma euler_exp (hz : 0 ≤ z) (h : EvenPlace V v) :
    euler (canonical K) V z v = Real.exp (tray v (stack v V) z).re := by
  rw [Complex.ofReal_exp,tray_real hz h,tray, Complex.exp_multiset_sum,
    Multiset.map_map,euler]
  congr 1
  refine Multiset.map_congr rfl (fun x hx => ?_)
  rw [Function.comp_apply,Complex.exp_neg,Complex.exp_log
    (Complex.slitPlane_ne_zero (slit hz (stack_norm h x hx)))]
  rfl

lemma EvenPlace.pos (h : EvenPlace V v) (hz : 0 ≤ z) :
    (euler (canonical K) V z v).im = 0 ∧ 0 < (euler (canonical K) V z v).re := by
  rw [euler_exp hz h]
  exact ⟨rfl, exp_pos _⟩

variable {W : Invoice K}

@[expose] def Bright (W : Invoice K) (v : FinitePrime K) : Prop :=
  ∀ i, EvenPlace (W i) v

@[expose] def tollR (W : Invoice K) (v : FinitePrime K) : ℝ := (toll W v).re

@[expose] def margin (W : Invoice K) (z : ℝ) (v : FinitePrime K) : ℝ :=
  log (factor (canonical K) W z v) - tollR W v * sizeAt (-z) v

private def sliver (v : FinitePrime K) (V : Rho (Galois K)) (z : ℝ) : ℝ :=
  (tray v (stack v V) z - V.char (geometric (canonical K) v) * chip v z).re

private lemma sliver_cont (hz : 0 ≤ z) (h : EvenPlace V v) :
    ContinuousAt (sliver v V) z :=
  let c : Continuous (chip v) :=
    Complex.continuous_ofReal.comp ((contSize v).comp (continuous_const.add continuous_id).neg)
  Complex.continuous_re.continuousAt.comp
    ((tray_est hz (stack_norm h)).1.sub (continuousAt_const.mul c.continuousAt))

private lemma sliver_bound (hz : 0 ≤ z) (h : EvenPlace V v) :
    ‖sliver v V z‖ ≤ V.dim * sizeAt (-2) v := by
  refine (Complex.abs_re_le_norm _).trans ?_
  have k := (tray_est hz (stack_norm h)).2
  unfold stack at k
  rwa [V.sum_roots, V.card_roots] at k

namespace Bright

private lemma factor_exp (h : Bright W v) (hz : 0 ≤ z) :
    factor (canonical K) W z v = Real.exp (net fun i => (tray v (stack v (W i)) z).re) := by
  simp only [Complex.ofReal_re,factor,fun i => euler_exp hz (h i),net,exp_sub]

lemma pos (h : Bright W v) (hz : 0 ≤ z) :
    0 < factor (canonical K) W z v := by rw [h.factor_exp hz]; positivity

private lemma margin_eq (h : Bright W v) (hz : 0 ≤ z) :
    margin W z v = net fun i => sliver v (W i) z := by
  have eq :
      toll W v * sizeAt (-z) v =
        net (fun i => (W i).char (geometric (canonical K) v) * chip v z) := by
    unfold toll quoteW net mark chip sizeAt
    rw [neg_add,Real.rpow_add (qp v), Real.rpow_neg (qp v).le 2,Real.rpow_two]
    push_cast
    ring
  apply_fun Complex.re at eq
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at eq
  rw [margin,h.factor_exp hz,log_exp,tollR,eq]
  simp only [net,sliver,Complex.sub_re]
  ring

lemma margin_tends (h : Bright W v) :
    Tendsto (fun z => margin W z v) (𝓝[>] 0) (𝓝 (margin W 0 v)) := by
  have c i := sliver_cont le_rfl (h i)
  have d : ContinuousAt (fun z => net fun i => sliver v (W i) z) 0 :=
    ((c _).sub (c _)).sub ((c _).sub (c _))
  rw [h.margin_eq le_rfl]
  refine (d.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using
    (h.margin_eq (le_of_lt hz)).symm

end Bright

lemma margin_bound (W : Invoice K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, Bright W v →
      ∀ z, 0 ≤ z → ‖margin W z v‖ ≤ C * sizeAt (-2) v := by
  let d i : ℝ := (W i).dim
  refine ⟨d .alb + d .variety + (d .chargeY + d .chargeZ), by unfold d; positivity,
    fun v h z hz => ?_⟩
  rw [h.margin_eq hz,add_mul,add_mul,add_mul]
  refine (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add ?_ ?_))
    ((norm_sub_le ..).trans (add_le_add ?_ ?_)))
  all_goals exact sliver_bound hz (h _)

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
variable {d : ℕ} {δ : FinitePrime K → ℝ} {A : Points K}

lemma Valid.bright (h : Valid d δ A ℓ W) : ∀ᶠ v in cofinite, Bright W v := by
  have e i := even_place (h.charged i)
  filter_upwards [e .alb,e .variety,e .chargeY,e .chargeZ] with v a b c d i
  cases i <;> assumption

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
