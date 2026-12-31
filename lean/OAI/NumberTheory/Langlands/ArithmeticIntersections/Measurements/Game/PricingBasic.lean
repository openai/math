module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Game
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.ReadingBasic

/-!
# Rates and spectral fees
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open NumberField MeasureTheory Tensor
open scoped RealInnerProductSpace
namespace Game

variable {p : ℕ} [Fact p.Prime] {X D : Type} (G : Game p X D)

/-- Record rate for an alphabet. -/
def rate (Y : Type) : ℝ := Real.log (Nat.card Y) / Real.log G.M

lemma dwt_zero [Subsingleton D] : G.dwt = 0 := by
  cases isEmpty_or_nonempty D
  · simp [dwt]
  simp [dwt]

lemma wt_add : G.wt + G.r.weight + G.dwt = G.rate X := by
  simp [wt, rate]

lemma bill_eq {g j d} (hg : Integrable g G.μ) (hj : Integrable j G.μ) (hd : Integrable d G.μ) :
    G.bill g j d =
      G.wt * (∫ q, g q ∂G.μ) +
      G.r.weight * (∫ q, j q ∂G.μ) +
      G.dwt * (∫ q, d q ∂G.μ) := by
  have h : Integrable (fun q => G.wt * g q + G.r.weight * j q) G.μ :=
    (hg.const_mul _).add (hj.const_mul _)
  rw [bill, integral_add h (hd.const_mul _),
    integral_add (hg.const_mul _) (hj.const_mul _)]
  simp only [integral_const_mul]

lemma bill_diag (g) : G.bill g g g = G.rate X * ∫ q, g q ∂G.μ := by
  simp only [bill, ← add_mul, wt_add, integral_const_mul]

lemma isOpen_shell : IsOpen G.shell := isOpen_slab

lemma measurableSet_shell : MeasurableSet G.shell := measurableSet_slab

lemma ae_shell : ∀ᵐ q ∂G.μ, q ∈ G.shell := ae_restrict_mem G.measurableSet_shell

variable {G} [Finite X]
namespace Valid
variable (hv : G.Valid)
include hv

lemma isFiniteMeasure : IsFiniteMeasure G.μ := isFiniteMeasure_slab hv.hu hv.ha

lemma integrable_norm : Integrable (fun q => ‖q‖) G.μ := integrableOn_norm_slab hv.hu hv.ha

lemma integrable_re : Integrable (fun q => q.re) G.μ :=
  hv.integrable_norm.mono' (by fun_prop) (ae_of_all _ Complex.abs_re_le_norm)

lemma integrable_im : Integrable (fun q => q.im) G.μ :=
  hv.integrable_norm.mono' (by fun_prop) (ae_of_all _ Complex.abs_im_le_norm)

lemma integrable_inner (v : Plane) : Integrable (fun q => ⟪v,q⟫) G.μ :=
  integrableOn_inner_slab hv.hu hv.ha v

lemma integrable_supp (s : Finset Plane) : Integrable (suppFun s) G.μ :=
  integrableOn_supp_slab hv.hu hv.ha s

lemma hab : G.a ≤ G.M * G.a := le_mul_of_one_le_left hv.ha.le hv.hM.le

lemma integral_inner (v : Plane) : (∫ q, ⟪v,q⟫ ∂G.μ) = 0 :=
  integral_slab_inner hv.hu hv.ha hv.hab v

lemma log_pos : 0 < Real.log G.M := Real.log_pos hv.hM

lemma integral_supp (s : Finset Plane) : (∫ q, suppFun s q ∂G.μ) =
    Real.log G.M * meanWidth s := by
  rw [μ, shell, integral_slab_supp hv.hu hv.ha hv.hab,
    mul_div_cancel_right₀ _ hv.ha.ne']

lemma rate_supp (s : Finset Plane) (Y : Type) :
    G.rate Y * (∫ q, suppFun s q ∂G.μ) = meanWidth s * Real.log (Nat.card Y) := by
  rw [hv.integral_supp, ← mul_assoc, rate, div_mul_cancel₀ _ hv.log_pos.ne', mul_comm]

lemma valid [ProfileAPI] : G.r.Valid := by
  cases hv.regime with
  | active _ _ _ _ _ hr => rw [hr]; exact Reading.valid_physical ..
  | box _ _ _ _ _ _ _ _ _ _ hr => rw [hr]; exact Reading.valid_branch ..
  | heat hr => rw [hr]; exact Reading.valid_digit ..

lemma rate_nonneg (Y : Type) : 0 ≤ G.rate Y := by
  refine div_nonneg ?_ hv.log_pos.le
  rcases Nat.eq_zero_or_pos (Nat.card Y) with h | h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

lemma dwt_nonneg : 0 ≤ G.dwt := hv.rate_nonneg D

lemma weight_nonneg : 0 ≤ G.r.weight := by
  cases hv.regime with
  | active _ _ _ _ _ hr => rw [hr]; exact zero_le_one
  | box _ _ _ _ _ _ _ _ _ _ hr => rw [hr]; exact Nat.cast_nonneg _
  | heat hr => rw [hr]; exact Nat.cast_nonneg _

variable [Nonempty X]

lemma wt_active [Finite D] {B I : Type} [Finite B] [Finite I]
    (e : X ≃ (B × D) × I) (hM : G.M = Nat.card I)
    (hr : G.r.weight = 1) : G.wt = G.rate B := by
  let x : X := Classical.ofNonempty
  have : Nonempty B := ⟨(e x).1.1⟩
  have : Nonempty D := ⟨(e x).1.2⟩
  have : 0 < Nat.card B := Nat.card_pos
  have : 0 < Nat.card D := Nat.card_pos
  have : 0 < G.M := zero_lt_one.trans hv.hM
  rw [wt, dwt, rate, Nat.card_congr e, Nat.card_prod, Nat.card_prod,
    Nat.cast_mul, Nat.cast_mul, ← hM, Real.log_mul, Real.log_mul, hr,
    add_div, add_div, div_self hv.log_pos.ne']
  · ring
  all_goals positivity

lemma wt_nonneg [Finite D] : 0 ≤ G.wt := by
  cases hv.regime with
  | active e _ hM _ _ hr =>
    rw [hv.wt_active e hM (by rw [hr]; rfl)]
    exact hv.rate_nonneg _
  | @box _ hM _ _ _ _ ι _ e m L hp _ _ _ hcard hr =>
    let := Fintype.ofFinite ι
    obtain ⟨j⟩ := e.index_nonempty
    have hd : p^m ∣ Nat.card X := (hp j).trans (by
      rw [hcard, finprod_eq_prod_of_fintype]
      exact Finset.dvd_prod_of_mem L (Finset.mem_univ j))
    rw [wt, dwt_zero, sub_zero, hr, sub_nonneg, le_div_iff₀ hv.log_pos]
    change (m : ℝ) * _ ≤ _
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (zero_lt_one.trans hv.hM) _) (by
      rw [hM]; exact_mod_cast Nat.le_of_dvd Nat.card_pos hd)
  | heat hr =>
    rw [wt, dwt_zero, sub_zero, hr]
    change 0 ≤ G.rate X - (↑(0:ℕ) : ℝ)
    rw [Nat.cast_zero, sub_zero]
    exact hv.rate_nonneg _

end Valid
end Game
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
