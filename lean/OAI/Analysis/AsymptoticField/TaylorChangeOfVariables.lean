module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Small changes of variables by Taylor expansion

For finitely many commuting bounded derivations `D i` on an ultrametric Banach
algebra, the formal expression

    f(x + w) = f + ∑ w_i D_i f + ...

converges to an algebra automorphism if each `‖w i‖ * ‖D i‖ < 1`. Here positive
integers are assumed to have norm one. We also give chain rules, quantitative
bounds, and the inverse as a convergent series. Used e.g. in the averaging step
of §A15.6.

We first isolate the purely algebraic Taylor recurrence and its consequences
for any sums; this part is used also for Paper III (RD).
-/

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

/-! ## Algebraic identities -/

section
open Finset

theorem hasSum_antidiagonal {A : Type*} [NormedAddCommGroup A]
    {f : ℕ × ℕ → A} {a} (hf : HasSum f a) :
    HasSum (fun n => ∑ p ∈ antidiagonal n, f p) a := by
  refine (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hf).sigma fun n => ?_
  rw [← Finset.sum_finset_coe]
  exact hasSum_fintype _

theorem hasSum_tail_nat {A : Type*} [NormedAddCommGroup A] {f : ℕ → A} {a} (hf : HasSum f a) :
    HasSum (fun n => f (n + 1)) (a - f 0) := by
  simpa only [sum_range_one] using (hasSum_nat_add_iff' 1).mpr hf

section

theorem split_degree {A : Type*} [AddCommMonoid A]
    (f : ℕ × ℕ → A) (n : ℕ) :
    (n + 1) • ∑ p ∈ antidiagonal (n + 1), f p =
      (∑ p ∈ antidiagonal n, (p.1 + 1) • f (p.1 + 1, p.2)) +
      ∑ p ∈ antidiagonal n, (p.2 + 1) • f (p.1, p.2 + 1) := by
  trans (∑ p ∈ antidiagonal (n + 1), p.1 • f p) + ∑ p ∈ antidiagonal (n + 1), p.2 • f p
  · rw [← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [← add_smul, mem_antidiagonal.mp hp]
  rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
  simp only [zero_smul, zero_add]

variable {ι A : Type*} [Fintype ι]

section

variable [CommRing A]

/-- Recurrence defining a Taylor substitution, with its step written without
denominators. "Degree" refers to degree in the displacement w. -/
structure TaylorSystem (D : ι → A → A) (w : ι → A) (T : ℕ → A → A) : Prop where
  cancel (n : ℕ) ⦃x y : A⦄ : (n + 1) • x = (n + 1) • y → x = y
  add (n x y) : T n (x + y) = T n x + T n y
  first (x) : T 0 x = x
  step (n x) : (n + 1) • T (n + 1) x = ∑ i, w i * T n (D i x)

variable {D : ι → A → A} {w : ι → A} {T : ℕ → A → A} (h : TaylorSystem D w T)
include h

theorem TaylorSystem.mul (hD : ∀ i f g, D i (f * g) = D i f * g + f * D i g) (n x y) :
    T n (x * y) = ∑ p ∈ antidiagonal n, T p.1 x * T p.2 y := by
  induction n generalizing x y with
  | zero => simp [h.first]
  | succ n ih =>
    apply h.cancel n
    rw [h.step, split_degree]
    simp only [hD, h.add, ih, mul_add, sum_add_distrib, mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [sum_comm]
      simp only [← smul_mul_assoc, h.step, sum_mul, mul_assoc]
    · rw [sum_comm]
      simp only [← mul_smul_comm, h.step, mul_sum, mul_left_comm]

private theorem TaylorSystem.deriv (dd : ∀ i j, Function.Commute (D i) (D j))
    (d : A →+ A) (hd : ∀ f g, d (f * g) = d f * g + f * d g)
    (comm : ∀ i, Function.Commute d (D i)) (n x) :
    d (T (n + 1) x) = (∑ i, d (w i) * T n (D i x)) + T (n + 1) (d x) := by
  induction n generalizing x with
  | zero =>
    have one y : T 1 y = ∑ i, w i * D i y := by simpa [h.first] using h.step 0 y
    simp only [zero_add, one, map_sum, hd, comm _ _, h.first, sum_add_distrib]
  | succ n ih =>
    apply h.cancel (n + 1)
    rw [← map_nsmul, h.step, smul_add, h.step]
    simp only [map_sum, hd, ih, comm _ _, mul_add, sum_add_distrib]
    rw [← add_assoc, add_left_inj, add_comm (n + 1) 1, add_smul, one_smul, add_right_inj]
    simp only [smul_sum, ← mul_smul_comm, h.step, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [dd i j _, mul_left_comm]

end

namespace TaylorSystem

variable [NormedCommRing A] {D : ι → A → A} {w : ι → A} {T : ℕ → A → A}
    (h : TaylorSystem D w T)
include h

theorem hasSum_mul [IsUltrametricDist A]
    (hD : ∀ i f g, D i (f * g) = D i f * g + f * D i g)
    {f g x y} (hf : HasSum (fun n => T n f) x) (hg : HasSum (fun n => T n g) y) :
    HasSum (fun n => T n (f * g)) (x * y) :=
  have : NonarchimedeanRing A := { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  (hasSum_antidiagonal (hf.mul_of_nonarchimedean hg)).congr_fun fun n => h.mul hD n f g

theorem chain (dd : ∀ i j, Function.Commute (D i) (D j))
    (d : A →+ A) (hd : ∀ f g, d (f * g) = d f * g + f * d g)
    (comm : ∀ i, Function.Commute d (D i)) (cont : Continuous d)
    {f x y} {z : ι → A} (hf : HasSum (fun n => T n f) x)
    (hy : HasSum (fun n => T n (d f)) y)
    (hz : ∀ i, HasSum (fun n => T n (D i f)) (z i)) :
    d x = y + ∑ i, d (w i) * z i := by
  have ht := hasSum_tail_nat (hf.map d cont)
  have hy' := hasSum_tail_nat hy
  rw [Function.comp_apply, h.first] at ht
  rw [h.first] at hy'
  apply (sub_left_inj (a := d f)).mp
  rw [add_comm, add_sub_assoc]
  exact ht.unique (((hasSum_sum fun i _ => (hz i).mul_left _).add hy').congr_fun
    fun n => h.deriv dd d hd comm n f)

end TaylorSystem
end

end

/-! ## Translation by small perturbations -/

namespace TaylorSubstitution

open Filter Topology
open scoped BigOperators

variable {𝕜 ι A : Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
  [NormedCommRing A] [NormedAlgebra 𝕜 A]

variable (D : ι → A →L[𝕜] A) (w : ι → A)

/-- Homogeneous Taylor term, via the directional-derivative recurrence. -/
def coeff : ℕ → A →L[𝕜] A
  | 0 => ContinuousLinearMap.id 𝕜 A
  | n + 1 => (↑(n + 1 : ℕ) : 𝕜)⁻¹ • ∑ i, ContinuousLinearMap.mul 𝕜 A (w i) ∘L coeff n ∘L D i

/-- Change of coordinates (pullback). -/
def pull : A →L[𝕜] A := ∑' n, coeff D w n

/-- Inverse pullback. -/
def undo : A →L[𝕜] A := ∑' n : ℕ, (1 - pull D w) ^ n

@[simp] theorem coeff_zero (f : A) : coeff D w 0 f = f := rfl

theorem coeff_succ (n : ℕ) (f : A) :
    coeff D w (n + 1) f =
      (↑(n + 1 : ℕ) : 𝕜)⁻¹ • ∑ i, w i * coeff D w n (D i f) := by
  rw [coeff, smul_apply, sum_apply]
  rfl

section Algebra
variable (hchar : ∀ n : ℕ, (↑(n + 1 : ℕ) : 𝕜) ≠ 0)
include hchar

private theorem system : TaylorSystem (fun i => D i) w (fun n => coeff D w n) where
  cancel n _ _ e := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜, ← Nat.cast_smul_eq_nsmul 𝕜] at e
    exact smul_right_injective A (hchar n) e
  add n := map_add _
  first _ := rfl
  step n f := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜, coeff_succ, smul_inv_smul₀ (hchar n)]

theorem coeff_mul
    (hD : ∀ i f g, D i (f * g) = D i f * g + f * D i g)
    (n : ℕ) (f g : A) :
    coeff D w n (f * g) =
      ∑ p ∈ Finset.antidiagonal n, coeff D w p.1 f * coeff D w p.2 g :=
  (system D w hchar).mul hD n f g

end Algebra

/-- Smallness condition. -/
structure Small (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  lt : r < 1
  bound : ∀ i, ‖w i‖ * ‖D i‖ ≤ r
  norm_nat : ∀ n : ℕ, ‖(↑(n + 1 : ℕ) : 𝕜)‖ = 1

namespace Small

variable {D w} {r : ℝ} (h : Small D w r)

omit [Fintype ι] in
include h in
private theorem char (n : ℕ) : (↑(n + 1 : ℕ) : 𝕜) ≠ 0 := by
  rw [← norm_pos_iff, h.norm_nat]; exact one_pos

variable [IsUltrametricDist A]

include h

private theorem succ_bound (f : A) (n : ℕ) {B : ℝ}
    (hn : 0 ≤ B) (hb : ∀ i, ‖w i‖ * ‖coeff D w n (D i f)‖ ≤ B) :
    ‖coeff D w (n + 1) f‖ ≤ B := by
  rw [coeff_succ, norm_smul, norm_inv, h.norm_nat, inv_one, one_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn fun i _ =>
    (norm_mul_le ..).trans (hb i)

omit [Fintype ι] [IsUltrametricDist A] in
private theorem step_cost (i : ι) (f : A) : ‖w i‖ * ‖D i f‖ ≤ r * ‖f‖ :=
  (mul_le_mul_of_nonneg_left ((D i).le_opNorm f) (norm_nonneg _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h.bound i) (norm_nonneg _))

theorem norm_coeff_apply (n : ℕ) (f : A) :
    ‖coeff D w n f‖ ≤ r ^ n * ‖f‖ := by
  have hr := h.nonneg
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    refine h.succ_bound f n (by positivity) fun i => ?_
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.step_cost i f) (pow_nonneg hr n)

theorem norm_coeff (n : ℕ) : ‖coeff D w n‖ ≤ r ^ n :=
  (coeff D w n).opNorm_le_bound (pow_nonneg h.nonneg n) (h.norm_coeff_apply n)

variable [CompleteSpace A]

theorem sum_pull : HasSum (coeff D w) (pull D w) :=
  ((summable_geometric_of_lt_one h.nonneg h.lt).of_norm_bounded h.norm_coeff).hasSum

theorem sum_apply (f : A) : HasSum (fun n => coeff D w n f) (pull D w f) :=
  (ContinuousLinearMap.apply 𝕜 A f).hasSum h.sum_pull

theorem sum_tail (f : A) : HasSum (fun n => coeff D w (n + 1) f) (pull D w f - f) :=
  hasSum_tail_nat (h.sum_apply f)

theorem norm_sub_le {B : ℝ} (f : A) (hn : 0 ≤ B) (hb : ∀ i, ‖w i‖ * ‖D i f‖ ≤ B) :
    ‖pull D w f - f‖ ≤ B := by
  rw [← (h.sum_tail f).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => h.succ_bound f n hn fun i => ?_
  apply le_trans _ (hb i)
  gcongr
  exact (h.norm_coeff_apply ..).trans (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ h.nonneg h.lt.le))

theorem norm_sub (f : A) : ‖pull D w f - f‖ ≤ r * ‖f‖ :=
  h.norm_sub_le _ (mul_nonneg h.nonneg (norm_nonneg _)) (fun i => h.step_cost i f)

theorem norm_one_sub : ‖1 - pull D w‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ h.nonneg
  intro f
  rw [sub_apply, norm_sub_rev]
  exact h.norm_sub _

theorem norm_pull (f : A) : ‖pull D w f‖ = ‖f‖ := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  have lt : ‖pull D w f - f‖ < ‖f‖ :=
    (h.norm_sub f).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hf) h.lt)
  have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne
  rwa [sub_add_cancel, max_eq_right lt.le] at hmax

theorem sum_undo : HasSum (fun n : ℕ => (1 - pull D w) ^ n) (undo D w) :=
  (summable_geometric_of_norm_lt_one (h.norm_one_sub.trans_lt h.lt)).hasSum

theorem sum_undo_apply (f : A) : HasSum (fun n : ℕ => ((1 - pull D w) ^ n) f) (undo D w f) :=
  (ContinuousLinearMap.apply 𝕜 A f).hasSum h.sum_undo

theorem pull_undo (f : A) : pull D w (undo D w f) = f := by
  have hgeo := h.sum_undo.summable.one_sub_mul_tsum_pow
  rw [sub_sub_cancel] at hgeo
  exact congrArg (fun L : A →L[𝕜] A => L f) hgeo

theorem undo_pull (f : A) : undo D w (pull D w f) = f := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← h.norm_pull, map_sub, h.pull_undo, sub_self, norm_zero]

theorem norm_undo (f : A) : ‖undo D w f‖ = ‖f‖ := by
  rw [← h.norm_pull, h.pull_undo]

theorem norm_undo_sub (f : A) : ‖undo D w f - f‖ = ‖pull D w f - f‖ := by
  rw [← h.norm_pull, map_sub, h.pull_undo, norm_sub_rev]

theorem pull_mul
    (hD : ∀ i f g, D i (f * g) = D i f * g + f * D i g) (f g : A) :
    pull D w (f * g) = pull D w f * pull D w g :=
  (h.sum_apply _).unique <|
    (system D w h.char).hasSum_mul hD (h.sum_apply f) (h.sum_apply g)

theorem deriv_pull
    (hD : ∀ i j f, D i (D j f) = D j (D i f)) (d : A →L[𝕜] A)
    (hd : ∀ f g, d (f * g) = d f * g + f * d g)
    (comm : ∀ i f, d (D i f) = D i (d f)) (f : A) :
    d (pull D w f) = pull D w (d f) + ∑ i, d (w i) * pull D w (D i f) :=
  (system D w h.char).chain hD d.toLinearMap.toAddMonoidHom hd comm d.continuous
    (h.sum_apply _) (h.sum_apply _) (fun _ => h.sum_apply _)

variable [StarRing 𝕜] [StarRing A] [StarModule 𝕜 A] [ContinuousStar A]

theorem star_pull (hD : ∀ i f, D i (star f) = star (D i f))
    (hw : ∀ i, star (w i) = w i) (f : A) :
    star (pull D w f) = pull D w (star f) := by
  rw [← (h.sum_apply f).star.tsum_eq, ← (h.sum_apply (star f)).tsum_eq]
  refine tsum_congr fun n => ?_
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [coeff_succ, star_smul, star_inv₀, star_natCast, star_sum, star_mul, hw, ih, hD]
    simp only [mul_comm]

theorem star_undo (hD : ∀ i f, D i (star f) = star (D i f))
    (hw : ∀ i, star (w i) = w i) (f : A) :
    star (undo D w f) = undo D w (star f) := by
  rw [← h.undo_pull (star (undo D w f)), ← h.star_pull hD hw, h.pull_undo]

end Small
end TaylorSubstitution

end

end OAI.Analysis.AsymptoticField
