module

public import OAI.NumberTheory.Beal.PowerPrice.Trial
public import OAI.NumberTheory.Beal.PowerPrice.Penalty

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Real Finset
open scoped BigOperators RealInnerProductSpace

private lemma sign_energy {ν ι : Type} [Fintype ι] [Fintype (ν → Bool)]
    (v : ι → ν) (hv : Function.Injective v) (z : ι → ℂ) :
    (𝔼 d : ν → Bool, ‖∑ i, if d (v i) then -z i else z i‖ ^ 2) = ∑ i, ‖z i‖ ^ 2 := by
  classical
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [← Fintype.expect_const (ι := ν → Bool) ⟪z i, z i⟫]
    refine expect_congr rfl fun d _ => ?_
    split
    · rw [inner_neg_left, inner_neg_right, neg_neg]
    · rfl
  · intro j _ h
    rw [← neg_eq_self, ← expect_neg_distrib]
    let e : (ν → Bool) ≃ (ν → Bool) := Equiv.piCongrRight fun a =>
      if v i = a then ⟨not, not, Bool.not_not, Bool.not_not⟩ else Equiv.refl _
    apply Fintype.expect_equiv e
    intro d
    rw [← inner_neg_left]
    congr 1
    · cases hd : d (v i) <;> simp [e, hd]
    · simp [e, hv.ne h.symm]
  · simp

open Gauss

variable {K A X S : Type} {ι : S → Type} [Field K] [Field A]

@[expose] public def Rig.RMS [∀ s, Fintype (ι s)] [NumberField K] [Fintype X]
    (R : Rig A X ι) (e : K →+* A) (ρ : (K →+* ℂ) → ∀ s, ι s → ℝ) : Prop :=
  ∃ B : (K →+* ℂ) → S → ℝ,
    (∀ (σ : A →+* ℂ) s, ∑ i, exp (2 * ρ (σ.comp e) s i) *
      (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B (σ.comp e) s) ∧
    (∀ s, 𝔼 σ, B σ s ≤ 1)

/-- Weights of the marker variables in the initial trial. -/
@[expose] public def charges (m : S → ℝ) (α b ε : ℝ) (s : S) (k : ℕ) :=
  ε * pen (m s * exp (-2*α)) b k

@[simp] public lemma charges_zero (m : S → ℝ) (α b ε : ℝ) (s : S) :
    charges m α b ε s 0 = 0 := by simp [charges]

private def signed (z : Var X ι → ℂ) (d : Var X ι → Bool) (j : Var X ι) :=
  if d j then -z j else z j

private def radius (ρ : ∀ s, ι s → ℝ) (m : S → ℝ) (α b : ℝ) : Var X ι → ℝ :=
  extend X (fun s i => α + ρ s i) (charges m α b (-b))

variable [∀ s, Fintype (ι s)] (R : Rig A X ι)

section Single

variable (σ : A →+* ℂ) {ρ : ∀ s, ι s → ℝ} {m : S → ℝ} {α b : ℝ}
  {z : Var X ι → ℂ} (hz : ∀ j, ‖z j‖ = exp (radius ρ m α b j))
include hz

private lemma entry [Fintype S] [Finite X] [Nonempty X] (d : Var X ι → Bool) (x : X)
    (s : S) (k : Fin (Nat.card X)) (hb : 0 < b) (hm : 0 < m s) :
    ‖MvPolynomial.eval₂Hom σ (signed z d) (R.trial.coeff s k x)‖ ≤
      exp (b * (m s * exp (-2*α)) / 2 * ‖R.signal σ (sig (signed z d)) s x‖ ^ 2) := by
  have h : ‖mark (signed z d) s k‖ =
      exp (-b * pen (m s * exp (-2*α)) b k.val) := by
    unfold mark
    split
    · rename_i h
      rw [norm_one, h, pen_zero, mul_zero, exp_zero]
    unfold signed
    split
    · rw [norm_neg]; exact hz _
    · exact hz _
  rw [R.trial_eval, norm_mul, norm_pow, h]
  exact pow_le (by positivity) hb _ (norm_nonneg _)

variable [Fintype (Var X ι → Bool)]

private lemma energy (x : X) (s : S) :
    (𝔼 d, ‖R.signal σ (sig (signed z d)) s x‖ ^ 2) =
      exp (2 * α) * ∑ i, exp (2 * ρ s i) * ‖σ (R.coeff s i x)‖ ^ 2 := by
  simp only [Rig.signal, sig, signed, ite_mul, neg_mul]
  rw [sign_energy, mul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [norm_mul, mul_pow, hz,
      show radius (X:=X) ρ m α b _ = α + ρ s i from rfl]
    simp only [sq, two_mul, exp_add]; ac_rfl
  · intro i j h
    simpa using h

private lemma average [Fintype X] (s : S) {B : ℝ} (hb : 0 < b) (hm : 0 < m s)
    (h : ∑ i, exp (2 * ρ s i) * (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B) :
    (𝔼 d, 𝔼 x, b * (m s * exp (-2*α)) / 2 * ‖R.signal σ (sig (signed z d)) s x‖ ^ 2)
      ≤ b * (m s / 2 * B) := by
  rw [expect_comm]
  simp_rw [← mul_expect, energy R σ hz, ← mul_expect, expect_sum_comm, ← mul_expect]
  rw [neg_mul, exp_neg]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) hb.le)
  field_simp

end Single

/-- Weights in the initial rig. -/
@[expose] public def wt (Q : ∀ s, ι s → ℝ) (b : ℝ) (s : S) (i : ι s) :=
  Q s i / b

/-- How the weight numerators shift with the torus radii. -/
@[expose] public def shift (Q : ∀ s, ι s → ℝ) (κ α : ℝ) (ρ : ∀ s, ι s → ℝ)
    (s : S) (i : ι s) :=
  Q s i + κ * (α + ρ s i)

/-- Construct admissible torus bounds for the cancellation product formula step. -/
public lemma arch_exists [NumberField K] [Fintype S] [Fintype X] [Nonempty X]
    [Fintype (Var X ι → Bool)]
    {e : K →+* A} (Q : ∀ s, ι s → ℝ) (α : ℝ) {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ}
    (hR : R.RMS e ρ) {m : S → ℝ} (hm : ∀ s, 0 < m s)
    {κ b q : ℝ} (hk : 0 < κ) (hb : 0 < b) (hq : 0 ≤ q) :
    ∃ M : (K →+* ℂ) → ℝ, (𝔼 σ, M σ ≤ b * ∑ s, m s / 2) ∧
      R.trial.Arch e (fun σ j =>
        let w := extend X (wt Q b) (charges m α b (κ/(1+q))) j
        (extend X (wt (shift Q κ α (ρ σ)) b) 0 j - w +
          q * (extend X (wt Q b) 0 j - w)) / (κ/b)) M id := by
  obtain ⟨B,hB,hmean⟩ := hR
  refine ⟨fun σ => ∑ s, b * (m s / 2 * B σ s), ?_, ?_⟩
  · rw [expect_sum_comm, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_expect, ← mul_expect]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (div_nonneg (hm s).le (by norm_num)) (hmean s)) hb.le
  intro σ z hz'
  have hz (j) : ‖z j‖ = exp (radius (ρ (σ.comp e)) m α b j) := by
    rw [hz']
    congr 1
    cases j <;>
      simp only [radius, extend, wt, shift, charges, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, sub_self, mul_zero, add_zero] <;>
      field_simp <;> ring
  refine ⟨fun d x => ∑ s, b * (m s * exp (-2*α)) / 2 *
    ‖R.signal σ (sig (signed z d)) s x‖ ^ 2, ?_, ?_⟩
  · intro d x k
    rw [exp_sum]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun s _ => entry R σ hz d x s (k s) hb (hm s))
  · simp_rw [expect_sum_comm]
    exact sum_le_sum fun s _ => average R σ hz s hb (hm s) (hB σ s)

end OAI.NumberTheory.Beal.PowerPrice
