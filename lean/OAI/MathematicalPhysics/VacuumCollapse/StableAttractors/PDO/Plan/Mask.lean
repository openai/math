module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierOffset
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl.CV -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.FlatRules

-- internal

/-!
# Masking flat modes

Rapid operator norm decay (any Sobolev shift and any power of floor `R`)
with input (resp. output) restricted to Fourier modes at which
the symbol is flat throughout the torus. Conclusions also defeq to `Gauge.Op`.

Use left or right symbols of the operator according as masking inputs or outputs. Each
selected kernel entry is a Fourier coefficient of that symbol evaluated at the corresponding
frequency, where the symbol inherits flatness from the input symbol. Thus an absolute
estimate as in `CV` suffices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan

set_option autoImplicit false

public section
noncomputable section

open Torus
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

variable {P : Plan d} {m : ℝ} {a : ℋ (Symb d)} {A : ℋ (Set (Z d))}

local notation "H" => torR d P.R

-- begin internal

open Impl Gauge HScale

private lemma flat_fiber (ha : P.S m 1 a) {ξ : ℋ (X d)}
    (h : ∀ x : ℋ (X d), P.Flat a (x, ξ)) (p b : ℝ) :
    Fiber P p (P.R ^ b) a ξ := by
  refine ⟨ha.per.mono (fun h => h ξ), fun x => (h x (min b 0 + p)).mono ?_⟩
  apply Dom.of_le
  evt [P.one_le_R] with h
  have hr := zero_lt_one.trans_le h
  have hl := hr.trans_le (P.R_le_L ξ)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _), Real.rpow_add hl]
  refine (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hl.le _)).trans (le_abs_self _)
  exact (Real.rpow_le_rpow_of_nonpos hr (P.R_le_L ξ) (min_le_right ..)).trans
    (Real.rpow_le_rpow_of_exponent_le h (min_le_left ..))

set_option backward.isDefEq.respectTransparency.types false in
private lemma mask_mat (ha : P.S m 1 a) (τ σ s t b : ℝ)
    {K : ℋ (Z d → Z d → ℂ)}
    (h : ∀ i j : ℋ (Z d), Ev (K i j = 0) ∨
      (Ev (kernel τ a i j = K i j) ∧
       ∀ x : ℋ (X d), P.Flat a (x, lat j + σ • lat (i - j)))) :
    ∃ C : ℋ ℝ, P.g.Dom C (P.R ^ b) ∧
      Ev ((H).Op s H t (mv K) C) := by
  have g : ∃ C : ℋ ℝ, P.g.Dom C (P.R ^ b) ∧
      Ev (MatOp (latWt P 0) s (latWt P 0) t K C) := by
    refine conv_bound (Ev.forall_iff.mpr fun _ => P.one_le_L _) (fun i j => ?_)
    rcases h i j with h | ⟨he, h⟩
    · exact Dom.zero.congr (h.mono fun h => h.symm)
    · have hf := flat_fiber (ha.rebase (τ - σ))
        (fun x => ha.rebase_flat _ (h x)) (s - t - toll d) b
      refine (lat_bound (τ := σ) (ξ := 0) (k := i) (l := j)
        (by simpa only [zero_add] using hf) (by ring)).congr ?_
      evt [ha.kernel_rebase τ σ, he] with h e
      rw [lat_zero_eq, h, e]
  obtain ⟨C, hc, hm⟩ := g
  refine ⟨_, hc, ?_⟩
  evt [hm, wtR_eq P] with hm e
  rw [show latWt P 0 = wtR P.R from funext fun i => by rw [latWt, zero_add, e]] at hm
  exact hm.op (fun _ _ => rfl)

-- end internal

/-- Restrict inputs to flat Fourier modes. -/
lemma S.op_indicator (ha : P.S m 1 a)
    (h : ∀ k : ℋ (Z d), Ev (k ∈ A) → ∀ x : ℋ (X d), P.Flat a (x, lat k))
    (τ s t b : ℝ) :
    ∃ C : ℋ ℝ, P.g.Dom C (P.R ^ b) ∧
      Ev ((H).Op s H t (op τ a ∘ A.indicator) C) := /-impl-/ by
  let K : ℋ (Z d → Z d → ℂ) := fun i => A.indicator (kernel τ a i)
  have e : ∀ [Cur], op τ a ∘ A.indicator = mv K := by
    intro
    funext u i
    refine tsum_congr fun j => ?_
    by_cases hj : j ∈ A <;> simp [K, hj]
  simp_rw [e]
  refine mask_mat ha τ 0 _ _ _ (fun i j => ?_)
  by_cases hj : Ev (j ∈ A)
  · exact Or.inr ⟨hj.mono fun h => by simp [K, h], by simpa using h j hj⟩
  · exact Or.inl ((Ev.not_iff.mpr hj).mono fun h => by simp [K, h])

/-- Restrict outputs to flat Fourier modes. -/
lemma S.indicator_op (ha : P.S m 1 a)
    (h : ∀ k : ℋ (Z d), Ev (k ∈ A) → ∀ x : ℋ (X d), P.Flat a (x, lat k))
    (τ s t b : ℝ) :
    ∃ C : ℋ ℝ, P.g.Dom C (P.R ^ b) ∧
      Ev ((H).Op s H t (A.indicator ∘ op τ a) C) := /-impl-/ by
  let K : ℋ (Z d → Z d → ℂ) := A.indicator (kernel τ a)
  have e : ∀ [Cur], A.indicator ∘ op τ a = mv K := by
    intro
    funext u i
    by_cases hi : i ∈ A <;> simp [K, hi, mv, op]
  simp_rw [e]
  refine mask_mat ha τ 1 _ _ _ (fun i j => ?_)
  by_cases hi : Ev (i ∈ A)
  · exact Or.inr ⟨hi.mono fun h => by simp [K, h], by simpa [lat_sub] using h i hi⟩
  · exact Or.inl ((Ev.not_iff.mpr hi).mono fun h => by simp [K, h])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan
