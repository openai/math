module

import Mathlib.Analysis.SpecificLimits.Normed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Reverse

/-!
# Continuous maps out of the branch ring
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open Brand PowerSeries WithPiTopology

variable {p : Nat.Primes}

/-- Continuity and X determine the specialization. -/
lemma power_ext {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f g : Λ p →+* R}
    (hf : Continuous f) (hg : Continuous g) (e : f X = g X)
    (x : Λ p) : f x = g x := by
  rw [lambda_ext hf hg e]

namespace Till

section
variable (p) (R : Type*) [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]

private def ball : Subring R where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  neg_mem' {x} hx := by simpa using hx
  mul_mem' hx hy := (norm_mul_le _ _).trans (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hx) hy)

private lemma complete [CompleteSpace R] : CompleteSpace (ball R) :=
  (isClosed_le continuous_norm continuous_const).completeSpace_coe


private lemma linear : IsLinearTopology (ball R) (ball R) := by
  refine ⟨⟨fun s => ⟨fun h => ?_, fun ⟨_, h, u⟩ => Filter.mem_of_superset h u⟩⟩⟩
  obtain ⟨ε,he,t⟩ := Metric.mem_nhds_iff.mp h
  let I : Ideal (ball R) := {
    carrier := {x | ‖(x:R)‖ < ε}
    zero_mem' := by simpa
    add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
    smul_mem' r _ hx := ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) r.2)).trans_lt hx
  }
  have e : (I : Set (ball R)) = Metric.ball 0 ε :=
    Set.ext fun x => by rw [Metric.mem_ball, dist_zero_right]; rfl
  exact ⟨I,e ▸ Metric.ball_mem_nhds _ he,e ▸ t⟩

variable {R} [CompleteSpace R] [NormedAlgebra ℚ_[p] R]

private lemma eval_exists {w : R} (h : ‖w‖ < 1) :
    ∃ f : Λ p →+* R,
      Continuous f ∧ f X = w ∧ (∀ a, f (C a) = algebraMap ℚ_[p] R (a : ℚ_[p])) ∧
      ∀ x, ‖f x‖ ≤ 1 := by
  let c := ((algebraMap ℚ_[p] R).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict (ball R)
    (fun a => show ‖algebraMap ℚ_[p] R (a : ℚ_[p])‖ ≤ 1 from by
      rw [norm_algebraMap']; exact a.2)

  have cc : Continuous c :=
    ((continuous_algebraMap ℚ_[p] R).comp continuous_subtype_val).subtype_mk _
  have := linear R
  have := complete R
  let y : ball R := ⟨w,h.le⟩
  have hy : HasEval y := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
  refine ⟨(ball R).subtype.comp (eval₂Hom cc hy), ?_, ?_, ?_, fun x => (eval₂Hom cc hy x).2⟩
  · rw [RingHom.coe_comp,coe_eval₂Hom]
    exact continuous_subtype_val.comp (continuous_eval₂ cc hy)
  · rw [RingHom.comp_apply,coe_eval₂Hom,eval₂_X]; rfl
  · intro a; rw [RingHom.comp_apply,coe_eval₂Hom,eval₂_C]; rfl


def tune (n : ℤ) {w : R} (h : ‖w‖ < 1) : Λ p →+* R :=
  (eval_exists p (shift_lt p n h)).choose

variable (n : ℤ) {w : R} (h : ‖w‖ < 1)

lemma continuous_tune : Continuous (tune p n h) :=
  (eval_exists p (shift_lt p n h)).choose_spec.1

lemma tune_X : tune p n h X = shift p n w :=
  (eval_exists p (shift_lt p n h)).choose_spec.2.1

lemma tune_C (a) : tune p n h (C a) = algebraMap ℚ_[p] R (a : ℚ_[p]) :=
  (eval_exists p (shift_lt p n h)).choose_spec.2.2.1 a

lemma tune_le (x) : ‖tune p n h x‖ ≤ 1 :=
  (eval_exists p (shift_lt p n h)).choose_spec.2.2.2 x

lemma tune_small (x) (h0 : PadicInt.toZMod (constantCoeff x) = 0) :
    ‖tune p n h x‖ ≤ max (tiny p) ‖w‖ := by
  obtain ⟨y,e⟩ : X ∣ x - C (constantCoeff x) :=
    X_dvd_iff.mpr (by simp)
  conv_lhs => rw [sub_eq_iff_eq_add.mp e, map_add, map_mul,tune_X,tune_C]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (tune_le ..))).trans
      (shift_le ..)) (le_max_of_le_left ?_))
  obtain ⟨z,t⟩ : (p : ℤ_[p]) ∣ constantCoeff x := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h0
    exact h0
  rw [norm_algebraMap', t]
  push_cast
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) z.2


lemma tune_ev (x) : tune p n (w := (0 : ℚ_[p])) (by simp) x = ev p n x :=
  power_ext (continuous_tune ..) (continuous_ev ..)
    (by rw [tune_X,ev_X]; simp [shift]) x

end
end Till
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
