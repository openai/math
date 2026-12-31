module

public import OAI.Analysis.Langlands.Age.Tuned
public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
import OAI.Analysis.Langlands.Age.Tuned.TunedTrig
import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.MatLie.Banach
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Displacement estimates for tuned functions -/

public section
noncomputable section

namespace OAI.Analysis.Langlands.Age.Tuned

open GroupTheory.Langlands NumberTheory.Langlands

open LieAlg
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]


private lemma lip_poly (X : UDual G) (A : X.Mat) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g h (x : LieAlg G), ‖x‖ ≤ 1 →
      dist (X.poly A (g * exp x * h)) (X.poly A (g*h)) ≤ C * ‖x‖ := by
  let f (z : X.Mat × X.Mat × LieAlg G) :=
    (X.dim : ℂ) * (A * (z.1 * X.ρ (exp z.2.2) * z.2.1)).trace
  have df : ContDiff ℝ ⊤ f := by
    have e : ContDiff ℝ ⊤ (fun x => X.ρ (exp x)) := by
      simp only [UDual.ρ, URep.ρ_exp]
      exact MatLie.contDiff_exp.comp
        X.urep.diff.toLinearMap.toContinuousLinearMap.contDiff
    exact contDiff_const.mul <|
      (Matrix.traceLinearMap (Fin X.urep.dim) ℝ ℂ).toContinuousLinearMap.contDiff.comp
        ((contDiff_const (c := A)).mul ((contDiff_fst.mul (e.comp contDiff_snd.snd)).mul contDiff_snd.fst))
  have ci : IsCompact (Set.range X.ρ) := isCompact_range X.urep.continuous_ρ
  obtain ⟨R,hR⟩ := (ci.prod (ci.prod (isCompact_closedBall (0 : LieAlg G) 1))).isBounded.subset_closedBall 0
  obtain ⟨K,hK⟩ := df.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
    (isCompact_closedBall 0 R)
  refine ⟨K, K.coe_nonneg, fun g h x hx => ?_⟩

  have m (x : LieAlg G) (hx : ‖x‖ ≤ 1) :
      (X.ρ g, X.ρ h, x) ∈ Metric.closedBall 0 R :=
    hR ⟨⟨_,rfl⟩,⟨_,rfl⟩,by simpa⟩
  simpa [f, UDual.poly_apply, Prod.dist_eq] using hK.dist_le_mul _ (m x hx) _ (m 0 (by simp))

private lemma lip_trig (f : C(G,ℂ)) (hf : f ∈ trig G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g h (x : LieAlg G), ‖x‖ ≤ 1 →
      dist (f (g * exp x * h)) (f (g*h)) ≤ C * ‖x‖ := by
  refine trig_induction (p := fun f : C(G,ℂ) => ∃ C : ℝ, 0 ≤ C ∧ ∀ g h (x : LieAlg G), ‖x‖ ≤ 1 →
      dist (f (g * exp x * h)) (f (g*h)) ≤ C * ‖x‖) lip_poly ⟨0, le_rfl, by simp⟩ ?_ hf
  · intro _ _ _ _ ih ih'
    obtain ⟨C,hC,f⟩ := ih
    obtain ⟨D,hD,g⟩ := ih'
    refine ⟨C+D,add_nonneg hC hD, fun a b x hx => ?_⟩
    rw [add_mul]
    exact (dist_add_add_le ..).trans <| add_le_add (f _ _ _ hx) (g _ _ _ hx)

lemma exp_bound {f : G → ℂ} (hf : Tuned f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g h (x : LieAlg G),
      dist (f (g * exp x * h)) (f (g*h)) ≤ C * ‖x‖ := by
  borelize G
  let f₀ : C(G,ℂ) := ⟨f,hf.continuous⟩
  obtain ⟨C,hC,h⟩ := lip_trig f₀ (hf.mem_trig _)
  refine ⟨max C (2*‖f₀‖),hC.trans (le_max_left ..),fun a b x => ?_⟩
  rcases le_total ‖x‖ 1 with hx|hx
  · exact (h a b x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · refine (dist_le_norm_add_norm ..).trans ((add_le_add (f₀.norm_coe_le_norm _) (f₀.norm_coe_le_norm _)).trans ?_)
    rw [← two_mul]
    exact le_mul_of_one_le_right (by positivity) hx |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))


lemma exp_bound_real {f : G → ℝ} (hf : Tuned f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g h (x : LieAlg G),
      dist (f (g * exp x * h)) (f (g*h)) ≤ C * ‖x‖ := by
  simpa only [Complex.isometry_ofReal.dist_eq] using hf.ofReal.exp_bound

lemma param_bound {f : G → ℝ} (hf : Tuned f) (P : Multiplicative ℝ →ₜ* G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g h (t : ℝ),
      dist (f (g * P (.ofAdd t) * h)) (f (g*h)) ≤ C * |t| := by
  obtain ⟨C,hC,h⟩ := hf.exp_bound_real
  obtain ⟨x,hx⟩ := exists_exp_smul P
  refine ⟨C*‖x‖, by positivity, fun a b t => ?_⟩
  rw [hx]
  simpa [norm_smul, mul_assoc, mul_comm ‖x‖] using h a b (t • x)

end OAI.Analysis.Langlands.Age.Tuned
