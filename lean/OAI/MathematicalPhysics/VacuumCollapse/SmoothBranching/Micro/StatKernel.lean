module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierSupport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensorDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox

/-!
# Kernels of finite mode operators

We give formulas and bounds for the physical kernels, in particular
their restriction to the (possibly shifted) diagonal. These apply to
covariances, for instance in V.D3.

* `evalTest`: mode-truncated test for point evaluation.
* `Box.physKernel_pair`: kernel as a pairing.
* `Box.physKernel_bound`: from operator norm.
* `Box.analyze_diag_bound`: from Hilbert-Schmidt norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

public section
noncomputable section

open scoped ComplexConjugate Matrix
open Set

variable {n : ℕ} {I J K : Type}

/-! ## Point evaluation -/

section

variable (S : Finset (Λ n)) (x : V n) (i : I)

/-- Mode-truncated point-evaluation test for component i. -/
@[expose] def evalTest : FSeq n I :=
  inj i (projOp ↑S (oscTest x))

theorem evalTest_sum :
    evalTest S x i = ∑ k ∈ S, conj (osc k x) • unit (k, i) := by
  funext p
  rw [evalTest, apply_proj_sum, Finset.sum_apply]
  simp only [mat, inj_unit, Pi.smul_apply, smul_eq_mul, oscTest]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem pair_evalTest (v : FSeq n I) :
    pair (evalTest S x i) v = ∑ k ∈ S, osc k x * v (k, i) := by
  simp only [evalTest_sum, pair_sum_left, pair_smul_left,
    pair_unit_left, starRingEnd_self_apply]

theorem finSupp_evalTest : FinSupp (evalTest S x i) :=
  (FinSupp.proj_of_finite S.finite_toSet (oscTest x)).inj i

theorem ball_evalTest : Ball 1 (evalTest S x i) (Real.sqrt S.card) := by
  let v := projOp ↑S (oscTest x)
  suffices h : Ball 1 v (Real.sqrt S.card) from h.inj i
  have e : ∑ k ∈ S, ((1 : Wt (Λ n)) k * ‖v k‖)^2 = (S.card : ℝ) := by
    have he k (hk : k ∈ S) : ‖v k‖ = 1 := by
      rw [show v k = oscTest x k from projOp_mem _ hk]
      simp [oscTest]
    simp +contextual [he]
  refine Ball.sqrt_energy ?_
  rw [← e]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  simp [show v k = 0 from projOp_notMem _ hk]

end

variable {S T : Finset (Λ n)}

theorem Supported.vsynth_eq_pair {v : FSeq n I} (h : Supported (↑S ×ˢ univ) v)
    (x : V n) (i : I) :
    vsynth v x i = pair (evalTest S x i) v := by
  have hs (k) (hk : k ∉ S) : pr i v k = 0 := h (k, i) (fun e => hk e.1)
  rw [vsynth_apply, synth_sum S hs, pair_evalTest]
  rfl

theorem InSupp.apply_evalTest {A : Op (Λ n × I) J} (h : InSupp (↑S ×ˢ univ) A)
    (x : V n) (i : I) :
    A (inj i (oscTest x)) = A (evalTest S x i) := by
  refine h.read ?_
  intro p hp
  rw [evalTest, inj_apply, inj_apply, projOp_mem _ hp.1]

theorem OutSupp.adj_evalTest {A : Op J (Λ n × I)} (h : OutSupp (↑S ×ˢ univ) A)
    (x : V n) (i : I) (j : J) :
    adj A (evalTest S x i) j = conj (vsynth (A (unit j)) x i) := by
  rw [(h.write _).vsynth_eq_pair, conj_pair, adj_apply]

/-! ## Kernel formulas -/

theorem physKernel_eval (A : FOp n I J) (x y : V n) (j : J) (i : I) :
    physKernel A x y j i = vsynth (A (inj i (oscTest y))) x j := rfl

/-- Linear version. -/
@[expose] def physKernelL (x y : V n) : FOp n I J →ₗ[ℂ] Matrix J I ℂ where
  toFun A := physKernel A x y
  map_add' A B := by
    ext j i
    simp only [Matrix.add_apply, physKernel_eval, LinearMap.add_apply, map_add, Pi.add_apply]
  map_smul' z A := by
    ext j i
    simp only [Matrix.smul_apply, physKernel_eval, LinearMap.smul_apply, map_smul, Pi.smul_apply,
      RingHom.id_apply]

theorem physKernelL_apply (A : FOp n I J) (x y : V n) :
    physKernelL x y A = physKernel A x y := rfl

section

variable {A : FOp n I J}

theorem InSupp.physKernel_col (h : InSupp (↑S ×ˢ univ) A)
    (x y : V n) (j : J) (i : I) :
    physKernel A x y j i =
      ∑ q ∈ S, conj (osc q y) * vsynth (A (unit (q, i))) x j := by
  rw [physKernel_eval, h.apply_evalTest, evalTest_sum]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

namespace Box

variable (h : Box (↑S ×ˢ univ) (↑T ×ˢ univ) A)
include h

theorem physKernel_pair (x y : V n) (j : J) (i : I) :
    physKernel A x y j i = pair (evalTest T x j) (A (evalTest S y i)) := by
  rw [physKernel_eval, h.inp.apply_evalTest, (h.out.write _).vsynth_eq_pair]

theorem physKernel_sum (x y : V n) (j : J) (i : I) :
    physKernel A x y j i =
      ∑ p ∈ T, ∑ q ∈ S, osc p x * conj (osc q y) * mat A (p, j) (q, i) := by
  rw [h.physKernel_pair, pair_evalTest, evalTest_sum]
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← mul_assoc, mat]

theorem physKernel_adj (x y : V n) :
    physKernel (adj A) y x = (physKernel A x y)ᴴ := by
  ext i j
  rw [h.adjoint.physKernel_pair, Matrix.conjTranspose_apply, h.physKernel_pair,
    (finSupp_evalTest ..).pair_adj, ← conj_pair]
  rfl

theorem physKernel_bound {r : ℝ} (hr : Bd 1 1 A r) (x y : V n) (j : J) (i : I) :
    ‖physKernel A x y j i‖ ≤ (Real.sqrt S.card * Real.sqrt T.card) * r := by
  rw [h.physKernel_pair]
  refine ((ball_evalTest ..).pair_le_one (hr.ap (ball_evalTest ..))).trans_eq ?_
  ring

theorem diag_sum (x z : V n) (j : J) (i : I) :
    physKernel A x (x+z) j i =
      ∑ q ∈ S, ∑ p ∈ T, osc (p-q) x * (conj (osc q z) * mat A (p, j) (q, i)) := by
  rw [h.physKernel_sum, Finset.sum_comm]
  simp only [osc_at_add, map_mul, conj_osc, sub_eq_add_neg, osc_add, mul_assoc]

theorem analyze_diag (z : V n) (j : J) (i : I) (k : Λ n) :
    analyze (fun x => physKernel A x (x+z) j i) k =
      ∑ q ∈ S, conj (osc q z) * mat A (k+q, j) (q, i) := by
  have e : (fun x => physKernel A x (x+z) j i) =
      ∑ q ∈ S, ∑ p ∈ T, (conj (osc q z) * mat A (p, j) (q, i)) • osc (p-q) := by
    funext x
    simp only [h.diag_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [e]
  simp only [map_sum, map_smul, analyze_osc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (k+q)]
  · rw [add_sub_cancel_right, unit_self, mul_one]
  · intro p _ hp
    rw [unit_of_ne (fun he => hp (sub_eq_iff_eq_add.mp he.symm)), mul_zero]
  · intro hk
    rw [h.out.mat_eq_zero (show (k+q, j) ∉ _ from fun he => hk he.1), mul_zero, zero_mul]

theorem analyze_diag_bound {r : ℝ} (hr : Ball 1 (vecOp A) r)
    (z : V n) (j : J) (i : I) :
    Ball 1 (analyze (fun x => physKernel A x (x+z) j i)) (Real.sqrt S.card * r) := by
  let f : Λ n × Λ n → (Λ n × J) × (Λ n × I) := fun (k, q) => ((k+q, j), (q, i))
  have hf : Function.Injective f := by
    rintro ⟨k, q⟩ ⟨k', q'⟩ e
    simp only [f, Prod.mk.injEq] at e
    rcases e with ⟨⟨h, -⟩, rfl, -⟩
    rw [add_right_cancel h]
  have hb : Ball 1 (fun (k, q) => mat A (k+q, j) (q, i)) r :=
    hr.reindex hf
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hr.nonneg, fun D => ?_⟩
  have bd := hb.bound (D ×ˢ S)
  rw [Finset.sum_product] at bd
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bd (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [h.analyze_diag]
  simp
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
    (fun q => ‖mat A (k+q, j) (q, i)‖)

end Box

end

/-- Kernel of a product with an adjoint, as a correlation of columns. -/
theorem OutSupp.physKernel_comp_adj [Fintype K]
    {U : Op K (Λ n × J)} {V' : Op K (Λ n × I)}
    (hV : OutSupp (↑S ×ˢ univ) V')
    (x y : V n) (j : J) (i : I) :
    physKernel (U ∘ₗ adj V') x y j i =
      ∑ s, vsynth (U (unit s)) x j * conj (vsynth (V' (unit s)) y i) := by
  rw [physKernel_eval, LinearMap.comp_apply, hV.adjoint.apply_evalTest]
  have e : adj V' (evalTest S y i) =
      ∑ s, conj (vsynth (V' (unit s)) y i) • unit s := by
    funext s
    rw [hV.adj_evalTest, Finset.sum_apply, Fintype.sum_eq_single s]
    · rw [Pi.smul_apply, unit_self, smul_eq_mul, mul_one]
    · intro s' h
      rw [Pi.smul_apply, unit_of_ne h.symm, smul_zero]
  rw [e]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-! ## Regularity -/

theorem physKernel_tper_left (A : FOp n I J) (y : V n) :
    TPer (fun x => physKernel A x y) := by
  intro x k
  dsimp only
  ext j i
  rw [physKernel_eval, physKernel_eval, tper_vsynth _ x k]

theorem physKernel_tper_right (A : FOp n I J) (x : V n) :
    TPer (physKernel A x) := by
  intro y k
  have h : oscTest (y + grid k) = oscTest y :=
    funext fun p => congrArg _ (tper_osc p y k)
  ext j i
  rw [physKernel_eval, physKernel_eval, h]

theorem physKernel_tper_diag (A : FOp n I J) :
    TPer (fun x => physKernel A x x) := by
  intro x k
  dsimp only
  rw [physKernel_tper_right _ _ x k]
  exact physKernel_tper_left _ _ x k

open scoped ContDiff in
theorem Box.contDiff_physKernel {A : FOp n I J}
    (h : Box (↑S ×ˢ univ) (↑T ×ˢ univ) A) (j : J) (i : I) {m : ℕ∞ω} :
    ContDiff ℝ m (fun z : V n × V n => physKernel A z.1 z.2 j i) := by
  simp only [h.physKernel_sum, conj_osc]
  exact ContDiff.sum fun p _ => ContDiff.sum fun q _ =>
    (((contDiff_osc p).comp contDiff_fst).mul ((contDiff_osc (-q)).comp contDiff_snd)).mul
      contDiff_const

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
