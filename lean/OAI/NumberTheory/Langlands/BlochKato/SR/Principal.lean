module

public import OAI.Probability.Langlands.CovarianceProducts
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order


/-!
# Principal precision comparison

A deterministic lemma for sr-translation §31. We avoid hot geodesic formulas here:
use only the midpoint and extend it by doublings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open Filter
open scoped Topology

open _root_.Matrix Cov
open scoped ComplexOrder

variable {i k : Type} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma large (A : Matrix i i ℂ) (h : A.IsHermitian) :
    ∃ d : ℝ, 0 < d ∧ (d • (1 : Matrix i i ℂ) - A).PosDef := by
  refine ⟨1+‖A‖, by positivity, ?_⟩
  rw [add_smul, one_smul, add_sub_assoc]
  apply PosDef.one.add_posSemidef
  let : CStarAlgebra (Matrix i i ℂ) := { }
  have he := IsSelfAdjoint.le_algebraMap_norm_self (a := A) h
  rw [Algebra.algebraMap_eq_smul_one] at he
  exact he

private lemma bulk {M : Matrix (i ⊕ k) (i ⊕ k) ℂ}
    (hm : M.IsHermitian) (hp : M.toBlocks₁₁.PosDef) :
    ∃ d : ℝ, 0 < d ∧
      (M + fromBlocks 0 0 0 (d • (1 : Matrix k k ℂ))).PosSemidef := by
  let B := M.toBlocks₁₂
  let P := M.toBlocks₁₁
  obtain ⟨d, hd, dpos⟩ := large ((Bᴴ * P⁻¹ * B) - M.toBlocks₂₂)
    ((isHermitian_conjTranspose_mul_mul _ hp.1.inv).sub (hm.submatrix Sum.inr))
  refine ⟨d,hd,?_⟩
  let := hp.isUnit.invertible
  have eq : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
    ext x y
    exact (congrArg (fun N : Matrix (i ⊕ k) (i ⊕ k) ℂ => N (.inr x) (.inl y)) hm.eq).symm
  rw [←fromBlocks_toBlocks M, eq, fromBlocks_add, add_zero, add_zero, add_zero,
      PosDef.fromBlocks₁₁ _ _ hp]
  rw [add_comm M.toBlocks₂₂, ← sub_sub_eq_add_sub]
  exact dpos.posSemidef

private def scalePt (d : ℝ) (hd : 0 < d) : Point i :=
  ⟨_,PosDef.one.smul hd⟩

private lemma low {f : Point (i ⊕ k) → ℝ}
    (dec : ∀ P Q, (P.val - Q.val).PosSemidef → f P ≤ f Q)
    (base : ∀ (d) (hd : 0 < d), ∃ c, ∀ (e) (he : 0 < e),
      c ≤ f ((scalePt d hd).prod (scalePt e he)))
    {B : Matrix i i ℂ} (hb : B.IsHermitian) :
    ∃ c, ∀ R, R.val.toBlocks₁₁ = B → c ≤ f R := by
  obtain ⟨d, hd, dpos⟩ := large B hb
  obtain ⟨c, hc⟩ := base d hd
  refine ⟨c,fun R heq => ?_⟩
  let C : Matrix (i ⊕ k) (i ⊕ k) ℂ :=
    fromBlocks (scalePt d hd).val 0 0 0
  have hC : C.IsHermitian :=
    (scalePt d hd).posDef.1.fromBlocks conjTranspose_zero isHermitian_zero
  obtain ⟨e, he, epos⟩ := bulk (hC.sub R.posDef.1) (by rw [← heq] at dpos; exact dpos)
  apply (hc e he).trans (dec _ _ ?_)
  unfold C at epos
  rw [sub_add_eq_add_sub, fromBlocks_add, add_zero, add_zero, zero_add, zero_add] at epos
  exact epos

private lemma fiber {f : Point (i ⊕ k) → ℝ}
    (half : ∀ P Q, f P + f Q ≤ 2 * f (mid P Q))
    (lo : ∀ P : Point (i ⊕ k), ∃ c, ∀ Q : Point (i ⊕ k),
      Q.val.toBlocks₁₁ = P.val.toBlocks₁₁ → c ≤ f Q)
    (P Q : Point (i ⊕ k)) (e : ∀ x y, Q.val (.inl x) y = P.val (.inl x) y) :
    f P ≤ f Q := by
  let S := { a | ∃ R : Point (i ⊕ k), (∀ x y, R.val (.inl x) y = P.val (.inl x) y) ∧ f R = a }
  have hQ : f Q ∈ S := ⟨Q,e,rfl⟩
  have bb : BddBelow S := by
    obtain ⟨c,hc⟩ := lo P
    refine ⟨c, ?_⟩
    rintro _ ⟨R,hR,rfl⟩
    exact hc _ (by ext x y; exact hR _ _)
  have : (f P + sInf S)/2 ≤ sInf S := by
    apply le_csInf ⟨_, hQ⟩
    rintro _ ⟨R,hR,rfl⟩
    let Y : Point (i ⊕ k) := ⟨R.val * P.val⁻¹ * R.val, by
      simpa only [R.posDef.1.eq] using
        P.posDef.inv.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit R.isUnit)⟩
    have hY : f Y ∈ S := by
      refine ⟨_, ?_, rfl⟩
      intro x y
      calc
        _ = (P.val * P.val⁻¹ * R.val) (.inl x) y := by simp [Y, mul_apply, hR]
        _ = _ := by
          rw [mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit), one_mul, hR]
    rw [(eq_mid_iff P Y R).mpr rfl]
    linarith [csInf_le bb hY, half P Y]
  linarith [csInf_le bb hQ]

private def push (P : Point (i ⊕ k)) (e : ℝ) : Point (i ⊕ k) :=
  ⟨P.val + e^2 • (1 : Matrix (i ⊕ k) (i ⊕ k) ℂ),
    P.posDef.add_posSemidef (PosSemidef.one.smul (sq_nonneg _))⟩

/-- An antitone midpoint-concave function of precision only sees the principal
precision block if it's bounded below on scalar precisions with first block fixed.
We first compare against large second blocks using the Schur complement. The
resulting function has infimum finite on a fiber. Inside a smaller fiber (also fix
the rows there) one may reverse midpoints, so the function there is constant. The
Schur comparison can then be used with *arbitrarily small* perturbation. -/
lemma principal {f : Point (i ⊕ k) → ℝ}
    (cont : Continuous f)
    (half : ∀ P Q, f P + f Q ≤ 2 * f (mid P Q))
    (dec : ∀ P Q, (P.val - Q.val).PosSemidef → f P ≤ f Q)
    (base : ∀ d : ℝ, ∃ c, ∀ e : ℝ,
      c ≤ f ((Cov.diag fun _ => d).prod (Cov.diag fun _ => e)))
    (P Q : Point (i ⊕ k)) (le : (P.val - Q.val).toBlocks₁₁.PosSemidef) :
    f P ≤ f Q := by
  have eq {i : Type} [Fintype i] [DecidableEq i] (d : ℝ) (hd : 0 < d) :
      scalePt d hd = (Cov.diag fun _ : i => Real.log d/2) := by
    ext x y
    rw [val_diag]
    simp only [show 2*(Real.log d/2) = Real.log d by ring, Real.exp_log hd]
    simp [scalePt, Matrix.one_apply, diagonal_apply]
  have lower (R : Point (i ⊕ k)) :
      ∃ c, ∀ Q : Point (i ⊕ k), Q.val.toBlocks₁₁ = R.val.toBlocks₁₁ → c ≤ f Q := by
    refine low dec ?_ (R.posDef.1.submatrix Sum.inl)
    intro d hd
    obtain ⟨c,hc⟩ := base (Real.log d/2)
    refine ⟨c, fun e he => ?_⟩
    rw [eq d hd, eq e he]; exact hc _
  have hu : Continuous (push P) := by
    apply Point.isEmbedding_val.continuous_iff.mpr
    exact continuous_const.add ((continuous_id.pow 2).smul continuous_const)
  have uz : push P 0 = P := by ext; simp [push]
  suffices f (push P 0) ≤ f Q by rwa [uz] at this
  apply le_of_tendsto ((cont.comp hu).tendsto 0 |>.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with e he
  let R := push P e
  have pos : (R.val - Q.val).toBlocks₁₁.PosDef := by
    change (P.val + _ - _).toBlocks₁₁.PosDef
    rw [add_comm, add_sub_assoc]
    exact ((PosDef.one.smul (sq_pos_of_pos (show 0 < e from he))).submatrix Sum.inl_injective)
      |>.add_posSemidef le
  obtain ⟨d, hd, dpos⟩ := bulk (R.posDef.1.sub Q.posDef.1) pos
  let U := R.val + fromBlocks 0 0 0 (d • (1 : Matrix k k ℂ))
  have hU : (U - Q.val).PosSemidef := by rwa [sub_add_eq_add_sub] at dpos
  let T : Point (i ⊕ k) := ⟨U, by simpa using Q.posDef.add_posSemidef hU⟩
  refine le_trans (fiber half lower R T ?_) (dec T Q hU)
  intro x y
  cases y <;> simp [T,U]

end OAI.NumberTheory.Langlands.BlochKato.SR
