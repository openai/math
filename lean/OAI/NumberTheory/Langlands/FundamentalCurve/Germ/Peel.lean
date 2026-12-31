module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Eliminating a row to first order

For computing the top coefficient, we can freely make a second-order
alteration in a single row variable t, even though there are other
variables being differentiated in first. Use this to modify the last
row to enable exact polynomial elimination.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ

open Matrix MatrixVolume
open scoped ContDiff

variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J]

private lemma delta_eq [DecidableEq I] (r : ℝ) (A : Matrix I I ℝ) :
    delta r A = |A.det| ^ r := by
  unfold delta
  congr! 3

private lemma raw_eq [DecidableEq (I × J)] (r : ℝ) (A : Matrix I I (Matrix J J ℝ))
    (u : I → ℝ) :
    raw r A u = delta r (1 + Matrix.comp _ _ _ _ _ (of fun i j => u i • A i j)) := by
  unfold raw
  congr!

private lemma delta_perm (e : K ≃ I) (r : ℝ) (A : Matrix I I ℝ) :
    delta r (A.submatrix e e) = delta r A := by
  classical
  rw [delta_eq, delta_eq, det_submatrix_equiv_self]

lemma delta_one [DecidableEq I] (r : ℝ) : delta r (1 : Matrix I I ℝ) = 1 := by simp [delta_eq]

lemma raw_perm (e : K ≃ I) (r : ℝ) (A : Matrix I I (Matrix J J ℝ)) (u : I → ℝ) :
    raw r (A.submatrix e e) (u ∘ e) = raw r A u := by
  classical
  rw [raw_eq, raw_eq]
  rw [← delta_perm (e.prodCongr (Equiv.refl J))]
  simp only [Matrix.submatrix_add, Pi.add_apply, Matrix.submatrix_one_equiv]
  rfl

private lemma hasDerivAt_delta [DecidableEq J] (Y : Matrix J J ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => delta r (1 + t • Y)) (Y.trace * r) 0 := by
  have d : HasDerivAt (fun t : ℝ => (1 + t • Y).det) Y.trace 0 := by
    rw [← Y.derivative_det_one_add_X_smul]
    convert! Polynomial.hasDerivAt _ (0 : ℝ) using 1
    funext t
    simp [eval_det, ← Matrix.smul_eq_mul_diagonal]
  have h : HasDerivAt (fun t : ℝ => |(1 + t • Y).det|) Y.trace 0 :=
    d.congr_of_eventuallyEq <| (d.continuousAt.eventually (lt_mem_nhds (by simp
      : (0 : ℝ) < (1 + (0 : ℝ) • Y).det))).mono fun _ => abs_of_pos
  simpa [delta_eq] using h.rpow_const (p := r) (by simp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

private lemma analytic_delta [DecidableEq I] {A : E → Matrix I I ℝ}
    (r : ℝ) (h : ∀ i j, ContDiffAt ℝ ω (fun t => A t i j) x) (h0 : A x = 1) :
    ContDiffAt ℝ ω (fun t => delta r (A t)) x := by
  simp only [delta_eq]
  have d : ContDiffAt ℝ ω (fun t => (A t).det) x := by
    simp only [det_apply']
    fun_prop
  exact (d.congr_of_eventuallyEq ((d.continuousAt.eventually
    (lt_mem_nhds (by simp [h0] : 0 < (A x).det))).mono fun _ => abs_of_pos)).rpow_const_of_ne
      (by simp [h0])

theorem analytic_raw {A : E → Matrix I I (Matrix J J ℝ)} {u : E → I → ℝ} (r : ℝ)
    (hA : ∀ i j a b, ContDiffAt ℝ ω (fun t => A t i j a b) x)
    (hu : ∀ i, ContDiffAt ℝ ω (fun t => u t i) x) (h0 : u x = 0) :
    ContDiffAt ℝ ω (fun t => raw r (A t) (u t)) x := by
  classical
  simp only [raw_eq]
  apply analytic_delta
  · intro i j; exact contDiffAt_const.add ((hu i.1).mul (hA ..))
  · ext; simp [h0, Matrix.comp_apply]

lemma raw_zero (A : Matrix I I (Matrix J J ℝ)) (r : ℝ) :
    raw r A 0 = 1 := by
  classical
  rw [raw_eq]
  convert delta_one (I := I × J) r using 2
  ext; simp [Matrix.comp_apply]

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
end
end

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ

open Matrix MatrixVolume
open scoped ContDiff

variable {I J : Type} [Fintype I] [Fintype J]

/-- First block row unchanged; bottom-left vY + zZY. -/
private def stair [DecidableEq I] [DecidableEq J] (u : I → ℝ) (v z : ℝ)
    (A : Matrix I I (Matrix J J ℝ)) (X Y : I → Matrix J J ℝ) (Z : Matrix J J ℝ) :=
  let x := of fun (p : I × J) (b : J) => u p.1 * X p.1 p.2 b
  let y := of fun (a : J) (p : I × J) => Y p.1 a p.2
  fromBlocks (1 + Matrix.comp _ _ _ _ _ (of fun i j => u i • A i j)) x
    (v • y + z • (Z * y)) (1 + v • Z)

private lemma stair_delta [DecidableEq I] [DecidableEq J] (u : I → ℝ) (v : ℝ)
    (A : Matrix I I (Matrix J J ℝ)) (X Y : I → Matrix J J ℝ) (Z : Matrix J J ℝ) (r : ℝ) :
    delta r (stair u v (v ^ 2) A X Y Z) =
      delta r (1 + v • Z) * raw r (of fun i j => A i j - v • (X i * Y j)) u := by
  let x := of fun (p : I × J) (b : J) => u p.1 * X p.1 p.2 b
  let y := of fun (a : J) (p : I × J) => Y p.1 a p.2
  let B := Matrix.comp _ _ _ _ _ (of fun i j => u i • (A i j - v • (X i * Y j)))
  have e : stair u v (v ^ 2) A X Y Z = fromBlocks (1 + B) x 0 (1 + v • Z) *
      fromBlocks 1 0 (v • y) 1 := by
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, stair]
    congr 1
    · ext
      simp [B, Matrix.comp_apply, mul_sub, Matrix.mul_apply, x, y, ← Finset.mul_sum,
        mul_assoc, mul_left_comm, add_assoc]
    · rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  rw [raw_eq]
  change _ = _ * delta r (1 + B)
  rw [e, delta_eq, delta_eq, delta_eq, det_mul, det_fromBlocks_zero₁₂, det_one,
    det_fromBlocks_zero₂₁, det_one, mul_one, mul_one, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm]

/-- Stair at z=0 is just the ordinary determinant with one more block. -/
private lemma stair_raw [DecidableEq I] [DecidableEq J]
    (D : Matrix (I ⊕ Unit) (I ⊕ Unit) (Matrix J J ℝ))
    (r : ℝ) (u : I → ℝ) (v : ℝ) :
    raw r D (Sum.elim u fun _ => v) =
      delta r (stair u v 0 (D.submatrix Sum.inl Sum.inl)
        (fun i => D (.inl i) (.inr ())) (fun j => D (.inr ()) (.inl j))
        (D (.inr ()) (.inr ()))) := by
  let e : (I ⊕ Unit) × J ≃ (I × J) ⊕ J :=
    (Equiv.sumProdDistrib ..).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.punitProd _))
  rw [raw_eq, ← delta_perm e]
  congr 1
  ext ⟨i, a⟩ ⟨j, b⟩
  cases i <;> cases j <;> simp [Matrix.comp_apply, stair, e, Matrix.one_apply]

private lemma peel_deriv (g : ℝ × ℝ → ℝ) (d : ℝ)
    (h : DifferentiableAt ℝ g (0, 0)) (hd : HasDerivWithinAt
      (fun t : ℝ => g (t, t ^ 2)) d (Set.Ici 0) 0) :
    deriv (fun t => g (t, 0)) 0 = d := by
  have h₁ : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const ..)
  have h₂ : HasDerivAt (fun t : ℝ => (t, t ^ 2)) (1, 0) 0 :=
    (hasDerivAt_id' _).prodMk (by simpa using hasDerivAt_pow 2 (0 : ℝ))
  have aux {f : ℝ → ℝ × ℝ} (h₀ : f 0 = (0, 0)) (hf : HasDerivAt f (1, 0) 0) :
      HasDerivAt (fun t => g (f t)) (fderiv ℝ g (0, 0) (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt _ (by rw [h₀]; exact h.hasFDerivAt) hf
  have d₂ := (aux (by simp) h₂).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici 0)] at d₂
  exact (aux (by simp) h₁).deriv.trans d₂.symm

public theorem peel {k : ℕ}
    (D : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) (Matrix J J ℝ)) (r : ℝ) :
    let X := fun i => D (.inl i) (.inr ())
    let Y := fun j => D (.inr ()) (.inl j)
    let Z := D (.inr ()) (.inr ())
    let rest := fun v : ℝ => squarefree k (raw r
      (of fun i j => D (.inl i) (.inl j) - v • (X i * Y j)))
    ∀ {d}, HasDerivWithinAt rest d (Set.Ici 0) 0 →
      deriv (fun v => squarefree k (fun u => raw r D (Sum.elim u fun _ => v))) 0 =
        (Z.trace * r) * rest 0 + d := by
  classical
  intro X Y Z rest d hd
  let A := D.submatrix Sum.inl Sum.inl
  let g : ℝ × ℝ → ℝ := fun p => squarefree k (fun u => delta r (stair u p.1 p.2 A X Y Z))
  simp only [stair_raw]
  apply peel_deriv g
  · refine (analytic_squarefree ?_).differentiableAt (by simp)
    apply analytic_delta
    · intro i j
      cases i <;> cases j <;> simp [stair, Matrix.comp_apply] <;> fun_prop
    · ext i j
      cases i <;> cases j <;> simp [stair, Matrix.comp_apply, Matrix.one_apply]
  · simp only [g, stair_delta, squarefree_mul]
    simpa only [zero_smul, add_zero, delta_one, one_mul] using!
      (hasDerivAt_delta Z r).hasDerivWithinAt.mul hd

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
