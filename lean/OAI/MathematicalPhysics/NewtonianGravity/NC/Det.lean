module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Determinants and linear solves

Numerical linear algebra for use in Newton refinements and analytic constructions.
Works in either mode and even in polynomially growing dimension.

We use the Faddeev-LeVerrier algorithm. For an endomorphism A, let

* p = det(I − X A);
* lag = X adj(I − X A).

Then for their coefficients at the next index:

* lag' = p I + A lag,
* p' = − trace(A lag') / (next index).

So it is a **linear** iteration of polynomial length, handled by `RunsV.iter_linear`.
At the dimension index, p gives the determinant up to sign and (for invertible A)
−lag / p is the inverse. For the division guard it suffices that the operator norm
of the inverse be moderate: then its determinant also is.

We prove the identity with matrices, then work with the endomorphisms themselves;
this is convenient for the existing NC operations. Finally, for inverses between
different spaces we compose with a linear equivalence aligning the coordinates.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

/-! ### Algebra: reversed characteristic polynomial -/

namespace FL

section Algebra
open Matrix Polynomial

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Jacobi's formula, by differentiating one column at a time. -/
theorem jacobi (M : Matrix n n ℝ[X]) :
    derivative M.det = ((M.map derivative) * M.adjugate).trace := by
  calc
    _ = ∑ j, (M.updateCol j fun i => derivative (M i j)).det := by
      simp only [det_apply', map_sum, derivative_mul, derivative_intCast, zero_mul, zero_add,
        derivative_prod_finset, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ =>
        congrArg (_ * ·) ?_
      rw [← Finset.univ.prod_erase_mul _ (Finset.mem_univ j), updateCol_self]
      exact congrArg (· * _) (Finset.prod_congr rfl fun i hi =>
        (updateCol_ne (Finset.mem_erase.mp hi).1).symm)
    _ = _ := by
      rw [trace_mul_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← cramer_apply, cramer_eq_adjugate_mulVec]
      rfl

variable (A : Matrix n n ℝ)

def M : Matrix n n ℝ[X] := 1 - (X : ℝ[X]) • A.map C

def G := (M A).adjugate

def p := A.charpolyRev.coeff

/-- The lagged coefficient of the adjugate. -/
def lag (k : ℕ) := (G A).map fun g => (X * g).coeff k

theorem p_zero : p A 0 = 1 :=
  (coeff_zero_eq_eval_zero _).trans eval_charpolyRev

theorem lag_zero : lag A 0 = 0 := by
  ext i j; simp [lag]

theorem lag_succ (k : ℕ) (i j) :
    lag A (k+1) i j = (G A i j).coeff k := coeff_X_mul ..

theorem lag_rec (k : ℕ) :
    lag A (k+1) = p A k • 1 + A * lag A k := by
  have h : (1 - (X : ℝ[X]) • A.map C) * G A = A.charpolyRev • 1 :=
    mul_adjugate (M A)
  rw [sub_mul, one_mul, smul_mul_assoc, ← Matrix.mul_smul, sub_eq_iff_eq_add] at h
  ext i j
  rw [lag_succ]
  conv_lhs => rw [h]
  rw [Matrix.add_apply, coeff_add, Matrix.add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, one_apply, one_apply]
    split
    · rw [mul_one, mul_one]; rfl
    · rw [mul_zero, mul_zero, coeff_zero]
  · rw [mul_apply, finsetSum_coeff, mul_apply]
    exact Finset.sum_congr rfl fun _ _ => coeff_C_mul _

theorem p_rec (k : ℕ) :
    p A (k+1) = -(A * lag A (k+1)).trace / (k+1 : ℝ) := by
  have hd : (M A).map derivative = -(A.map C) := by
    ext i j : 2
    simp [M, one_apply, apply_ite derivative]
  apply (eq_div_iff (by positivity : (k : ℝ)+1 ≠ 0)).mpr
  rw [p, ← coeff_derivative]
  change (derivative (M A).det).coeff k = _
  rw [jacobi, hd, neg_mul, trace_neg, coeff_neg]
  simp only [trace, diag_apply, mul_apply, finsetSum_coeff, map_apply, coeff_C_mul, lag_succ]
  rfl

theorem det :
    A.det = (-1)^Fintype.card n * p A (Fintype.card n) := by
  rw [p, ← reverse_charpoly, coeff_reverse, charpoly_natDegree_eq_dim, revAt_le le_rfl,
    Nat.sub_self]
  exact det_eq_sign_charpoly_coeff A

/-- We only need this degree bound for the adjugate when A is invertible,
in which case it's immediate from the recurrence. -/
theorem lag_end (hA : IsUnit A) :
    lag A (Fintype.card n + 1) = 0 := by
  have aux (k) (hk : Fintype.card n + 1 ≤ k) : lag A k = 0 → lag A (Fintype.card n + 1) = 0 := by
    induction k, hk using Nat.le_induction with
    | base => exact id
    | succ k hk ih =>
      have hp : p A k = 0 := by
        rw [p, ← reverse_charpoly]
        apply coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt _)
        rwa [charpoly_natDegree_eq_dim]
      rw [lag_rec, hp, zero_smul, zero_add, hA.mul_right_eq_zero]
      exact ih
  have he : ∀ᶠ k in atTop, ∀ i j, lag A k i j = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (eventually_gt_atTop (X * G A i j).natDegree).mono fun _ h =>
        coeff_eq_zero_of_natDegree_lt h
  obtain ⟨k, hk, h0⟩ := ((eventually_ge_atTop (Fintype.card n + 1)).and he).exists
  exact aux k hk (Matrix.ext h0)

end Algebra
end FL

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
variable {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]
variable {F : α → Type} [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)] [∀ a, Coord (F a)]

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace FL

/-! ### The recurrence on real endomorphisms -/

local notation "End " X:max => X →L[ℝ] X

section

variable (X) in
def mat : (End X) ≃ₐ[ℝ] Matrix (Fin (Coord.d X)) (Fin (Coord.d X)) ℝ :=
  haveI := Coord.finiteDimensional X
  (Module.End.toContinuousLinearMap X).symm.trans
    (LinearMap.toMatrixAlgEquiv (Coord.basis X))

variable (A : End X)

theorem mat_entry (i j) : mat X A i j = Coord.e X (A (Coord.basis X j)) i :=
  (LinearMap.toMatrix_apply _ _ A.toLinearMap i j).trans (Coord.basis_repr ..)

theorem mat_det : (mat X A).det = A.det :=
  LinearMap.det_toMatrix (Coord.basis X) A.toLinearMap

def state (k : ℕ) : ℝ × (End X) :=
  (p (mat X A) k, (mat X).symm (lag (mat X A) k))

theorem state_zero : state A 0 = (1, 0) := by
  rw [state, p_zero, lag_zero, map_zero]

theorem state_lag (k : ℕ) :
    (state A (k+1)).2 = (state A k).1 • 1 + A * (state A k).2 := by
  dsimp only [state]
  rw [lag_rec, map_add, map_smul, map_one, map_mul, AlgEquiv.symm_apply_apply]

theorem state_p (k : ℕ) :
    (state A (k+1)).1 = -(mat X (A * (state A (k+1)).2)).trace / (k+1 : ℝ) := by
  dsimp only [state]
  rw [map_mul, AlgEquiv.apply_symm_apply]
  exact p_rec _ k

def step (k : ℕ) : (ℝ × (End X)) →L[ℝ] (ℝ × (End X)) :=
  haveI := Coord.finiteDimensional (ℝ × (End X))
  let f := LinearMap.mulLeft ℝ A
  let g := (LinearMap.fst ℝ ℝ (End X)).smulRight (1 : End X) +
    f.comp (LinearMap.snd ℝ ℝ (End X))
  let t := (Matrix.traceLinearMap _ ℝ ℝ).comp (mat X).toLinearMap
  LinearMap.toContinuousLinearMap (((k+1 : ℝ)⁻¹ • -(t.comp (f.comp g))).prod g)

theorem step_apply (k : ℕ) (b : ℝ × (End X)) :
    step A k b =
      let B := b.1 • 1 + A * b.2
      (-(mat X (A * B)).trace / (k+1 : ℝ), B) := by
  dsimp only
  rw [div_eq_inv_mul]
  rfl

theorem state_succ (k : ℕ) :
    state A (k+1) = step A k (state A k) := by
  rw [step_apply, ← state_lag]
  exact Prod.ext (state_p A k) rfl

def last := state A (Coord.d X)

theorem det_eq : A.det = (-1) ^ Coord.d X * (last A).1 := by
  rw [← mat_det, det, Fintype.card_fin]
  rfl

omit [Coord X] in
theorem mul_inv (hA : A.IsInvertible) : A * A.inverse = 1 :=
  ContinuousLinearMap.ext fun _ => hA.self_apply_inverse _

theorem abs_p (hA : A.IsInvertible) :
    |(last A).1| * |A.inverse.det| = 1 := by
  have hd : A.det * A.inverse.det = 1 := by
    rw [← mat_det, ← mat_det, ← Matrix.det_mul, ← map_mul, mul_inv A hA, map_one, Matrix.det_one]
  rw [det_eq] at hd
  simpa using congrArg abs hd

theorem inverse_eq (hA : A.IsInvertible) :
    A.inverse = - ((last A).1⁻¹ • (last A).2) := by
  have hp : (last A).1 ≠ 0 := by
    intro he
    have := abs_p A hA
    rw [he, abs_zero, zero_mul] at this
    exact zero_ne_one this
  have u : IsUnit A :=
    ⟨⟨A, A.inverse, mul_inv A hA,
      ContinuousLinearMap.ext fun _ => hA.inverse_apply_self _⟩, rfl⟩
  have h : (last A).1 • (1 : End X) + A * (last A).2 = 0 := by
    have hlag := lag_end _ (u.map (mat X))
    rw [Fintype.card_fin] at hlag
    rw [last, ← state_lag, state, hlag, map_zero]
  apply u.mul_right_inj.mp
  rw [mul_inv A hA, mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_right h,
    smul_neg, inv_smul_smul₀ hp, neg_neg]

end

/-! ### Computing the recurrence -/

variable {A : ∀ a, End (E a)}

theorem runs_trace (hA : RunsV m C A) (hE : GoodDim m C E) :
    RunsR m C (fun a => (mat _ (A a)).trace) := by
  refine RunsR.sum_fin hE.runs hE.poly ?_
  intro β D q e i hi
  have d := hE.lift e
  have h := ((hA.lift e).clm_apply (.basis d i hi.up) d d).coord d i hi.up
  exact h.congr (Eventually.of_forall fun _ => (mat_entry ..).symm)

theorem runs_step (hA : RunsV m C A) (hE : GoodDim m C E)
    {k : α → ℕ} (hk : Runs m C k) {b : ∀ a, ℝ × (End (E a))} (hb : RunsV m C b) :
    RunsV m C (fun a => step (A a) (k a) (b a)) := by
  have d := hE.clm hE
  have r : GoodDim m C (fun _ => ℝ) := .const _
  have h := (RunsV.smul (hb.fst r d) (.clm_one hE) d).add
    (hA.clm_mul (hb.snd r d) hE) d
  have t := runs_trace (hA.clm_mul h hE) hE
  have g : Guarded C (fun a => ‖(k a : ℝ)+1‖) :=
    (Guarded.const zero_lt_one).mono (Eventually.of_forall fun _ =>
      (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (le_abs_self _))
  have p' := t.neg.div ((RunsR.natCast hk).add .one) g
  exact (RunsV.pair p' h r d).congr (Eventually.of_forall fun _ => (step_apply ..).symm)

theorem runs_last (hA : RunsV m C A) (hE : GoodDim m C E) :
    RunsV m C (fun a => last (A a)) := by
  have r : GoodDim m C (fun _ => ℝ) := .const _
  have d := hE.clm hE
  refine RunsV.iter_linear (fun a => state (A a)) (A := fun a => step (A a))
    (r.prod d) hE.runs hE.poly ?_ ?_
    (Eventually.of_forall fun _ _ _ => state_succ ..)
  · exact (RunsV.pair RunsR.one .zero r d).congr
      (Eventually.of_forall fun _ => (state_zero _).symm)
  · intro β D q e k hk _
    have d' := (r.prod d).lift e
    refine RunsV.clm d' d' ?_
    intro γ D' q' e' b hb
    exact runs_step (hA.lift (e.trans e')) (hE.lift (e.trans e')) (hk.lift e').up hb

/-! ### Conditioning -/

theorem moderate_det (hE : GoodDim m C E) (hA : Moderate C (fun a => ‖A a‖)) :
    Moderate C (fun a => |(A a).det|) := by
  let b a := ‖A a‖ * Coord.backwardOp (E a)
  have b0 a : 0 ≤ b a := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let x a := Coord.forwardOp (E a) * b a
  have x0 a : 0 ≤ x a := mul_nonneg (norm_nonneg _) (b0 a)
  have hx : Moderate C x :=
    hE.forward.mul (hA.mul_norm hE.backward) (Eventually.of_forall b0)
  have hf := Moderate.natCast (hE.runs.factorial hE.poly).small
  have hp := hf.mul (hx.pow hE.poly (Eventually.of_forall x0))
    (Eventually.of_forall fun _ => pow_nonneg (x0 _) _)
  refine hp.mono (Eventually.of_forall fun a => ?_)
  have hm (i j) : |mat _ (A a) i j| ≤ x a := by
    rw [mat_entry]
    exact (Coord.forward_norm_le _ i).trans (mul_le_mul_of_nonneg_left
      (((A a).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (Coord.basis_norm_le j) (norm_nonneg _))) (norm_nonneg _))
  have h := Matrix.det_le (abv := AbsoluteValue.abs) hm
  rw [Fintype.card_fin, nsmul_eq_mul, mat_det] at h
  exact h

theorem inverse (hA : RunsV m C A) (hE : GoodDim m C E)
    (hi : ∀ᶠ a in C.l, (A a).IsInvertible)
    (hm : Moderate C (fun a => ‖(A a).inverse‖)) :
    RunsV m C (fun a => (A a).inverse) := by
  have hg : Guarded C (fun a => ‖(last (A a)).1‖) := by
    obtain ⟨k, hk⟩ := moderate_det hE hm
    refine ⟨k, (hi.and hk).mono fun a h => ?_⟩
    rw [Ctx.eps, ← one_div, div_le_iff₀ (C.mag_pos ..)]
    exact (abs_p (A a) h.1).symm.trans_le
      (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))
  have d := hE.clm hE
  have h := runs_last hA hE
  have u := RunsR.inv (h.fst (.const _) d) hg
  have v := RunsV.smul u (h.snd (.const _) d) d
  exact (v.neg d).congr (hi.mono fun _ ha => (inverse_eq _ ha).symm)

end FL

/-! ### Determinants and linear solves -/

public section

namespace RunsV

@[nc] theorem det {A : ∀ a, E a →L[ℝ] E a}
    (hA : RunsV m C A) (hE : GoodDim m C E) :
    RunsR m C (fun a => (A a).det) := by
  have h := FL.runs_last hA hE
  have s : RunsR m C (fun a => (-1 : ℝ)^Coord.d (E a)) :=
    RunsR.one.neg.pow_nat hE.runs hE.poly
  exact (s.mul (h.fst (.const _) (hE.clm hE))).congr
    (Eventually.of_forall fun _ => (FL.det_eq _).symm)

@[nc 800] theorem cle_symm {A : ∀ a, E a ≃L[ℝ] F a}
    (hA : RunsV m C (fun a => (A a).toContinuousLinearMap))
    (hE : GoodDim m C E) (hF : GoodDim m C F)
    (hm : Moderate C (fun a => ‖(A a).symm.toContinuousLinearMap‖)) :
    RunsV m C (fun a => (A a).symm.toContinuousLinearMap) := by
  -- Reduce to endomorphisms by identifying coordinates. Both directions of
  -- the identification are computable, so also moderate.
  have dim a : Coord.d (F a) = Coord.d (E a) :=
    (Coord.finrank_eq _).symm.trans
      ((A a).symm.toLinearEquiv.finrank_eq.trans (Coord.finrank_eq _))
  let P a := Coord.align (F a) (E a) (dim a)
  have hP := align hF hE dim
  have hp := (align_symm hF hE dim).moderate (hE.clm hF)
  let B a := (A a).trans (P a)
  let b a := (B a).toContinuousLinearMap
  have hb := hP.clm_comp hA hE hF hE
  change RunsV m C b at hb
  have hin a : (b a).inverse = (B a).symm.toContinuousLinearMap :=
    ContinuousLinearMap.inverse_equiv (B a)
  have mh : Moderate C (fun a => ‖(b a).inverse‖) := by
    refine (hm.mul_norm hp).mono (Eventually.of_forall fun a => ?_)
    rw [hin a]
    exact (A a).symm.toContinuousLinearMap.opNorm_comp_le
      (P a).symm.toContinuousLinearMap
  have hinv := FL.inverse hb hE (Eventually.of_forall fun a => ⟨B a, rfl⟩) mh
  refine (hinv.clm_comp hP hF hE hE).congr (Eventually.of_forall fun a => ?_)
  change (b a).inverse.comp (P a).toContinuousLinearMap = _
  rw [hin a]
  exact ContinuousLinearMap.ext fun x =>
    congrArg (A a).symm ((P a).symm_apply_apply x)

/-- Compute inverses under a conditioning bound. -/
@[nc] theorem inverse {A : ∀ a, E a →L[ℝ] F a}
    (hA : RunsV m C A) (hE : GoodDim m C E) (hF : GoodDim m C F)
    (hi : ∀ᶠ a in C.l, (A a).IsInvertible)
    (hm : Moderate C (fun a => ‖(A a).inverse‖)) :
    RunsV m C (fun a => (A a).inverse) := by
  let s := {a | (A a).IsInvertible}
  refine RunsV.of_subtype (s := s) hi ?_
  have e := Ext.pull C (Subtype.val (p := (· ∈ s)))
  choose B hB using show ∀ a : s, ∃ B : E a ≃L[ℝ] F a, B.toContinuousLinearMap = A a from
    fun a => a.property
  have he a : (B a).symm.toContinuousLinearMap = (A a).inverse := by
    rw [← ContinuousLinearMap.inverse_equiv, hB]
  refine congr (cle_symm (A := B) ?_ (hE.lift e) (hF.lift e) ?_) (Eventually.of_forall he)
  · exact (hA.lift e).congr (Eventually.of_forall fun a => (hB a).symm)
  · exact (hm.lift e).congr (Eventually.of_forall fun a => congrArg norm (he a).symm)

end RunsV

namespace RunsR

theorem det {A : α → X →L[ℝ] X}
    (hA : RunsR m C A) :
    RunsR m C (fun a => (A a).det) :=
  RunsV.det hA (.const _)

theorem inverse {A : α → X →L[ℝ] Y}
    (hA : RunsR m C A)
    (hi : ∀ᶠ a in C.l, (A a).IsInvertible)
    (hm : Moderate C (fun a => ‖(A a).inverse‖)) :
    RunsR m C (fun a => (A a).inverse) :=
  RunsV.inverse hA (.const _) (.const _) hi hm

theorem cle_symm {A : α → X ≃L[ℝ] Y}
    (hA : RunsR m C (fun a => (A a).toContinuousLinearMap))
    (hm : Moderate C (fun a => ‖(A a).symm.toContinuousLinearMap‖)) :
    RunsR m C (fun a => (A a).symm.toContinuousLinearMap) :=
  RunsV.cle_symm hA (.const _) (.const _) hm

@[nc 1100] theorem inverse_const {A : X →L[ℝ] Y}
    (hA : RunsR m C (fun _ => A)) :
    RunsR m C (fun _ => A.inverse) := by
  by_cases h : A.IsInvertible
  · exact hA.inverse (Eventually.of_forall fun _ => h) (.const _)
  · rw [ContinuousLinearMap.inverse_of_not_isInvertible h]
    exact zero

end RunsR

theorem NCConst.inverse {A : X →L[ℝ] Y} (hA : NCConst A) :
    NCConst A.inverse :=
  by intro _ C; exact (hA C).inverse_const

theorem NCConst.cle_symm {A : X ≃L[ℝ] Y} (hA : NCConst A.toContinuousLinearMap) :
    NCConst A.symm.toContinuousLinearMap :=
  by intro _ C; exact (hA C).cle_symm (.const _)

@[nc] theorem NCAt.det {f : X → Y →L[ℝ] Y} {x : X} (hf : NCAt f x) :
    NCAt (fun z => (f z).det) x := by
  have := Coord.finiteDimensional Y
  obtain ⟨s, hs, ht⟩ := hf.nc
  refine ⟨AnalyticAt.ngDet hf.analyticAt, s, hs, ?_⟩
  intro _ _ _ hy he
  exact (ht hy he).det

@[nc] theorem NCAt.inverse {f : X → Y →L[ℝ] Z} {x : X} (hf : NCAt f x)
    (hi : (f x).IsInvertible) :
    NCAt (fun z => (f z).inverse) x := by
  have := Coord.finiteDimensional Y
  have ha := hi.contDiffAt_map_inverse.analyticAt.fun_comp hf.analyticAt
  refine of_runsR ha ?_
  intro β D y hy he
  refine (hf.runsR hy he).inverse ?_ ?_
  · exact (hf.analyticAt.continuousAt.tendsto.comp he)
      (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  · obtain ⟨b, hb⟩ := exists_gt ‖(f x).inverse‖
    exact (Moderate.const b).mono ((ha.continuousAt.norm.tendsto.comp he) (ge_mem_nhds hb))

end
end OAI.MathematicalPhysics.NewtonianGravity.NC
