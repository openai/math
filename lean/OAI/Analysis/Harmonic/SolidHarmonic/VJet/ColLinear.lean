module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.Vector
import OAI.Analysis.Harmonic.SolidHarmonic.Algebra
import OAI.Analysis.VectorCalculus.MatrixIdentities
import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.VectorRepresentatives

/-! # Constant and linear velocities -/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

namespace SolidHarmonic.VJet

open AsymptoticField
open scoped FastNormed FastVector FastRealJet FastCol FastVJet
open scoped Matrix Matrix.Norms.Elementwise FastMatrix

noncomputable section

/-! ## Constant -/

@[expose] public def constantVec (d) : (Fin 3 → ℝ) →L[ℝ] VJet d :=
  (constant d).comp (EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap

public section

variable [Scale]

def cconstant (d) : AsymptoticVector3 →L[𝓡] Col (VJet d) :=
  cLin _ _ fun _ => constantVec d

private lemma const_desc (d) : LinDesc (cconstant d) (fun _ => constantVec d) :=
  cLin_const _ _ _

lemma represents_cconstant (d) {v' : RepresentativeSequence (Fin 3 → ℝ)}
    {v : AsymptoticVector3} (h : Represents v' v) :
    Represents (fun i => constantVec d (v' i)) (cconstant d v) :=
  (const_desc d).rep h

lemma norm_cconstant (d) : ‖cconstant d‖ ≤ 1 := (const_desc d).norm

lemma ni_cconstant (d) : NearlyInternal (cconstant d) := (const_desc d).ni

@[simp] lemma ceval_cconstant [ColFunctions] (d v x) :
    ceval (cconstant d v) x = v := by
  have h := represents_ceval (x' := fun i => WithLp.toLp 2 (reprSeq x i))
    (represents_cconstant d (represents_reprSeq v)) (represents_reprSeq x)
  refine h.eq_of_eq (represents_reprSeq v) (Filter.Eventually.of_forall fun i => ?_)
  simp [constantVec]
  rfl

end

/-! ## Linear -/

private abbrev Mat₃ := Matrix (Fin 3) (Fin 3) ℝ

private def lin : Mat₃ →ₗ[ℝ] VJet 1 :=
  (LinearMap.single ℝ _ (1 : Fin 2)).comp (show Mat₃ →ₗ[ℝ] _ from {
    toFun M := taylor 1 (matEquiv M) 0 1
    map_add' a b := by
      rw [map_add, FunLike.coe_add]
      unfold taylor
      rw [iteratedFDeriv_add (matEquiv a).contDiff (matEquiv b).contDiff, Pi.add_apply, map_add]
    map_smul' c a := by
      rw [map_smul, FunLike.coe_smul]
      unfold taylor
      rw [iteratedFDeriv_const_smul_apply (matEquiv a).contDiff.contDiffAt, map_smul]
      rfl })

private theorem eval_lin (M : Mat₃) (x : R3) (i) :
    6 * (lin M).eval x i =
      3 * ((M *ᵥ x.ofLp) i + (Mᵀ *ᵥ x.ofLp) i) - 2 * M.trace * x i := by
  have e : lin M = Pi.single 1 (taylor 1 (matEquiv M) 0 1) := rfl
  rw [e, eval_single, Solid.grad_eq]
  have h : Fin.snoc (fun _ : Fin 1 => x) (unitVec i) = ![x, unitVec i] := by
    funext j; fin_cases j <;> rfl
  change 6 * ((↑(1 : ℕ) + 1) * (taylor 1 (matEquiv M) 0 1).tensor _) = _
  norm_num only [Nat.cast_one, one_add_one_eq_two]
  erw [h, taylor_one_tensor (d := 0)]
  have me i j : matEquiv M (unitVec i) j = M j i := mentry_matEquiv M j i
  have hd : coordDivergence (matEquiv M) 0 = M.trace := by
    simp only [coordDivergence, partialDeriv, ContinuousLinearMap.fderiv, me]
    rfl
  have hu (z : R3) : inner ℝ z (unitVec i) = z i := by
    simp [unitVec, EuclideanSpace.inner_single_right]
  have ht : inner ℝ (matEquiv M (unitVec i)) x = (Mᵀ *ᵥ x.ofLp) i := by
    simp [PiLp.inner_apply, me, Matrix.mulVec, dotProduct, mul_comm]
  rw [hd, ContinuousLinearMap.fderiv, hu, hu, ht,
    show matEquiv M x i = (M *ᵥ x.ofLp) i from rfl]
  ring

private def linear (d : ℕ) : Mat₃ →L[ℝ] VJet d :=
  cut d ∘L lin.toContinuousLinearMap

variable [Scale]

/-- Lift linear STF velocities to regular jets. -/
public def clinear (d : ℕ) : AsymptoticMatrix3 →L[𝓡] Col (VJet d) :=
  cLin _ _ fun _ => linear d

private theorem clinear_desc (d) : LinDesc (clinear d) (fun _ => linear d) :=
  cLin_const _ _ _

public theorem norm_clinear (d) : ‖clinear d‖ ≤ 1 := (clinear_desc d).norm

public theorem ni_clinear (d) : NearlyInternal (clinear d) := (clinear_desc d).ni

public theorem ceval_clinear [ColFunctions] {d} (hd : 1 ≤ d) {M : AsymptoticMatrix3}
    (hs : M.IsSymm) (ht : M.trace = 0) (x : AsymptoticVector3) :
    ceval (clinear d M) x = M *ᵥ x := by
  funext i
  have e : 6 * ceval (clinear d M) x i =
      3 * ((M *ᵥ x) i + (Mᵀ *ᵥ x) i) - 2 * M.trace * x i := by
    have r := represents_reprSeq M
    have t : Represents (fun n => (reprSeq M n)ᵀ) Mᵀ := fun _ _ => r _ _
    have s : Represents (fun n => (reprSeq M n).trace) M.trace := Represents.sum (fun i => r i i) _
    let y (n) := WithLp.toLp 2 (reprSeq x n)
    have q := represents_reprSeq x
    have j := represents_ceval (x' := y) ((clinear_desc d).rep r) q
    refine ((Represents.ofNat 6).mul (j i)).eq_of_eq (((Represents.ofNat 3).mul
      ((r.mulVec q i).add (t.mulVec q i))).sub (((Represents.ofNat 2).mul s).mul (q i))) ?_
    refine holds_of_all fun n => ?_
    change 6 * ((cut d) (lin (reprSeq M n))).eval (y n) i = _
    rw [eval_cut _ hd]
    exact eval_lin ..
  rw [hs.eq, ht] at e
  linear_combination e / 6

end

end SolidHarmonic.VJet

end OAI.Analysis.Harmonic
