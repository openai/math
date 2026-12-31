module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Front
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Linearized front formulas

In particular, the transported phase row is the ray covector
(`printJac_row`). Also, invariance of the front Jacobian under
frequency scaling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune

set_option autoImplicit false
noncomputable section

open Ray

variable {g : X 4 → Mat 4} {t : ℝ} {z : Phase 3} {T : ℝ}

/-- The phase row of the transported label differential. -/
public theorem printJac_row
    (hf : Flows g 0 t T z)
    (hd : (frontD g t z T (frontSeed g t z)).det ≠ 0)
    (A : Mat 3 4) (i : Fin 3) (hi : X.tail (A i) = z.2) :
    printJac g t z T A i = pCov g T (flow g 0 t T z) := /-impl-/ by
  let B := frontSeed g t z
  let F := frontD g t z T B
  let w := flow g 0 t T z
  let v := rhs g 0 T w
  let R : Mat 3 4 := fun j => X.cons (-v.1 j) (Mat.one 3 j)
  let P : Mat 3 := fun _ => w.2
  let D : Mat 3 := fun j => X.tail (A j)
  have h : D i = P.mm F i := by
    change X.tail (A i) = _
    rw [hi]
    funext j
    have h := hf.contact (Pi.single j 1, B.tp j)
    unfold taut at h
    rw [dotProduct_single, mul_one] at h
    exact h.symm
  change D.mm (F.inv.mm R) i = _
  have h' : D.mm (F.inv.mm R) i = (P.mm F).mm (F.inv.mm R) i := by
    funext j
    rw [Mat.mm_apply, Mat.mm_apply, h]
  rw [h', Mat.mm_assoc, ← Mat.mm_assoc F, Mat.mm_inv hd, Mat.one_mm]
  change P.mm R i = X.cons (-H g 0 T w) w.2
  funext j
  cases j using Fin.cases with
  | zero =>
    change ∑ k, w.2 k * -v.1 k = _
    simp only [mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg hf.good.taut_rhs
  | succ j =>
    simp only [Mat.mm_apply, P, R, X.cons, Fin.cons_succ, Mat.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

public theorem frontSeed_dil {a : ℝ} (ha : 0 ≤ a) :
    frontSeed g t (dil a z) = a • frontSeed g t z := /-impl-/ by
  have h := Ray.cov_dil (g (Ray.event t z)) 0 ha z.2
  rw [mul_zero] at h
  change pCov g t (dil a z) = a • pCov g t z at h
  funext i j
  simp only [frontSeed, h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rfl

open Filter Topology

public theorem frontD_dil (hf : Flows g 0 t T z) {a : ℝ} (ha : 0 < a) (B : Mat 3) :
    frontD g t (dil a z) T (a • B) = frontD g t z T B := /-impl-/ by
  let I := ContinuousLinearMap.id ℝ (X 3)
  let L : Phase 3 →L[ℝ] Phase 3 := I.prodMap (a • I)
  let f := flow g 0 t T
  have h : (f ∘ L) =ᶠ[𝓝 z] (L ∘ f) := by
    have hc : ContinuousAt (fun v => (t, T, v)) z :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    exact (hc.eventually hf.eventually).mono fun v hv => hv.flow_dil ha
  have hf0 : DifferentiableAt ℝ f z := hf.differentiableAt
  have hf1 : DifferentiableAt ℝ f (L z) := (hf.to_dil ha).differentiableAt
  have dh := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hf1 L.differentiableAt, fderiv_comp z L.differentiableAt hf0,
    L.fderiv, L.fderiv] at dh
  funext i j
  exact congrArg
    (fun M : Phase 3 →L[ℝ] Phase 3 => (M (Pi.single j 1, B.tp j)).1 i) dh

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune
