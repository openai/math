module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Exact stationary symmetries in real representatives

Helpers for the tokens at year boundaries.

* The real filter preserves standard axial symmetries.
* If a continuous field models stationary data having these
  symmetries on an invariant domain, project the **real**
  representative to impose the symmetries exactly. In particular,
  average over rotations. This still models on the domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ax

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Matrix
open scoped Matrix.Norms.Elementwise

/-! ## Filtering -/

variable {g : V 4 → Mat 4 4}

section

variable [FilterTheory] (T : ℝ)

private def conjugate (A : Mat 4 4) : Mat 4 4 →ₗ[ℝ] Mat 4 4 where
  toFun B := A * B * Aᵀ
  map_add' := by simp [mul_add, add_mul]
  map_smul' := by simp

private lemma filter_orthogonal (σ : V 4) (A : Mat 4 4) (hA : Aᵀ * A = 1)
    (hσ : ∀ u, σ * (A *ᵥ u) = A *ᵥ (σ * u))
    (hc : Continuous g)
    (h : ∀ x, g (A *ᵥ x) = A * g x * Aᵀ)
    (x : V 4) : filterRaw T σ g (A *ᵥ x) = A * filterRaw T σ g x * Aᵀ := by
  let Q : V 4 ≃ₗ[ℝ] V 4 :=
    { A.mulVecLin with
      invFun := (Aᵀ *ᵥ ·)
      left_inv u := by change Aᵀ *ᵥ A *ᵥ u = _; rw [mulVec_mulVec, hA, one_mulVec]
      right_inv u := by change A *ᵥ Aᵀ *ᵥ u = _; rw [mulVec_mulVec, mul_eq_one_comm.mp hA, one_mulVec] }
  apply filterRaw_covariant T Q (conjugate A) _ hc hc
  · intro u _
    change g (_ + σ * (A *ᵥ u)) = _
    rw [hσ, ← mulVec_add, h]
    rfl
  · intro u
    simp only [sq]
    change (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u
    rw [← vecMul_transpose, ← dotProduct_mulVec]
    rw [vecMul_transpose, mulVec_mulVec, hA, one_mulVec]

theorem filterRaw_rot (σ : V 4) (hσ : σ 1 = σ 2) (z : ℝ)
    (hc : Continuous g)
    (h : ∀ x, g (rot z x) = rotM z * g x * (rotM z)ᵀ) (x : V 4) :
    filterRaw T σ g (rot z x) = rotM z * filterRaw T σ g x * (rotM z)ᵀ := by
  rw [← rotM_mulVec]
  apply filter_orthogonal T σ _ _ _ hc
  · intro u; rw [rotM_mulVec, h]
  · rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]
  · intro u
    rw [rotM_mulVec, rotM_mulVec]
    refine ext4 rfl ?_ ?_ rfl <;> simp [rot, hσ] <;> ring

theorem filterRaw_rev (σ : V 4) (hc : Continuous g)
    (h : ∀ x, ReversibleAt g x) (x : V 4) :
    ReversibleAt (filterRaw T σ g) x := by
  unfold ReversibleAt
  rw [← revM_mulVec, filter_orthogonal T σ _ _ _ hc, transpose_revM]
  · intro u; rw [revM_mulVec, transpose_revM]; exact h u
  · simp
  · intro u
    apply ext4 <;> simp [rev]

theorem filterRaw_shiftT (σ : V 4) (t : ℝ) (hc : Continuous g)
    (h : ∀ x, g (shiftT t x) = g x) (x : V 4) :
    filterRaw T σ g (shiftT t x) = filterRaw T σ g x := by
  apply filterRaw_covariant T (.refl ..) .id (fun _ => rfl) hc hc
  intro u _
  change g (_ + σ * u) = g _
  rw [shiftT_eq_add_smul, add_right_comm, ← shiftT_eq_add_smul, h]

theorem filterRaw_symm (σ : V 4) (hc : Continuous g)
    (h : ∀ x, (g x).IsSymm) (x : V 4) :
    (filterRaw T σ g x).IsSymm := by
  let L : Mat 4 4 →ₗ[ℝ] Mat 4 4 := (transposeLinearEquiv ..).toLinearMap
  have eq : (fun x => L (g x)) = g := funext h
  exact congrFun (eq ▸ (filterRaw_map T σ L hc).symm) x

end

/-! ## Projection -/

open scoped Real
open intervalIntegral

/-- Time-stationarize. -/
@[expose] def freezeT (g : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  g (shiftT (-(x 0)) x)

/-- Average over rotations. -/
def averageRot (g : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  (2*π)⁻¹ • ∫ z in 0..(2*π), (rotM z)ᵀ * g (rot z x) * rotM z

/-- Average with reverse image. -/
@[expose] def averageRev (g : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  (2 : ℝ)⁻¹ • (g x + revM * g (rev x) * revM)

@[expose] def averageSym (g : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  (2 : ℝ)⁻¹ • (g x + (g x)ᵀ)

/-- Successively impose the symmetries. -/
@[expose] def stationaryAverage (g : V 4 → Mat 4 4) : V 4 → Mat 4 4 :=
  averageSym (averageRev (averageRot (freezeT g)))

theorem continuous_freezeT (hc : Continuous g) : Continuous (freezeT g) := by
  unfold freezeT
  simp only [shiftT_eq_add_smul]
  exact hc.comp (continuous_id.add ((continuous_apply 0).neg.smul continuous_const))

private def orbit (g : V 4 → Mat 4 4) (x : V 4) (z : ℝ) : Mat 4 4 :=
  (rotM z)ᵀ * g (rot z x) * rotM z

private lemma continuous_orbit (hc : Continuous g) :
    Continuous (Function.uncurry (orbit g)) := by
  have M : Continuous rotM := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [rotM] <;> fun_prop
  have A := M.comp (continuous_snd (X := V 4))
  have B := (contDiff_rot (k := 0) contDiff_snd contDiff_fst).continuous
  exact (A.matrix_transpose.matrix_mul (hc.comp B)).matrix_mul A

theorem continuous_stationaryAverage (hc : Continuous g) :
    Continuous (stationaryAverage g) := by
  have a : Continuous (averageRot (freezeT g)) :=
    (continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume)
      (continuous_orbit (continuous_freezeT hc)) 0 (2*π)).const_smul (2*π)⁻¹
  have b : Continuous (averageRev (averageRot (freezeT g))) :=
    let r : Continuous (fun _ : V 4 => revM) := continuous_const
    (a.add ((r.matrix_mul (a.comp (contDiff_rev (k := 0)).continuous)).matrix_mul r)).const_smul
      (2 : ℝ)⁻¹
  exact (b.add b.matrix_transpose).const_smul (2 : ℝ)⁻¹

theorem freezeT_still (x : V 4) : StationaryAt (freezeT g) x := by
  intro t
  unfold freezeT
  rw [← shiftT_add]
  congr 2
  simp [shiftT]

private lemma toric_rot (hc : Continuous g) (ht : ∀ x, StationaryAt g x) (x : V 4) :
    ToricAt (averageRot g) x := by
  constructor
  · intro t
    unfold averageRot
    simp only [rot_shiftT, ht _ t]
  · intro z
    let L := (conjugate (rotM z)).toContinuousLinearMap
    have aux (t : ℝ) : orbit g (rot z x) t = L (orbit g x (z+t)) := by
      rw [add_comm z t]
      have eq : rotM z * (rotM z)ᵀ = 1 := by simp [← rotM_add]
      change _ = rotM z * _ * (rotM z)ᵀ
      unfold orbit
      rw [rot_add, rotM_add, transpose_mul]
      simp only [← mul_assoc]
      rw [eq, one_mul, mul_assoc _ (rotM z), eq, mul_one]
    have per : Function.Periodic (orbit g x) (2*π) := by
      intro t
      simp [orbit, rotM, rot]
    have cont := (continuous_orbit hc).comp (show Continuous (fun t : ℝ => (x,z+t)) from
        continuous_const.prodMk (continuous_const.add continuous_id))
    simp only [Function.comp_def, Function.uncurry] at cont
    change (2*π)⁻¹ • (∫ t in 0..(2*π), orbit g (rot z x) t) = L _
    simp only [aux]
    erw [L.intervalIntegral_comp_comm (cont.intervalIntegrable ..), integral_comp_add_left,
      add_zero, per.intervalIntegral_add_eq z 0, zero_add, ← map_smul]
    rfl

private lemma braid (z : ℝ) : revM * rotM (-z) = rotM z * revM := by
  apply Matrix.ext_of_mulVec_single
  intro i
  simp only [← mulVec_mulVec, revM_mulVec, rotM_mulVec, rev_rot, neg_neg]

private lemma toric_rev (ht : ∀ x, ToricAt g x) (x : V 4) : ToricAt (averageRev g) x := by
  constructor
  · intro t
    unfold averageRev
    rw [(ht x).time, rev_shiftT, (ht (rev x)).time]
  · intro z
    unfold averageRev
    rw [(ht x).axial, rev_rot, (ht (rev x)).axial]
    have b := congrArg Matrix.transpose (braid z)
    simp only [transpose_mul, transpose_revM] at b
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, ← mul_assoc]
    rw [braid]
    simp only [mul_assoc, b]

private lemma toric_sym (ht : ∀ x, ToricAt g x) (x : V 4) : ToricAt (averageSym g) x := by
  constructor
  · intro t
    unfold averageSym
    rw [(ht x).time]
  · intro z
    unfold averageSym
    rw [(ht x).axial]
    simp [mul_add, add_mul, mul_assoc]

theorem toric_stationaryAverage (hc : Continuous g) (x : V 4) :
    ToricAt (stationaryAverage g) x :=
  toric_sym (toric_rev (toric_rot (continuous_freezeT hc) freezeT_still)) x

private lemma avg_rev (x : V 4) : ReversibleAt (averageRev g) x := by
  unfold ReversibleAt averageRev
  simp [mul_add, add_mul, ← mul_assoc]
  simp [mul_assoc, add_comm]

private lemma sym_rev (h : ∀ x, ReversibleAt g x) (x : V 4) :
    ReversibleAt (averageSym g) x := by
  unfold ReversibleAt averageSym
  rw [h]
  simp [mul_add, add_mul, mul_assoc]

theorem rev_stationaryAverage (x : V 4) : ReversibleAt (stationaryAverage g) x :=
  sym_rev avg_rev x

private lemma avg_sym (x : V 4) : (averageSym g x).IsSymm := by
  simp [Matrix.IsSymm, averageSym, add_comm]

theorem sym_stationaryAverage (x : V 4) : (stationaryAverage g x).IsSymm :=
  avg_sym x

/-- Estimate to check approximation on a rotation-invariant region. -/
theorem averageRot_error (hc : Continuous g) (x : V 4) (v : Mat 4 4) :
    ∃ z ∈ Set.Icc 0 (2*π),
      ‖averageRot g x - v‖ ≤ ‖(rotM z)ᵀ * g (rot z x) * rotM z - v‖ := by
  have h := (continuous_orbit hc).comp (show Continuous (fun z : ℝ => (x,z)) from
    continuous_const.prodMk continuous_id)
  simp only [Function.comp_def, Function.uncurry] at h
  have p : 0 < 2*π := by positivity
  obtain ⟨z,hz,max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr p.le)
    (h.sub (continuous_const (y := v))).norm.continuousOn
  refine ⟨z,hz,?_⟩
  change _ ≤ ‖orbit g x z - v‖
  have e : (2*π) • (averageRot g x - v) = ∫ t in 0..(2*π), orbit g x t - v := by
    rw [integral_sub (h.intervalIntegrable ..) intervalIntegrable_const,
      integral_const, sub_zero, smul_sub, averageRot, smul_inv_smul₀ p.ne']
    rfl
  have b : ‖(2*π) • (averageRot g x - v)‖ ≤ ‖orbit g x z - v‖ * |2*π - 0| := by
    rw [e]
    apply norm_integral_le_of_norm_le_const
    intro y hy
    rw [Set.uIoc_of_le p.le] at hy
    exact max ⟨hy.1.le, hy.2⟩
  rw [norm_smul, Real.norm_eq_abs, sub_zero, abs_of_pos p, mul_comm] at b
  exact le_of_mul_le_mul_right b p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ax
