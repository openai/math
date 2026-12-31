module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

/-!
# Reflection on packed fields

Compare the reflection of physical fields with pullback operators.
The scalar reflection operator `flipOp` has finite support in every
row and every column; `pullOp` includes in addition a fiber matrix.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open MeasureTheory
open RM Micro
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type}

/-- Scalar reflection pullback in cylinder arrays. -/
def flipOp : Reflection → COp I I
  | .wall => mirrorOp
  | .inversion => oppositeOp ⊚ mirrorOp

theorem flipOp_wall : flipOp (I := I) .wall = mirrorOp := rfl

theorem flipOp_inversion :
    flipOp (I := I) .inversion = oppositeOp ⊚ mirrorOp := rfl

theorem flipOp_fiber [BaseAPI] (r : Reflection) :
    flipOp (I := I) r = fiberOp (fun _ => sreflectOp r) := by
  cases r
  · rfl
  · exact fiberOp_mul_fiberOp fun _ => .of_colFin colFin_smirrorOp

theorem cylVol_reflection [Period] (r : Reflection) :
    MeasurePreserving r.map cylVol cylVol :=
  (MeasurePreserving.id timeVol).prod (show MeasurePreserving r.space area3 area3 from by
    cases r
    · exact S3.area_mp_mirror
    · exact S3.area_mp_inv)

/-- Reflection pullback with transformation in a real fiber. -/
abbrev turnOp {E : Type} [AddCommGroup E] [Module ℝ E]
    (d : E ≃ₗ[ℝ] (I → ℝ)) (T : S3 → E → E) (r : Reflection) : COp I I :=
  pullOp r (fun q => Pack.matrix d d (T q))

variable [BaseAPI]

theorem dag_flipOp (r : Reflection) : (flipOp (I := I) r)† = flipOp r := by
  cases r
  · rw [flipOp_wall, dag_mirrorOp]
  · rw [flipOp_inversion, MatOp.dag_mul, dag_mirrorOp, dag_oppositeOp,
      mirrorOp_oppositeOp]

theorem colFin_flipOp (r : Reflection) : (flipOp (I := I) r).ColFin := by
  cases r
  · rw [flipOp_wall]; exact colFin_mirrorOp
  · rw [flipOp_inversion, oppositeOp_diag]
    exact (MatOp.ColFin.diag _).mul colFin_mirrorOp

theorem rowFin_flipOp (r : Reflection) : (flipOp (I := I) r).RowFin := by
  rw [← dag_flipOp]
  exact (colFin_flipOp r).dag

theorem flipOp_mul_self (r : Reflection) :
    flipOp (I := I) r ⊚ flipOp r = 1 := by
  cases r
  · rw [flipOp_wall, mirrorOp_mul_self]
  · rw [flipOp_inversion]
    nth_rw 1 [← mirrorOp_oppositeOp]
    rw [← colFin_mirrorOp.mul_assoc, rowFin_mirrorOp.mul_assoc oppositeOp oppositeOp,
      oppositeOp_mul_self, MatOp.mul_one, mirrorOp_mul_self]

theorem barMat_flipOp (r : Reflection) :
    barMat (flipOp (I := I) r) = flipOp r := by
  cases r
  · rw [flipOp_wall, barMat_mirrorOp]
  · rw [flipOp_inversion, barMat_mul (.of_colFin colFin_mirrorOp), barMat_mirrorOp,
      barMat_oppositeOp]

omit [BaseAPI] in
theorem mbd_flipOp {w} (h : CRadial (I := I) w) (r : Reflection) :
    MBd w w (flipOp r) 1 := by
  cases r
  · exact mbd_mirrorOp h
  · have hr : (oppositeOp (I := I)).RowFin := by rw [oppositeOp_diag]; exact .diag _
    unfold MBd
    rw [flipOp_inversion, hr.run_mul]
    simpa only [mul_one] using (mbd_oppositeOp w).comp (mbd_mirrorOp h)

variable [Fintype I] [Period]

theorem flipOp_coeff {f : ESU → I → ℂ} (hf : Integrable f cylVol) (r : Reflection) :
    flipOp r (coeff f) = coeff (fun p => f (r.map p)) := by
  cases r
  · exact mirrorOp_coeff hf
  · have ho : Integrable (fun p => f (ESU.opposite p)) cylVol :=
      memLp_one_iff_integrable.mp <| (memLp_one_iff_integrable.mpr hf).comp_measurePreserving
        ((MeasurePreserving.id timeVol).prod S3.area_mp_neg)
    rw [flipOp_inversion, ← mirrorOp_oppositeOp, rowFin_mirrorOp.mul_ap, oppositeOp_coeff hf,
      mirrorOp_coeff ho]
    exact congrArg coeff (funext fun p => congrArg (fun x => f (p.1, x))
      (Subtype.ext (neg_neg (p.2⁻¹).1)))

variable {M : S3 → Matrix I I ℂ}

theorem pullOp_eq (hM : Integrable M area3) (r : Reflection) :
    pullOp r M = matrixOp (fun p => M p.2) ⊚ flipOp r := by
  rw [matrixOp_space hM, flipOp_fiber]
  apply Eq.symm
  apply fiberOp_mul_fiberOp
  apply compOK_fiberOp_iff.mp
  rw [← flipOp_fiber]
  exact .of_colFin (colFin_flipOp _)

theorem pullOp_coeff (hM : Continuous M) {f : ESU → I → ℂ} (hf : MemLp f 2 cylVol)
    (r : Reflection) :
    pullOp r M (coeff f) = coeff (fun p => M p.2 *ᵥ f (r.map p)) := by
  have hc : Continuous (fun p : ESU => M p.2) := hM.comp continuous_snd
  have hm := mmaps_matrixOp (memLp_cylVol hc)
  rw [pullOp_eq (hM.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    hm.mul_ap (mbd_flipOp .one _).maps (fits_coeff hf), flipOp_coeff (hf.integrable one_le_two)]
  exact matrixOp_coeff (memLp_cylVol hc) (hf.comp_measurePreserving (cylVol_reflection _))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : E ≃ₗ[ℝ] (I → ℝ)) {T : S3 → E → E}

/-- Fourier coefficients of the reflection pullback. -/
theorem pullOp_cf (ht : ∀ q, IsLinearMap ℝ (T q)) (hc : ∀ x, Continuous (fun q => T q x))
    {f} (hf : MemLp f 2 cylVol) (r : Reflection) :
    pullOp r (fun q => Pack.matrix d d (T q)) (Pack.cf d f) = Pack.cf d (r.pull T f) := by
  have hm : Continuous (fun q => Pack.matrix d d (T q)) := by
    refine continuous_matrix fun j i => ?_
    simp only [Pack.matrix_apply_enc]
    exact (continuous_apply _).comp ((Pack.continuous_enc d).comp (hc _))
  rw [Pack.cf_def, pullOp_coeff hm (Pack.memLp_enc d hf), Pack.cf_def]
  exact congrArg coeff (funext fun p => Pack.matrix_mulVec_enc d d (ht p.2) _)

theorem Turns.pullOp_cf {n} (h : Turns T n)
    {f} (hf : MemLp f 2 cylVol) (r : Reflection) :
    turnOp d T r (Pack.cf d f) = Pack.cf d (r.pull T f) :=
  Action.pullOp_cf d h.lin (fun x => (h.smooth x).continuous) hf r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
