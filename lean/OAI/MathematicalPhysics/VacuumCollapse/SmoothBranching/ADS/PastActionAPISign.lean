module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGraph

/-!
# The sense involution

Elementary algebra of `senseOp`. Also, a useful way to take a
block-diagonal principal symbol given exact commutation (by symmetrizing)
and thus check boundedness on X.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

section
namespace RM
open scoped Extensions.Matrix

open Ultra Micro

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [JointAPI]

theorem senseOp_diag :
    senseOp = MatOp.diag (fun p => p.2.1.val) := by
  rw [senseOp, csp_eq]
  exact cjoint_right _

theorem senseCut_diag (s : Sense) :
    senseCut s = MatOp.diag (fun p => if p.2.1 = s then 1 else 0) := by
  rw [senseCut, spectralCut, csp_eq]
  convert cjoint_right (fun s' _ _ => if s' = s then 1 else 0) using 2
  funext s' _ _ _
  congr

theorem senseOp_ap (x : Wave) (p) : senseOp x p = p.2.1.val * x p := by
  rw [senseOp_diag, MatOp.diag_ap]

theorem senseOp_sq : senseOp ⊚ senseOp = 1 := by
  joint_norm
  exact cjoint_congr fun s _ _ _ _ => by cases s <;> norm_num [Sense.val]

theorem rowFin_senseOp : senseOp.RowFin := by rw [senseOp_diag]; exact .diag _

theorem colFin_senseOp : senseOp.ColFin := by rw [senseOp_diag]; exact .diag _

theorem dag_senseOp : senseOp† = senseOp := by
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => Complex.conj_ofReal _

theorem cbarMat_senseOp : cbarMat senseOp = -senseOp := by
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => by rw [Complex.conj_ofReal, Sense.val_neg, Complex.ofReal_neg]

theorem senseOp_comm_iff {T : COp WaveIx WaveIx} :
    senseOp ⊚ T = T ⊚ senseOp ↔ ∀ q p, T.get q p ≠ 0 → q.2.1 = p.2.1 := by
  rw [senseOp_diag]
  constructor
  · intro h q p ne
    have e := congrArg (fun t => t.get q p) h
    rw [MatOp.diag_mul_get, MatOp.mul_diag_get, mul_comm] at e
    have h := Complex.ofReal_injective (mul_left_cancel₀ ne e)
    revert h
    cases q.2.1 <;> cases p.2.1 <;> norm_num [Sense.val]
  · intro h
    refine MatOp.ext fun q p => ?_
    rw [MatOp.diag_mul_get, MatOp.mul_diag_get]
    by_cases he : T.get q p = 0
    · rw [he, mul_zero, zero_mul]
    · rw [h _ _ he, mul_comm]

theorem senseOp_comm_scalarOp [Period] (f : ESU → ℂ) :
    senseOp ⊚ scalarOp f = scalarOp f ⊚ senseOp := by
  classical
  apply senseOp_comm_iff.mpr
  intro q p hn
  apply congrArg Prod.fst
  by_contra he
  apply hn
  rw [scalarOp_eq, matrixOp, Modes.mop_get]
  simp only [scalarMat_apply, unit_apply, ite_eq_right he, mul_zero, zero_mul]
  exact congrFun cylWaves.cf₀.map_zero _

variable [BaseAPI]

theorem senseOp_matrixOp [Period] :
    senseOp = matrixOp (fun _ => senseDiag fun s => s.val) := by
  rw [senseOp_diag, matrixOp_const]
  refine MatOp.ext fun ⟨k, j⟩ ⟨l, i⟩ => ?_
  rw [MatOp.diag_get, MatOp.mmul_get]
  classical
  by_cases he : j = i
  · subst j; simp [senseDiag, unit_apply]
  · simp [senseDiag, unit_apply, he]

variable [SymbolAPI] [RoughAPI] [HPeriod]

theorem principal_senseOp (b : Budget) :
    Principal b 1 0 senseOp (fun _ _ => senseDiag fun s => s.val) :=
  (SymbolAPI.principal_matrixOp (.const_std (senseDiag fun s => s.val))).congr
    (.of_forall senseOp_matrixOp.symm) (.of_forall fun _ _ _ => rfl)

/-- If a smooth operator preserves sign, we can take its
principal symbol sign-diagonal. -/
theorem Smooth.exists_principal_sign {b : Budget} {A : Hy ℝ} {m : ℝ}
    {T : Hy (COp WaveIx WaveIx)}
    (ht : Smooth b A m T)
    (hs : Ev (senseOp ⊚ T = T ⊚ senseOp)) :
    ∃ a : Hy (FSym WaveIx WaveIx), Principal b A m T a ∧
      Ev (∀ p ζ, ∀ i j : WaveIx, i.1 ≠ j.1 → a p ζ i j = 0) := by
  have h := SymbolAPI.principal_extract ht
  have s := principal_senseOp b
  have h' := (s.mul h).mul s
  simp only [zero_add, add_zero, one_mul, mul_one] at h'
  have k := ((h.add h').rsmul (2⁻¹)).adjust ((Budget.Bound.const _).mul_left .rfl) le_rfl
  refine ⟨_, k.congr (hs.mono ?_) (.of_forall fun _ _ _ => rfl), .of_forall ?_⟩
  · intro _ g
    rw [g, colFin_senseOp.mul_assoc, senseOp_sq, MatOp.mul_one, ← two_smul ℝ,
      inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  · intro _ p ζ i j hij
    simp only [Pi.smul_apply, Pi.add_apply, senseDiag, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    revert hij
    cases i.1 <;> cases j.1 <;> simp [Sense.val]

end RM
end

namespace Action

open Ultra RM

variable [Request] [Design] [Scene] [Kit]
variable [JointAPI] [BaseAPI] [SymbolAPI] [RoughAPI] [GraphAPI]

theorem Steady.of_smooth {b : Budget} {A : Hy ℝ} {T : Hy (COp WaveIx WaveIx)}
    (ht : Smooth b A 0 T)
    (hs : Ev (senseOp ⊚ T = T ⊚ senseOp)) :
    Steady b A T := by
  obtain ⟨_, ha, hs⟩ := ht.exists_principal_sign hs
  exact .of_principal ha (hs.mono fun h p ζ _ => h p ζ)

theorem steady_senseOp (b : Budget) : Steady b 1 senseOp :=
  .of_smooth (principal_senseOp b).smooth (.of_forall rfl)

end Action

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
