module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISwingMirror
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar

/-!
# Cylinder reflections

Verify action-variable reflection API from polynomial spatial
transformations. For commutator classes use covariance, not plain
composition (a reflection need not be a pseudodifferential operator).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
noncomputable section

section
open scoped Extensions.Matrix

open RM Ultra Micro MeasureTheory Matrix
open scoped FastInstances FastInstances.Normed
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

variable [BaseAPI] {I : Type} [Fintype I]

section pure
variable [Period]

omit [BaseAPI] [Period] in
lemma inversion_fn :
    Reflection.inversion.map = fun x => ESU.opposite (ESU.mirror x) :=
  funext fun p => congrArg (fun q => (p.1, q))
    (Subtype.ext (neg_neg (p.2⁻¹).1).symm)

lemma flip_rep (r : Reflection) {u : CField I} {f} (hf : CRep u f) :
    CRep (flipOp r u) (fun p => f (r.map p)) := by
  cases r
  · exact hf.mirror
  · rw [flipOp_inversion, ← mirrorOp_oppositeOp, rowFin_mirrorOp.mul_ap, inversion_fn]
    exact hf.opposite.mirror

lemma flip_mat (r : Reflection) {F : ESU → Matrix I I ℂ}
    (h : MemLp F 2 cylVol) :
    flipOp r ⊚ matrixOp F = matrixOp (fun p => F (r.map p)) ⊚ flipOp r := by
  have hi := h.integrable one_le_two
  cases r
  · exact mirrorOp_matrixOp hi
  · have ho : MemLp (fun p => F (ESU.opposite p)) 2 cylVol :=
      h.comp_measurePreserving ((MeasurePreserving.id timeVol).prod S3.area_mp_neg)
    have co : (oppositeOp (I := I)).ColFin := by
      rw [oppositeOp_diag]; exact .diag _
    rw [flipOp_inversion, ← mirrorOp_oppositeOp, inversion_fn, rowFin_mirrorOp.mul_assoc,
      oppositeOp_matrixOp hi, ← rowFin_mirrorOp.mul_assoc,
      mirrorOp_matrixOp (ho.integrable one_le_two), co.mul_assoc]
end pure

variable [DecidableEq I] {d : ℕ} {M : S3 → Matrix I I ℂ}

namespace Swing
section
variable [Period]

lemma memLp_cyl (h : Swing M d) {p} : MemLp (fun p => M p.2) p cylVol :=
  memLp_cylVol (h.smooth.continuous.comp continuous_snd)

lemma row_cyl (h : Swing M d) : (matrixOp (fun p => M p.2)).RowFin := by
  rw [matrixOp_space h.integrable]
  exact rowFin_fiberOp.mpr (fun _ => h.rowFin_smatrixOp)

lemma pull_rep (h : Swing M d) (r : Reflection) {u f} (hf : CRep u f) :
    CRep (pullOp r M u) (fun p => M p.2 *ᵥ f (r.map p)) := by
  rw [pullOp_eq h.integrable, h.row_cyl.mul_ap]
  exact (flip_rep r hf).mat (fun _ => rfl) h.memLp_cyl

lemma pull_intertwine (h : Swing M d) (r : Reflection)
    {F G : ESU → Matrix I I ℂ} (hf : MemLp F 2 cylVol) (hg : MemLp G 2 cylVol)
    (he : ∀ p, M p.2 * F (r.map p) = G p * M p.2) :
    pullOp r M ⊚ matrixOp F = matrixOp G ⊚ pullOp r M := by
  have hf' : MemLp (fun p => F (r.map p)) 2 cylVol :=
    hf.comp_measurePreserving (cylVol_reflection r)
  rw [pullOp_eq h.integrable, h.row_cyl.mul_assoc, flip_mat r hf, ← h.row_cyl.mul_assoc,
    ← (colFin_flipOp _).mul_assoc, matrixOp_mul_matrixOp h.memLp_cyl hf',
    matrixOp_mul_matrixOp hg h.memLp_cyl, funext he]

lemma pull_scalar (h : Swing M d) (r : Reflection) {f} (hf : MemLp f 2 cylVol) :
    pullOp r M ⊚ scalarOp f = scalarOp (fun p => f (r.map p)) ⊚ pullOp r M := by
  rw [scalarOp_eq, scalarOp_eq]
  let L : ℂ →L[ℂ] Matrix I I ℂ := LinearMap.toContinuousLinearMap scalarMat
  have hm : MemLp (fun p => scalarMat (I := I) (f p)) 2 cylVol :=
    L.comp_memLp' hf
  apply h.pull_intertwine r hm (hm.comp_measurePreserving (cylVol_reflection r))
  intro p
  simp only [Function.comp_apply]
  rw [scalarMat_eq, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]

end

variable [Swap I]

lemma pull_cbar (h : Swing M d) (hs : ∀ x i j, M x (Swap.rev i) (Swap.rev j) = M x i j)
    (r : Reflection) : cbarMat (pullOp r M) = pullOp r M := by
  let : Period := ⟨1, le_rfl⟩
  have ht : pullOp r M ⊚ swapOp = swapOp ⊚ pullOp r M := by
    rw [swapOp_eq]
    apply h.pull_intertwine r (memLp_cylVol continuous_const)
      (memLp_cylVol continuous_const)
    intro p
    ext i j : 2
    rw [mul_apply, mul_apply, Swap.dot_matrix, Swap.matrix_dot i (fun k => M p.2 k j),
      ← hs, Swap.involutive]
  rw [cbarMat_eq, h.bar_pullOp, ht]
  apply MatOp.ext
  intro q p
  rw [swapOp_mul_get, swapOp_mul_get]
  simp only [Swap.involutive, Prod.mk.eta]

end Swing

attribute [local instance_reducible] Lane.wt Lane.dom

section
variable [HPeriod]

omit [BaseAPI] [Fintype I] [DecidableEq I] in
lemma flip_shift (r : Reflection) (i : Lane) :
    Shift .base 1 0 i i (flipOp (I := I) r) := by
  refine ⟨fun s => ?_⟩
  rw [add_zero]
  refine RMB.of_mbd (.of_forall ?_)
  intro
  apply mbd_flipOp
  cases i
  · exact radial_full _
  · exact radial_temp _

omit [BaseAPI] in
lemma Swing.coef [RoughAPI] (h : Swing M d) :
    Coeff .base 1 (fun p => M p.2) :=
  .of_spatial h.smooth

lemma Swing.shift [RoughAPI] (h : Swing M d) (r : Reflection) (i : Lane) :
    Shift .base 1 0 i i (pullOp r M) := by
  have a := (h.coef.rough_matrixOp (i := i)).shift
  have s : Shift .base 1 0 i i (matrixOp (fun p => M p.2) ⊚ flipOp r) := by
    simpa only [add_zero, mul_one] using a.mul (flip_shift r i)
  exact s.congr (.of_forall (pullOp_eq h.integrable _).symm)

variable [SeamAPI]

omit [DecidableEq I] in
lemma flip_conorm (r : Reflection) {x : Hy (CField I)} (hx : Conorm x) :
    Conorm (flipOp r x) := by
  cases r
  · exact hx.mirror
  · rw [flipOp_inversion, ← mirrorOp_oppositeOp]
    have he (u) : (mirrorOp (I := I) ⊚ oppositeOp) u = mirrorOp (oppositeOp u) :=
      rowFin_mirrorOp.mul_ap ..
    simp only [he]
    exact hx.opposite.mirror

lemma Swing.conorm [RoughAPI] (h : Swing M d) (r : Reflection)
    {x : Hy (CField I)} (hx : Conorm x) : Conorm (pullOp r M x) := by
  apply Conorm.congr ((h.coef.rough_matrixOp (i := .T)).ready.ap (flip_conorm r hx))
  refine .of_forall ?_
  intro
  rw [pullOp_eq h.integrable, h.row_cyl.mul_ap]

end

variable [SeamAPI] [RoughAPI]

section
variable [HPeriod] {J : Type} [Fintype J]
variable {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane} {X : Hy (COp I J)}

omit [DecidableEq I] in
lemma flip_rough (r : Reflection) (h : Rough b A m i j X) :
    Rough b A m i j (flipOp r ⊚ X ⊚ flipOp r) := by
  cases r
  · exact h.mirror
  · apply h.mirror.opposite.congr
    refine .of_forall ?_
    have co : (oppositeOp (I := I)).ColFin := by rw [oppositeOp_diag]; exact .diag _
    have ro : (oppositeOp (I := J)).RowFin := by rw [oppositeOp_diag]; exact .diag _
    intro
    rw [co.mul_assoc, co.mul_assoc, mirrorOp_oppositeOp, ← ro.mul_assoc,
      flipOp_inversion, flipOp_inversion]

variable [DecidableEq J] [Swap I] [Swap J]

omit [SeamAPI] [RoughAPI] [HPeriod] in
lemma row_factor [Period] {F R} (h : MirrorAction (I := I) d F R) (r : Reflection) :
    (matrixOp (fun p => F r p.2)).RowFin := by
  have n := (h.rowFin r).mul (rowFin_flipOp (I := I) r)
  rwa [h.factor, (colFin_flipOp _).mul_assoc, flipOp_mul_self, MatOp.mul_one] at n

lemma mirror_rough {F R} (hR : MirrorAction (I := I) d F R)
    {e G S} (hS : MirrorAction (I := J) e G S)
    (r : Reflection) (h : Rough b A m i j X) :
    Rough b A m i j (S r ⊚ X ⊚ R r) := by
  have a := ((hR.coef r).mono_budget (Budget.base_le b)).rough_matrixOp (i := i)
  have c := ((hS.coef r).mono_budget (Budget.base_le b)).rough_matrixOp (i := j)
  have q := c.mul (flip_rough r (h.mul a))
  simp only [mul_one, one_mul, add_zero, zero_add] at q
  apply q.congr
  refine .of_forall ?_
  intro
  rw [(colFin_flipOp _).mul_assoc, ← hR.factor, ← (row_factor hS r).mul_assoc, ← hS.factor]

end

variable [GalaxyAPI] [Swap I]

lemma mk_mirror {F : Reflection → S3 → Matrix I I ℂ}
    (h : ∀ r, Swing (F r) d) (hcomm : SwingComm F)
    (hs : ∀ r x i j, F r x (Swap.rev i) (Swap.rev j) = F r x i j) :
    MirrorAction d F (fun r => pullOp r (F r)) where
  fiber_inv r := (h r).inv r
  fiber_adj r := (h r).adjoint r
  fiber_bar r q i j := by rw [hs]; exact (h r).star q i j
  factor r := pullOp_eq (h r).integrable r
  via_coeff r _ hf := pullOp_coeff (h r).smooth.continuous hf r
  rep r _ _ hf := (h r).pull_rep r hf
  rowFin r := (h r).rowFin_pullOp r
  colFin r := (h r).colFin_pullOp r
  support r := (h r).band_pullOp r
  dag r := (h r).dag_pullOp r
  bar r := (h r).pull_cbar (hs r) r
  cbar_ap r v := by
    rw [← cbarMat_ap_cbar (.of_rowFin ((h r).rowFin_pullOp r)), (h r).pull_cbar (hs r)]
  sq r := (h r).sq_pullOp r
  inv r v := by
    rw [← ((h r).rowFin_pullOp r).mul_ap, (h r).sq_pullOp, MatOp.one_ap]
  comm r s := (h r).comm_pullOp (h s) r s (hcomm r s)
  mbd r := (h r).mbd_pullOp r
  scalar r _ hf := (h r).pull_scalar r hf
  coef r := (h r).coef
  shift r := (h r).shift r
  conorm r := (h r).conorm r
  deep r := deep_spatial (spullOp r (F r))

open ReflectionAPI

public theorem makeMirrorOK [ReflectionAPI] : MirrorOK where
  state := mk_mirror (fun r => swing (viaState_unit r))
    (swingComm viaState_unit viaState_comm) (fun _ _ _ _ => rfl)
  phase := mk_mirror (fun r => swing (viaPhase_unit r))
    (swingComm viaPhase_unit viaPhase_comm) (fun _ _ _ _ => rfl)
  conn := mk_mirror (fun r => (swing (viaConn_unit r)).mono (by decide))
    (swingComm viaConn_unit viaConn_comm) (fun _ _ _ _ => rfl)
  wave := by
    rw [funext reflectWave_eq]
    exact mk_mirror (fun _ => viaWave_swing) viaWave_swing.comm (fun _ => viaWave_Swap)
  turn h hi := mk_mirror (fun _ => swing h) (swing h).comm (fun _ _ _ _ => by rw [hi, hi])
  rough hR _ _ hS r := mirror_rough hR hS r

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makeMirrorOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
