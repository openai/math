module
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecService
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Gauged
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Linear
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Eval
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts

/-! Transfer geometric rules for section tests through gauge operators. -/

namespace OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp

open Sheet C11EC AG

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I : Type} [Fintype I]
variable [PathFacts] (P : GaugeOp W I)

theorem rows_mem {S : Finset Γ} [DecidableEq (↥S)] {L q}
    (h : IsTwist L q) (hq : 0 < q) (a : I → Γ) (w : I → ℤ) :
    Mat.rows (fun x : S => pathRow a w L q x)
      ∈ (pathVB a w L q).hom (Bundle.lines (fun x : S => torLine (pathT a w x))) :=
  Bundle.mem_lines_right.mpr (fun x => PathFacts.pathRow_mem h hq a w x)

theorem mulSec {L q L' q'} (h : IsTwist L q) (hq : 0 < q)
    (h' : IsTwist L' q') (hq' : 0 < q')
    {u} (hu : u ∈ code (L'-L)) (a w) (S : Finset Γ) [DecidableEq (↥S)] :
    (W.mtrx (Matrix.diagonal (fun x : S => u x))).map (P.sec a w L q S) ≤ P.sec a w L' q' S := by
  obtain ⟨f,hf,hr⟩ := PathFacts.pathRow_mul h hq h' hq' a w hu
  rw [sec, sec, ← Arr.im_comp]
  have key := P.gaugedArr_mul (P.frame_spec _) (P.frame_spec _) hf
    (rows_mem (S := S) h' hq' a w)
  apply le_trans _ ((congrArg Arr.im key).le.trans (Arr.im_comp_le_im ..))
  apply le_of_eq
  rw [secArr, gaugedArr, gaugedArr, ← W.opMat_algebraMap,
    ← W.opMat_mul, Matrix.diagonal_map (map_zero _)]
  apply congrArg (fun m => (W.opMat m).im)
  ext x j : 1
  rw [Matrix.diagonal_mul, ← Algebra.smul_def]
  simp only [gaugedMat, Matrix.of_apply, hr]
  rw [P.mat_smul (P.frame_spec _) (P.baseMat_spec _) (PathFacts.pathRow_mem h hq a w x),
    Matrix.smul_apply, mul_smul_comm]

theorem colSec {L q} (h : IsTwist L q) (hq : 0 < q)
    {u} (hu : u ∈ code L) (a) (S : Finset Γ) :
    (W.col (fun x : S => u x)).im ≤ P.sec a 0 L q S := by
  classical
  obtain ⟨f,hf,hr⟩ := PathFacts.pathRow_zero h hq a hu
  have key := P.gaugedArr_mul (P.baseMat_spec a) (P.frame_spec _) hf
    (rows_mem (S := S) h hq a 0)
  apply le_trans _ ((congrArg Arr.im key).le.trans (Arr.im_comp_le_im ..))
  apply le_trans _ (Arr.im_comp_le_im _ (W.opCol (fun _ : Unit => ((P.gauge a)⁻¹).val)))
  rw [← W.opCol_algebraMap, gaugedArr, ← W.opCol_mulVec]
  apply le_of_eq
  apply congrArg (fun v => (W.opCol v).im)
  funext x
  have hz : pathT a 0 x = a := by ext i : 1; simp [pathT]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, gaugedMat, Matrix.of_apply, hr, hz]
  rw [P.mat_smul (P.baseMat_spec _) (P.baseMat_spec _) (Bundle.one_mem _),
    P.mat_one (P.baseMat_spec _), Matrix.smul_apply]
  change _ = _ * (_ • ((1 : Matrix Unit Unit W.End) () ())) * _
  rw [Matrix.one_apply_eq, mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv,
    Algebra.algebraMap_eq_smul_one]

theorem surfPath (P : GaugeOp W (Fin 2))
    {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B)
    (a : Tor2) (w : BVec) (hw : IsCoprime (w 0) (w 1))
    {S : Finset Tor2} {T : Finset Γ} (t : T → S) (ht : ∀ x : T, (t x).val = pathT a w x) :
    let U := (W.sel t).map (P.surfSec L B S)
    let V := P.sec a w (L.pull (path a w)) (qval B w) T
    U ≤ V ∧ (BinPos (B - outer (perp w)) → U = V) := by
  classical
  dsimp only [surfSec, sec, surfSecArr, secArr]
  obtain ⟨f,hf,hm,hr⟩ := PathFacts.surfRow_path h hp a w hw
  have hq := hp.qval_pos h.symm (show w ≠ 0 by rintro rfl; simp [IsCoprime] at hw)
  have hs := rows_mem (S := T) (h.pull_path a w) hq a w
  have selG (e) :
      W.sel t ⊚ P.gaugedArr (fun x : S => x.val) e (fun x => surfRow L B x) =
      P.gaugedArr (fun x : T => pathT a w x) e
        (fun x => pathRow a w (L.pull (path a w)) (qval B w) x * f) := by
    simp_rw [hr, ← ht]
    exact W.sel_opMat ..
  rw [← Arr.im_comp, selG]
  constructor
  · rw [P.gaugedArr_mul (P.frame_spec _) (P.frame_spec _) hf hs]
    exact Arr.im_comp_le_im ..
  · exact fun hb => P.im_gaugedArr_mul (P.frame_spec _) (P.frame_spec _) hf hs (hm hb)

public theorem secService : SecService where
  sec P := {
    mono_secArr := by
      classical
      intro L q h hq a w S hS
      exact P.mono_gaugedArr (P.frame_spec _) (rows_mem h hq a w)
        (PathFacts.pathRows_left h hq a w hS)
    sec_full := by
      classical
      intro L q h hq a w S hS
      exact (P.epi_gaugedArr (P.frame_spec _) (rows_mem h hq a w)
        (PathFacts.pathRows_right h hq a w hS)).im
    mul_sec := mulSec P
    col_sec := colSec P
  }
  surf P := {
    mono_surfSecArr := by
      classical
      intro L B h hp S S₁ S₂ h₁ h₂ hS
      exact P.mono_gaugedArr (P.frame_spec _)
        (Bundle.mem_lines_right.mpr (fun x => PathFacts.surfRow_mem h hp x))
        (PathFacts.surfRows_left h hp h₁ h₂ hS)
    surf_path := surfPath P
  }

end OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp
