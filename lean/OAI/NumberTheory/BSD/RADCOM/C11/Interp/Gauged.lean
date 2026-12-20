module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Sec
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Sigma
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.EvalExact
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Sums
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.HomExtra

/-! Gauged evaluation on a list of sites. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp

open Sheet C11EC AG
open Matrix (diagonal)

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I : Type} [Fintype I]
variable (P : GaugeOp W I)

variable {J : Type} [Fintype J]

section

variable {S : Type*} [Finite S]
  (t : S → I → Γ) (e : Matrix J J P.aff.Fn) (row : S → Matrix Unit J (mp I).Fn)

theorem gaugedArr_on : P.gaugedArr t e row :ₒ W.cols J ⟶ W.cols S := ⟨rfl,rfl⟩

@[simp] theorem src_gaugedArr : (P.gaugedArr t e row).src = W.cols J := rfl
@[simp] theorem tgt_gaugedArr : (P.gaugedArr t e row).tgt = W.cols S := rfl

/-- Columnwise gauge isomorphism. -/
@[expose] def gaugeCols : C.Arr :=
  (W.colsStack S).diag (W.colsStack S) (fun x => P.arrow (t x))

theorem gaugeCols_on : P.gaugeCols t :ₒ W.cols S ⟶ W.cols S := ⟨rfl,rfl⟩

theorem iso_gaugeCols : (P.gaugeCols t).Iso :=
  (Stack.iso_diag_iff _ _ (fun _ => Ob.Hom.on _)).mpr (fun _ => Ob.Hom.iso_coe_unit _)

end

variable {S : Type} [Fintype S] [DecidableEq S]

section

variable (t : S → I → Γ) (e : Matrix J J P.aff.Fn) (row : S → Matrix Unit J (mp I).Fn)

theorem base_lines :
    P.Frame (Bundle.lines (fun x => torLine (t x))) (diagonal (fun x => P.base (t x))) :=
  P.frame_lines (fun x => P.base_spec (t x))

theorem gaugedMat_eq :
    P.gaugedMat t e row =
      diagonal (fun x => (P.gauge (t x) : W.End)) *
        P.mat e (diagonal (fun x => P.base (t x))) (Mat.rows row) := by
  ext x j : 1
  have h := Matrix.ext_iff.mpr
    (P.row_mat_lines (fun i => (P.base_spec (t i)).unit) e (Mat.rows row) x) () j
  rw [Matrix.diagonal_mul]
  exact congrArg ((P.gauge (t x) : W.End) * ·) h.symm

theorem gaugedArr_eq :
    P.gaugedArr t e row =
      P.gaugeCols t ⊚ P.arr (W.colsStack J) (W.colsStack S)
        e (diagonal (fun x => P.base (t x))) (Mat.rows row) := by
  rw [gaugedArr, P.gaugedMat_eq, W.opMat_mul, W.opMat_diagonal]
  rfl

end

variable [DecidableEq J] {V : Bundle (mp I) J}
variable {t : S → I → Γ} {e : Matrix J J P.aff.Fn} {row : S → Matrix Unit J (mp I).Fn}

theorem mono_gaugedArr (he : P.Frame V e)
    (h : Mat.rows row ∈ V.hom (Bundle.lines (fun x => torLine (t x))))
    (hm : Mat.SplitMono (Mat.rows row)) :
    (P.gaugedArr t e row).Mono := by
  rw [P.gaugedArr_eq]
  exact (P.iso_gaugeCols t).mono.comp
    (P.arr_mono (fun _ => rfl) (fun _ => rfl) he (P.base_lines t) h hm) rfl

theorem epi_gaugedArr (he : P.Frame V e)
    (h : Mat.rows row ∈ V.hom (Bundle.lines (fun x => torLine (t x))))
    (hm : Mat.SplitEpi (Mat.rows row)) :
    (P.gaugedArr t e row).Epi := by
  rw [P.gaugedArr_eq]
  exact (P.iso_gaugeCols t).epi.comp
    (P.arr_epi (fun _ => rfl) (fun _ => rfl) he (P.base_lines t) h hm) rfl

theorem gaugedArr_mul {K : Type} [Fintype K] [DecidableEq K]
    {U : Bundle (mp I) K} {d : Matrix K K P.aff.Fn} {f : Matrix J K (mp I).Fn}
    (hd : P.Frame U d) (he : P.Frame V e) (hf : f ∈ U.hom V)
    (h : Mat.rows row ∈ V.hom (Bundle.lines (fun x => torLine (t x)))) :
    P.gaugedArr t d (fun x => row x * f) =
      P.gaugedArr t e row ⊚ P.arr (W.colsStack K) (W.colsStack J) d e f := by
  rw [P.gaugedArr_eq, P.gaugedArr_eq, ← Mat.rows_mul, Arr.comp_assoc]
  exact congrArg (P.gaugeCols t ⊚ ·)
    (P.arr_mul (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hd he (P.base_lines t) hf h)

theorem im_gaugedArr_mul {K : Type} [Fintype K] [DecidableEq K]
    {U : Bundle (mp I) K} {d : Matrix K K P.aff.Fn} {f : Matrix J K (mp I).Fn}
    (hd : P.Frame U d) (he : P.Frame V e) (hf : f ∈ U.hom V)
    (h : Mat.rows row ∈ V.hom (Bundle.lines (fun x => torLine (t x)))) (hm : Mat.SplitEpi f) :
    (P.gaugedArr t d (fun x => row x * f)).im = (P.gaugedArr t e row).im := by
  rw [P.gaugedArr_mul hd he hf h]
  exact (P.arr_epi (fun _ => rfl) (fun _ => rfl) hd he hf hm).im_comp rfl

theorem im_gaugedArr_congr {d : Matrix J J P.aff.Fn}
    (hd : P.Frame V d) (he : P.Frame V e)
    (h : Mat.rows row ∈ V.hom (Bundle.lines (fun x => torLine (t x)))) :
    (P.gaugedArr t d row).im = (P.gaugedArr t e row).im := by
  simpa only [Matrix.mul_one] using P.im_gaugedArr_mul hd he V.one_mem h (.of_unit isUnit_one)

end OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp
