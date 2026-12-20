module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic

/-!
# Linearity and grading
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet
variable {C : Sheet} {γ : Type} [Finite γ] {f g : C.Fil γ}
    {K : Type*} [Field K] [C.Linear K]

namespace Sheet.Fil

theorem Valid.over_sca (hf : f.Valid) (k : K) :
    f.Over f (f.base.sca k) (f.gr.sca k) := by
  refine hf.over_of_inc hf (Ob.sca_on ..) (Ob.sca_on ..)
    (k := fun i => (f.stack.part i).sca k) (fun i => ?_) (fun i => ?_)
  · rw [← hf.obj, ← hf.host i]
    have h := hf.cell i
    refine ⟨h, h, Ob.sca_on .., Ob.sca_on ..,
      (f.cell i).mid.sca k, Ob.sca_on .., ?_, ?_⟩
    · rw [Arr.sca_comp k h.i.tgt, Arr.comp_sca k h.i.src]
    · rw [Arr.sca_comp k h.p.tgt, Arr.comp_sca k h.p.src]
  · rw [Arr.sca_comp k (f.stack.inc_on i).tgt, Arr.comp_sca k (f.stack.inc_on i).src]

theorem Over.smul {x y : C.Arr} (h : f.Over g x y) (k : K) :
    f.Over g (k • x) (k • y) := by
  rw [← Arr.sca_comp k h.arr.tgt, ← Arr.sca_comp k h.gr.tgt]
  exact (h.tgt.over_sca k).comp h

namespace Valid
variable (hf : f.Valid) {ι κ : Type*} [Finite ι] [Finite κ]
include hf

theorem over_mtrx (M : Matrix κ ι K) :
    (f.cols ι).Over (f.cols κ) (f.base.mtrx M) (f.gr.mtrx M) :=
  (hf.cols_spec ι).toBundle.over_mat (hf.cols_spec κ).toBundle
    (fun j i => hf.over_sca (M j i))

theorem over_row (u : ι → K) :
    (f.cols ι).Over f (f.base.row u) (f.gr.row u) :=
  (hf.cols_spec ι).toBundle.over_desc hf (fun i => hf.over_sca (u i))

theorem over_col (u : ι → K) :
    f.Over (f.cols ι) (f.base.col u) (f.gr.col u) :=
  (hf.cols_spec ι).toBundle.over_lift hf (fun i => hf.over_sca (u i))

end Valid
end Sheet.Fil

namespace Chart.GradeLink
variable [C.Length] {W V : C.Ob} {d : Chart W.columnShell ℝ}
    {c : Chart V.columnShell ℝ} {s : γ → ℝ}

theorem integral_sca (h : GradeLink f d s c) (hd : d.Law) {k : K}
    (hi : d.Integral W.oneCol W.oneCol (W.sca k)) :
    c.Integral V.oneCol V.oneCol (V.sca k) := by
  apply h.integral hd h.one h.one hi
  rw [← h.base, ← h.gr]
  exact h.filters.valid.over_sca k

end Chart.GradeLink
end OAI.NumberTheory.BSD.RADCOM
