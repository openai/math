module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Ren.Defs

/-!
# Renaming coordinates of Hermitian matrices

Use `ren` to push a finitely-supported matrix forward by a function of
axes (no injectivity required). See also `OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {ι κ γ : Type}

namespace HMat

/-- Rename row and column coordinates simultaneously. -/
def ren (A : HMat ι) (f : ι → κ) : HMat κ :=
  ⟨A.mat.ren f f, by simp⟩

@[simp] theorem mat_ren (A : HMat ι) (f : ι → κ) :
    (A.ren f).mat = A.mat.ren f f := rfl

variable {A : HMat ι} {s : Finset ι}

theorem On.ren_eq (h : A.On s) (f : ι → κ) :
    A.ren f = A.pull (QMat.selectOn s f) :=
  ext (QMat.On.ren_eq h f)

theorem ren_eq_pull [Finite ι] (A : HMat ι) (f : ι → κ) :
    A.ren f = A.pull (QMat.select f) :=
  ext (QMat.ren_eq_select _ _ _)

theorem On.ren [DecidableEq κ] (h : A.On s) (f : ι → κ) :
    (A.ren f).On (s.image f) :=
  QMat.On.ren h f

theorem On.ren_congr (h : A.On s) {f g : ι → κ} (hf : Set.EqOn f g s) :
    A.ren f = A.ren g :=
  ext (QMat.On.ren_congr h hf)

@[simp] theorem ren_id (A : HMat ι) : A.ren id = A :=
  ext (QMat.ren_id _)

@[simp] theorem ren_ren (A : HMat ι) (f : ι → κ) (g : κ → γ) :
    (A.ren f).ren g = A.ren (g ∘ f) :=
  ext (QMat.ren_ren _ f f g g)

theorem ren_pull (A : HMat ι) (M : QMat ι κ) (f : κ → γ) :
    (A.pull M).ren f = A.pull (M.renR f) := by
  apply ext
  rw [mat_ren, mat_pull, mat_pull, QMat.ren_mul, QMat.renL_mul, QMat.adj_renR]

theorem ren_push (A : HMat ι) (M : QMat κ ι) (f : κ → γ) :
    (A.push M).ren f = A.push (M.renL f) := by
  apply ext
  rw [mat_ren, mat_push, mat_push, QMat.ren_mul, QMat.renL_mul, QMat.adj_renL]

@[simp] theorem ren_add (A B : HMat ι) (f : ι → κ) :
    (A+B).ren f = A.ren f + B.ren f :=
  ext (QMat.ren_add ..)

@[simp] theorem ren_smul (r : ℝ) (A : HMat ι) (f : ι → κ) :
    (r • A).ren f = r • A.ren f :=
  ext (QMat.ren_smul ..)

def renLinear (f : ι → κ) : HMat ι →ₗ[ℝ] HMat κ where
  toFun A := A.ren f
  map_add' _ _ := ren_add ..
  map_smul' _ _ := ren_smul ..

@[simp] theorem renLinear_apply (f : ι → κ) (A : HMat ι) :
    renLinear f A = A.ren f := rfl

@[simp] theorem ren_zero (f : ι → κ) :
    (0 : HMat ι).ren f = 0 :=
  map_zero (renLinear f)

@[simp] theorem ren_neg (A : HMat ι) (f : ι → κ) :
    (-A).ren f = - A.ren f :=
  map_neg (renLinear f) A

@[simp] theorem ren_sub (A B : HMat ι) (f : ι → κ) :
    (A-B).ren f = A.ren f - B.ren f :=
  map_sub (renLinear f) A B

@[simp] theorem ren_rat_smul (q : ℚ) (A : HMat ι) (f : ι → κ) :
    (q • A).ren f = q • A.ren f :=
  map_rat_smul (renLinear f) q A

@[simp] theorem ren_sum {α : Type*} (s : Finset α) (A : α → HMat ι)
    (f : ι → κ) :
    (∑ i ∈ s, A i).ren f = ∑ i ∈ s, (A i).ren f :=
  map_sum (renLinear f) A s

end HMat

namespace QMat

open HMat

theorem sq_renR (A : QMat ι κ) (f : κ → γ) :
    (A.renR f).sq = A.sq.ren f := by
  apply HMat.ext
  rw [mat_sq, mat_ren, mat_sq, ren_mul, adj_renR]

theorem cov_renL (A : QMat ι κ) (f : ι → γ) :
    (A.renL f).cov = A.cov.ren f := by
  apply HMat.ext
  rw [mat_cov, mat_ren, mat_cov, ren_mul, adj_renL]

theorem herm_ren (A : QMat ι ι) (f : ι → κ) :
    (A.ren f f).herm = A.herm.ren f := by
  apply HMat.ext
  rw [mat_herm, mat_ren, mat_herm, ren_smul, ren_add, adj_ren]

end QMat
end OAI.NumberTheory.BSD.RADCOM
