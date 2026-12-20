module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion RealInnerProductSpace
open ContinuousLinearMap

abbrev QEuler (ι : Type) := HMat ι →L[ℝ] HMat ι →L[ℝ] ℝ

namespace QEuler

variable {ι κ ν : Type}

theorem ext {e f : QEuler ι} (h : ∀ X Y, e X Y = f X Y) : e = f :=
  ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext (h X)

def IsSymm (e : QEuler ι) : Prop := ∀ X Y, e X Y = e Y X

theorem isSymm_zero : IsSymm (0 : QEuler ι) := fun _ _ => rfl

theorem IsSymm.add {e f : QEuler ι} (he : e.IsSymm) (hf : f.IsSymm) : IsSymm (e + f) :=
  fun X Y => congrArg₂ (·+·) (he X Y) (hf X Y)

theorem IsSymm.sub {e f : QEuler ι} (he : e.IsSymm) (hf : f.IsSymm) : IsSymm (e - f) :=
  fun X Y => congrArg₂ (·-·) (he X Y) (hf X Y)

theorem IsSymm.smul {e : QEuler ι} (he : e.IsSymm) (c : ℝ) : IsSymm (c • e) :=
  fun X Y => congrArg (c • ·) (he X Y)

theorem isSymm_sum {α : Type*} {s : Finset α} {e : α → QEuler ι}
    (h : ∀ i ∈ s, (e i).IsSymm) :
    IsSymm (∑ i ∈ s, e i) := by
  intro X Y
  simp only [sum_apply]
  exact Finset.sum_congr rfl fun i hi => h i hi X Y

def pushAux (A : QMat ι κ) : HMat κ →L[ℝ] HMat ι where
  toFun X := X.push A
  map_add' _ _ := HMat.ext (by simp [QMat.add_mul, QMat.mul_add])
  map_smul' _ _ := HMat.ext (by simp)
  cont := by fun_prop

/-- Pull an Euler form along a substitution on probes. -/
def pull (A : QMat ι κ) : QEuler ι →ₗ[ℝ] QEuler κ where
  toFun e := e.bilinearComp (pushAux A) (pushAux A)
  map_add' _ _ := ext fun _ _ => rfl
  map_smul' _ _ := ext fun _ _ => rfl

theorem pull_apply (A : QMat ι κ) (e : QEuler ι) (X Y : HMat κ) :
    pull A e X Y = e (X.push A) (Y.push A) := rfl

theorem IsSymm.pull {e : QEuler ι} (he : e.IsSymm) (A : QMat ι κ) :
    IsSymm (pull A e) :=
  fun _ _ => he _ _

theorem pull_pull (A : QMat ι κ) (B : QMat κ ν) (e : QEuler ι) :
    pull B (pull A e) = pull (A * B) e := by
  have h (X : HMat ν) : (X.push B).push A = X.push (A * B) :=
    HMat.ext (by simp [QMat.mul_assoc])
  exact ext fun X Y => by simp only [pull_apply, h]

@[simp] theorem pull_one [Finite ι] (e : QEuler ι) : pull 1 e = e := by
  have h (X : HMat ι) : X.push 1 = X := HMat.ext (by simp)
  exact ext fun X Y => by simp only [pull_apply, h]

theorem pull_cov (A : QMat ι κ) (e : QEuler ι) (x y : QCol κ) :
    pull A e x.cov y.cov = e (A * x).cov (A * y).cov := by
  have h (z : QCol κ) : z.cov.push A = (A * z).cov :=
    HMat.ext (by simp [QMat.mul_assoc])
  rw [pull_apply, h, h]

def corr (β : ℝ) (g : HMat ι) : QEuler ι :=
  (innerSL ℝ g).smulRight (innerSL ℝ g) -
    β • (show QEuler ι from (innerSL ℝ).comp (pushAux g.mat))

theorem corr_apply (β : ℝ) (g X Y : HMat ι) :
    corr β g X Y = ⟪g, X⟫ * ⟪g, Y⟫ - β * (g.mat * X.mat * g.mat * Y.mat).tr := by
  change _ - β * ⟪X.push g.mat, Y⟫ = _
  rw [HMat.inner_eq_tr (X.push g.mat), HMat.mat_push, g.adj_mat]
  rfl

theorem corr_isSymm (β : ℝ) (g : HMat ι) : (corr β g).IsSymm := by
  intro X Y
  rw [corr_apply, corr_apply, mul_comm ⟪g, X⟫]
  simp only [QMat.mul_assoc (g.mat * _) g.mat]
  rw [QMat.tr_mul_comm (g.mat * X.mat)]

theorem corr_cov (β : ℝ) (g : HMat ι) (x y : QCol ι) :
    corr β g x.cov y.cov =
      g.quad x * g.quad y - β * ‖x.adj * g.mat * y‖ ^ 2 := by
  have h (z : QCol ι) : ⟪g, z.cov⟫ = g.quad z := by
    rw [HMat.inner_eq_tr, HMat.mat_cov, ← QMat.mul_assoc, QMat.tr_mul_comm,
      HMat.quad, QMat.mul_assoc]
  rw [corr_apply, h, h, ← QMat.tr_adj_mul_self]
  congr 2
  rw [HMat.mat_cov, HMat.mat_cov, ← QMat.mul_assoc _ y, QMat.tr_mul_comm]
  simp only [QMat.adj_mul, QMat.adj_adj, HMat.adj_mat, QMat.mul_assoc]

theorem pull_corr (A : QMat ι κ) (β : ℝ) (g : HMat ι) :
    pull A (corr β g) = corr β (g.pull A) := by
  have h (X : HMat κ) : ⟪g, X.push A⟫ = ⟪g.pull A, X⟫ := by
    rw [HMat.inner_eq_tr, HMat.inner_eq_tr, HMat.mat_push, HMat.mat_pull]
    rw [← QMat.mul_assoc, QMat.tr_mul_comm]
    simp only [QMat.mul_assoc]
  apply ext
  intro X Y
  rw [pull_apply, corr_apply, corr_apply, h, h, HMat.mat_pull,
    HMat.mat_push, HMat.mat_push, ← QMat.mul_assoc _ (A * Y.mat), QMat.tr_mul_comm]
  simp only [QMat.mul_assoc]

@[simp] theorem corr_zero (β : ℝ) : corr β (0 : HMat ι) = 0 := by
  apply ext
  simp [corr_apply]

/-- Additive extension to words. -/
def word (I : Type) [Fintype I] [Finite ι] (e : QEuler ι) : QEuler (I × ι) :=
  ∑ i : I, pull (QMat.select (i, ·)) e

variable {I : Type} [Fintype I] [Finite ι]

theorem word_apply (e : QEuler ι) (X Y : HMat (I × ι)) :
    e.word I X Y = ∑ i : I, e (X.select (i, ·)) (Y.select (i, ·)) := by
  simp only [word, sum_apply, pull_apply, HMat.select]

theorem word_cov (e : QEuler ι) (x y : QCol (I × ι)) :
    e.word I x.cov y.cov =
      ∑ i : I, e (QMat.select (ι := ι) (i, ·) * x).cov (QMat.select (ι := ι) (i, ·) * y).cov := by
  simp only [word, sum_apply, pull_cov]

theorem IsSymm.word {e : QEuler ι} (he : e.IsSymm) :
    (e.word I).IsSymm :=
  isSymm_sum fun _ _ => he.pull _

end QEuler
end OAI.NumberTheory.BSD.RADCOM
