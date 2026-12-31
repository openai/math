module

public import OAI.MathematicalPhysics.NewtonianGravity.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.CacheSpace

/-!
# Canonical coordinates

Basic conventions for symplectic approximation.

Includes the plane/normal splitting and an opt-in instance cache.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Symp
open scoped ContDiff

abbrev Rn (d : ℕ) := Fin d → ℝ
abbrev PC (d : ℕ) := Rn d × Rn d

/-- Same coordinates, different norms. -/
def pcIso (d : ℕ) :
    PC d ≃L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv _ _).symm.prodCongr (EuclideanSpace.equiv _ _).symm

/-- Standard form (positions first). -/
def std (d : ℕ) : Bil (PC d) :=
  pull (canon _) (pcIso d).toContinuousLinearMap

theorem std_apply {d : ℕ} (x y : PC d) :
    std d x y = x.1 ⬝ᵥ y.2 - y.1 ⬝ᵥ x.2 := by
  rw [std, pull_apply, canon_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
  exact congrArg₂ (· - ·) (dotProduct_comm _ _) (dotProduct_comm _ _)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A global analytic chart with nonzero factor. -/
structure IsChart (Ω : Bil E) (σ : Bil F) (c : E ≃ F) (a : ℝ) : Prop where
  ne : a ≠ 0
  analytic : ContDiff ℝ ω c
  preserves (x : E) : Preserves (a • Ω) σ (fderiv ℝ c x)

namespace U

abbrev Q := EuclideanSpace ℝ (Fin 2)
abbrev P4 := Q × Q

end OAI.MathematicalPhysics.NewtonianGravity.Two.U

/-!
## Plane and normal pair

Section coordinates in dimension three are plane coordinates plus a single
normal pair, often written as one complex number. We always put the normal
coordinate last; `pcUp` includes the plane and `pcRefl` negates the normal
pair.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

def rnJoin (x : Rn 2) (u : ℝ) : Rn 3 :=
  Fin.snoc (α := fun _ => ℝ) x u

@[simp] theorem rnJoin_castSucc (x : Rn 2) (u : ℝ) (i : Fin 2) :
    rnJoin x u i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) u x i

@[simp] theorem rnJoin_last (x : Rn 2) (u : ℝ) :
    rnJoin x u (Fin.last 2) = u :=
  Fin.snoc_last (α := fun _ => ℝ) u x

def rnSplit : Rn 3 ≃L[ℝ] Rn 2 × ℝ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun x := (fun i => x i.castSucc, x (Fin.last 2))
    invFun z := rnJoin z.1 z.2
    left_inv x := by
      funext i
      cases i using Fin.lastCases <;> simp only [rnJoin_last, rnJoin_castSucc]
    right_inv z := Prod.ext (funext (rnJoin_castSucc z.1 z.2)) (rnJoin_last z.1 z.2)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

theorem rnSplit_apply (x : Rn 3) :
    rnSplit x = (fun i => x i.castSucc, x (Fin.last 2)) := rfl

theorem rnSplit_symm_apply (x : Rn 2 × ℝ) : rnSplit.symm x = rnJoin x.1 x.2 := rfl

@[simp] theorem rnSplit_join (x : Rn 2) (u : ℝ) :
    rnSplit (rnJoin x u) = (x,u) :=
  rnSplit.apply_symm_apply (x,u)

@[simp] theorem rnJoin_split (x : Rn 3) :
    rnJoin (rnSplit x).1 (rnSplit x).2 = x :=
  rnSplit.symm_apply_apply x

def pcJoin (x : PC 2) (n : ℂ) : PC 3 :=
  (rnJoin x.1 n.re, rnJoin x.2 n.im)

def pcSplit : PC 3 ≃L[ℝ] PC 2 × ℂ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun x :=
      (((rnSplit x.1).1, (rnSplit x.2).1), ⟨(rnSplit x.1).2, (rnSplit x.2).2⟩)
    invFun z := pcJoin z.1 z.2
    left_inv x := Prod.ext (rnJoin_split _) (rnJoin_split _)
    right_inv _ := by simp [pcJoin]
    map_add' _ _ := rfl
    map_smul' _ _ := by
      refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp
  }

theorem pcSplit_apply (x : PC 3) : pcSplit x =
    (((rnSplit x.1).1, (rnSplit x.2).1), ⟨(rnSplit x.1).2, (rnSplit x.2).2⟩) := rfl

theorem pcSplit_symm_apply (x : PC 2 × ℂ) : pcSplit.symm x = pcJoin x.1 x.2 := rfl

@[simp] theorem pcSplit_join (x : PC 2) (n : ℂ) :
    pcSplit (pcJoin x n) = (x,n) :=
  pcSplit.apply_symm_apply (x,n)

@[simp] theorem pcJoin_split (x : PC 3) :
    pcJoin (pcSplit x).1 (pcSplit x).2 = x :=
  pcSplit.symm_apply_apply x

def rnUp : Rn 2 →L[ℝ] Rn 3 :=
  rnSplit.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ..)

def rnRefl : Rn 3 ≃L[ℝ] Rn 3 :=
  rnSplit.trans <|
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.neg ℝ)).trans
      rnSplit.symm

theorem rnUp_apply (x : Rn 2) : rnUp x = rnJoin x 0 := rfl

@[simp] theorem rnSplit_up (x : Rn 2) : rnSplit (rnUp x) = (x,0) :=
  rnSplit_join x 0

theorem rnRefl_apply (x : Rn 3) :
    rnRefl x = rnJoin (rnSplit x).1 (-(rnSplit x).2) := rfl

@[simp] theorem rnSplit_refl (x : Rn 3) :
    rnSplit (rnRefl x) = ((rnSplit x).1, -(rnSplit x).2) :=
  rnSplit_join _ _

@[simp] theorem rnRefl_refl (x : Rn 3) : rnRefl (rnRefl x) = x := by
  apply rnSplit.injective
  simp only [rnSplit_refl, neg_neg, Prod.mk.eta]

@[simp] theorem rnRefl_up (x : Rn 2) : rnRefl (rnUp x) = rnUp x := by
  apply rnSplit.injective
  simp only [rnSplit_refl, rnSplit_up, neg_zero]

def pcUp : PC 2 →L[ℝ] PC 3 :=
  pcSplit.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ..)

def pcRefl : PC 3 ≃L[ℝ] PC 3 :=
  pcSplit.trans <|
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.neg ℝ)).trans
      pcSplit.symm

theorem pcUp_apply (x : PC 2) : pcUp x = pcJoin x 0 := rfl

@[simp] theorem pcSplit_up (x : PC 2) : pcSplit (pcUp x) = (x,0) :=
  pcSplit_join x 0

theorem pcRefl_apply (x : PC 3) :
    pcRefl x = pcJoin (pcSplit x).1 (-(pcSplit x).2) := rfl

@[simp] theorem pcSplit_refl (x : PC 3) :
    pcSplit (pcRefl x) = ((pcSplit x).1, -(pcSplit x).2) :=
  pcSplit_join _ _

@[simp] theorem pcRefl_refl (x : PC 3) : pcRefl (pcRefl x) = x := by
  apply pcSplit.injective
  simp only [pcSplit_refl, neg_neg, Prod.mk.eta]

@[simp] theorem pcRefl_up (x : PC 2) : pcRefl (pcUp x) = pcUp x := by
  apply pcSplit.injective
  simp only [pcSplit_refl, pcSplit_up, neg_zero]

theorem pcUp_fst (x : PC 2) : (pcUp x).1 = rnUp x.1 := rfl

theorem pcUp_snd (x : PC 2) : (pcUp x).2 = rnUp x.2 := rfl

theorem pcRefl_fst (x : PC 3) : (pcRefl x).1 = rnRefl x.1 := rfl

theorem pcRefl_snd (x : PC 3) : (pcRefl x).2 = rnRefl x.2 := rfl

theorem rnJoin_dot (x : Rn 2) (a : ℝ) (y : Rn 2) (b : ℝ) :
    rnJoin x a ⬝ᵥ rnJoin y b = x ⬝ᵥ y + a * b := by
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  simp only [rnJoin_last, rnJoin_castSucc]

theorem std_join (x : PC 2) (a : ℂ) (y : PC 2) (b : ℂ) :
    std 3 (pcJoin x a) (pcJoin y b) = std 2 x y + (a.re * b.im - b.re * a.im) := by
  simp only [std_apply, pcJoin, rnJoin_dot]
  exact add_sub_add_comm ..

theorem std_up (x y : PC 2) : std 3 (pcUp x) (pcUp y) = std 2 x y := by
  simp only [pcUp_apply, std_join, sub_self, add_zero]

theorem std_refl (x y : PC 3) : std 3 (pcRefl x) (pcRefl y) = std 3 x y := by
  simp only [pcRefl_apply, std_join, Complex.neg_re, Complex.neg_im, neg_mul_neg]
  rw [← std_join, pcJoin_split, pcJoin_split]

end OAI.MathematicalPhysics.NewtonianGravity.Two

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

variable (d : ℕ)

cache_space (priority := 1001) (Rn d)
cache_space (priority := 1001) (PC d)
cache_space (priority := 1001) (PC d × ℂ)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Fast
