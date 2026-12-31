module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# External tensor product
-/

@[expose] public section

open CategoryTheory

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space
open scoped TensorProduct

namespace QC

variable {k : Type} [CommRing k] {X Y Z : Space k}
  {M : QC X} {N : QC Y}

/-- External tensor product. -/
abbrev boxTensor (M : QC X) (N : QC Y) : QC (X ×ₛ Y) :=
  ((pull prod.fst).obj M).tensor ((pull prod.snd).obj N)

lemma pull_boxTensor (f : Z ⟶ X) (g : Z ⟶ Y) (M : QC X) (N : QC Y) :
    (pull (prod.lift f g)).obj (boxTensor M N) =
      ((pull f).obj M).tensor ((pull g).obj N) := rfl

/-- Map on sections given by external tensor product. -/
def boxTensorSecs (M : QC X) (N : QC Y) :
    M.Sec ⊗[k] N.Sec →ₗ[k] (boxTensor M N).Sec :=
  (Sec.tensorLinear _ _).comp
    (TensorProduct.map (Sec.pullL prod.fst M) (Sec.pullL prod.snd N))

lemma boxTensorSecs_tmul (s : M.Sec) (t : N.Sec) :
    boxTensorSecs M N (s ⊗ₜ t) = (s.pull prod.fst).tensor (t.pull prod.snd) := rfl

@[simp] lemma boxTensorSecs_tmul_eval {A} (s : M.Sec) (t : N.Sec) (p : (X ×ₛ Y) A) :
    (boxTensorSecs M N (s ⊗ₜ t)).eval p = s.eval p.1 ⊗ₜ t.eval p.2 := rfl

end QC
end OAI.NumberTheory.Langlands.AG

/-!
## Evaluation of sections over the base ring

Here we sometimes work with the `k`-module on the fiber via restriction
of scalars; this uses `open scoped ModuleCat.Algebra`.
-/

namespace OAI.NumberTheory.Langlands.AG

namespace QC

open scoped ModuleCat.Algebra

variable {k : Type} [CommRing k] {X : Space k} {A B : CommAlgCat.{0} k}
  {x : X A} {y : X B}

/-- Map over the base ring. -/
def mapBase (M : QC X) (φ : A ⟶ B) (h : X.map φ x = y) :
    M.obj x →ₗ[k] M.obj y where
  toFun := M.map φ h
  map_add' := M.map_add' φ h
  map_smul' r m := (M.map_smul' φ h (algebraMap k A r) m).trans (by
    rw [show φ _ = _ from φ.hom.commutes r]
    rfl)

lemma mapBase_apply (M : QC X) (φ : A ⟶ B) (h : X.map φ x = y) (m : M.obj x) :
    M.mapBase φ h m = M.map φ h m := rfl

/-- Evaluation of sections as a `k`-linear map. -/
def evalBase (M : QC X) (x : X A) : M.Sec →ₗ[k] M.obj x where
  toFun s := s.eval x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalBase_apply (M : QC X) (x : X A) (s : M.Sec) :
    M.evalBase x s = s.eval x := rfl

/-- Sections are determined by finitely many affine points. -/
def FiniteDetection (M : QC X) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (A : ι → CommAlgCat.{0} k) (x : ∀ i, X (A i)),
    ∀ s : M.Sec, (∀ i, s.eval (x i) = 0) → s = 0

end QC
end OAI.NumberTheory.Langlands.AG
