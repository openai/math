module

public import OAI.NumberTheory.Langlands.AG.QC.Sec

/-!
# Multiplication by a function
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Sec

variable {k : Type} [CommRing k] {X Y : Space k}
  {A : CommAlgCat.{0} k} {M N : QC X}

/-- Pullback of a function. -/
def pullUnit (s : (unit X).Sec) (g : Y ⟶ X) : (unit Y).Sec := s.pull g

lemma pullUnit_def (s : (unit X).Sec) (g : Y ⟶ X) : s.pullUnit g = s.pull g := rfl

@[simp] lemma eval_pullUnit (s : (unit X).Sec) (g : Y ⟶ X) (y : Y A) :
    (s.pullUnit g).eval y = s.eval (g.app y) := rfl

/-- Multiplication by a function. -/
def scaleEnd (s : (unit X).Sec) (M : QC X) : M ⟶ M where
  app {A} x m := (s.eval x : A) • m
  app_add _ _ _ := smul_add ..
  app_smul _ _ _ := smul_comm ..
  naturality {A B x y} φ h m := by
    have e : φ (s.eval x) = s.eval y := s.naturality φ h
    rw [map_smul', e]

@[simp] lemma scaleEnd_app (s : (unit X).Sec) (x : X A) (m : M.obj x) :
    (s.scaleEnd M).app x m = (s.eval x : A) • m := rfl

@[reassoc] lemma scaleEnd_naturality (s : (unit X).Sec) (f : M ⟶ N) :
    f ≫ s.scaleEnd N = s.scaleEnd M ≫ f :=
  hom_ext fun A x m => (f.app_smul x (s.eval x : A) m).symm

lemma pull_scaleEnd (s : (unit X).Sec) (g : Y ⟶ X) (M : QC X) :
    (QC.pull g).map (s.scaleEnd M) = (s.pullUnit g).scaleEnd ((QC.pull g).obj M) := rfl

end QC.Sec
end OAI.NumberTheory.Langlands.AG
