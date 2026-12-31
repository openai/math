module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
public import OAI.NumberTheory.Langlands.AG.QC.TensorHom
import OAI.NumberTheory.Langlands.AG.QC.LocalTest

/-!
# Evaluation for a line
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line

variable {k : Type} [CommRing k] {X : Space k}
  {L M : Line X} {A : CommAlgCat.{0} k} {x : X A}

lemma Frame.coeff_app_of_vec (e : L.Frame x) (d : M.Frame x)
    (f : L.sheaf ⟶ M.sheaf) (h : f.app x e.vec = d.vec) (m : L.sheaf.obj x) :
    d.coeff (f.app x m) = e.coeff m := by
  conv_lhs => rw [← e.coeff_smul_vec m]
  rw [f.app_smul, h, d.coeff_smul, d.coeff_vec, mul_one]

lemma Frame.bijective_of_vec (e : L.Frame x) (d : M.Frame x)
    (f : L.sheaf ⟶ M.sheaf) (h : f.app x e.vec = d.vec) :
    Function.Bijective (f.app x) := by
  constructor
  · intro m n h'
    apply e.coeff_injective
    rw [← e.coeff_app_of_vec d f h, ← e.coeff_app_of_vec d f h, h']
  · intro n
    exact ⟨d.coeff n • e.vec, by rw [f.app_smul, h, d.coeff_smul_vec]⟩

/-- Evaluation. -/
def eval (L : Line X) : (L.dual.mul L).sheaf ⟶ unit X :=
  homObjEval L.bund (unit X)

open scoped TensorProduct in
@[simp] lemma eval_tmul (t : L.dual.sheaf.obj x) (m : L.sheaf.obj x) :
    L.eval.app x (t ⊗ₜ m) = happ (E := L.bund) t m := rfl

lemma eval_vec (e : L.Frame x) :
    L.eval.app x (e.dual.mul e).vec = (1 : A) := by
  rw [Frame.vec_mul, eval_tmul, Frame.happ_vec_dual, Frame.coeff_vec]

instance (L : Line X) : IsIso L.eval := by
  refine isIso_of_local _ fun A _ x => ?_
  obtain ⟨e⟩ := Frame.nonempty L x
  exact Frame.bijective_of_vec _ (Frame.one x) _ (eval_vec e)

/-- Contraction of the dual pair. -/
def evalIso (L : Line X) : (L.dual.mul L).sheaf ≅ unit X :=
  asIso L.eval

@[simp] lemma evalIso_hom (L : Line X) : L.evalIso.hom = L.eval := rfl

end QC.Line
end OAI.NumberTheory.Langlands.AG
