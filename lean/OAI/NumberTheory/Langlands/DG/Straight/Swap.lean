module

public import OAI.NumberTheory.Langlands.DG.Diag.Vertical
public import OAI.NumberTheory.Langlands.DG.SwapDiag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Straight

open DGCat Diag Shape Shape.Box

variable {K L : Shape} {D : DGCat}

def Tight (X : Diag K (L ⤇ D)) : Prop :=
  ∀ ⦃i j⦄ (a : K.edge i j), Thin (X.on a)

theorem swap_homog {i j} {a : K.edge i j} {n} (d : Deg n a)
    {r s} (x : L.edge r s) :
    (K.swap L).map (pair K L a x) = pair L K ((L.edge r s).signs n x) a := by
  induction x using Gr.induction with
  | pure _ _ e => rw [swap_pair d e,Gr.signs_apply _ e,map_smul,LinearMap.smul_apply]
  | add _ _ e f => rw [map_add,map_add,map_add,map_add,LinearMap.add_apply,e,f]

theorem eps_signs (m : ℤ) {i j} (x : K.edge i j) :
    K.eps ((K.edge i j).signs m x) = K.eps x := by
  induction x using Gr.induction with
  | pure n _ d =>
    rw [Gr.signs_apply _ d,map_smul]
    by_cases e : n = 0
    · rw [e,mul_zero,sign_zero,one_smul]
    · rw [K.eps_deg e d,smul_zero]
  | add _ _ e f => rw [map_add,map_add,map_add,e,f]

theorem Tight.swap {X : Diag K (L ⤇ D)} (h : Tight X) :
    Tight ((swapDiag K L D).obj X) := by
  intro i j a
  induction a using L.edge_induction with
  | add _ _ _ _ e f =>
    rw [map_add]
    exact e.add f
  | point =>
    rw [map_smul,Obj.on_point,smul_zero,Thin,map_zero]
    exact Vertical.zero
  | ker i j n a d z =>
    intro r s x p
    change eval (((swapDiag K L D).obj X).on a) x = 0
    rw [swapDiag,Strict.comp_obj,Strict.comp_obj,curry_on _ _ z,
      Hom.pull_on,swap_homog d x,uncurry_on _ _ ((eps_signs n x).trans p)]
    exact h _ z

end Straight
end OAI.NumberTheory.Langlands.DG
