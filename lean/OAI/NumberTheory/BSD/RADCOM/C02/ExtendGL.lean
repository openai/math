module

public import OAI.NumberTheory.HeckeWeil.G.Copies

/-! Extend row mixing trivially on a second index. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.G

def extendGL (I J : Slots) (g : I.GLQ) : (I.prod J).GLQ where
  toFun x ij := g (fun i => x (i,ij.2)) ij.1
  map_add' x y := by
    funext ⟨i,j⟩
    exact congrFun (map_add g (fun i => x (i,j)) (fun i => y (i,j))) i
  map_smul' c x := by
    funext ⟨i,j⟩
    exact congrFun (map_smul g c (fun i => x (i,j))) i
  invFun y ij := g.symm (fun i => y (i,ij.2)) ij.1
  left_inv x := by
    funext ⟨i,j⟩
    exact congrFun (g.symm_apply_apply (fun i => x (i,j))) i
  right_inv y := by
    funext ⟨i,j⟩
    exact congrFun (g.apply_symm_apply (fun i => y (i,j))) i

theorem extendGL_apply (I J : Slots) (g : I.GLQ) (x) (i : I) (j : J) :
    extendGL I J g x (i,j) = g (fun i => x (i,j)) i := rfl

end OAI.NumberTheory.HeckeWeil.G
