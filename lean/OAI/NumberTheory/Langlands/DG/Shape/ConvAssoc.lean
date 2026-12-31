module

public import OAI.NumberTheory.Langlands.DG.Shape.ProductCo
public import OAI.NumberTheory.Langlands.DG.Sign

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Shape

variable {K : Shape} {D : DGCat} {f g h k : K.Obj → D.Obj}

theorem assoc_deg (z : K.Co D h k) {m n} {y : K.Co D g h} {x : K.Co D f g}
    (hy : Deg m y) (hx : Deg n x) :
    conv (conv z y) x = conv z (conv y x) := by
  apply ext_co
  intro i l a
  rw [val_conv _ hx,val_conv _ (conv_deg hy hx)]
  refine K.coassoc _ _
    (fun j => D.comp.compl₁₂ (cross m z y j l ∘ₗ (K.duo j l).signs n) (val x))
    (fun t => D.comp.compl₁₂ (val z ∘ₗ (K.edge t l).signs (m+n)) (cross n y x i t))
    ?_ ?_ ?_ a
  · intro j b c
    rw [cross_join,val_conv _ hy,K.delta.map_signs]; rfl
  · intro t b c
    rw [cross_join,val_conv _ hx]; rfl
  · intro j t b c d
    rw [LinearMap.compl₁₂_apply,LinearMap.comp_apply,K.signs_join,cross_join,
      LinearMap.compl₁₂_apply,LinearMap.comp_apply,cross_join,Gr.signs_add,D.assoc]

theorem conv_assoc (z : K.Co D h k) (y : K.Co D g h) (x : K.Co D f g) :
    conv (conv z y) x = conv z (conv y x) := by
  induction x using Gr.induction with
  | pure m x hx =>
    induction y using Gr.induction with
    | pure _ _ hy => exact assoc_deg z hy hx
    | add _ _ p q =>
      rw [map_add,map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,map_add,p,q]
  | add _ _ p q => rw [map_add,map_add,map_add,p,q]

end Shape
end OAI.NumberTheory.Langlands.DG
