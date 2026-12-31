module

public import OAI.NumberTheory.Langlands.DG.Shape.Box.TensorPreShape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Shape.Box

open PreShape

variable (K L : Shape)

abbrev leftData (r : L.Obj) : K.toPreShape.HomData (pre K L) where
  obj i := (i,r)
  map := {
    val := (pair K L).flip (L.point r)
    deg := fun {m} _ ha => by
      have h := ha.pair (L.deg_point r)
      rw [add_zero] at h
      exact h
    d := fun a => by
      change (edge K L _ _).d (pair K L a (L.point r)) =
        pair K L ((K.edge _ _).d a) (L.point r)
      induction a using Gr.induction with
      | add _ _ h k =>
        rw [map_add,LinearMap.add_apply,map_add,h,k,map_add,map_add,LinearMap.add_apply]
      | pure _ _ ha =>
        rw [d_pair _ ha,L.d_point,map_zero,smul_zero,add_zero] }

abbrev rightData (i : K.Obj) : L.toPreShape.HomData (pre K L) where
  obj r := (i,r)
  map := {
    val := pair K L (K.point i)
    deg := fun {_} _ hx => by
      have h := (K.deg_point i).pair hx
      rw [zero_add] at h
      exact h
    d := fun x => by
      change (edge K L _ _).d (pair K L (K.point i) x) =
        pair K L (K.point i) ((L.edge _ _).d x)
      rw [d_pair _ (K.deg_point i),K.d_point,map_zero,LinearMap.zero_apply,
        zero_add,sign_zero,one_smul] }

abbrev left (r : L.Obj) : K.toPreShape.Hom (pre K L) where
  toHomData := leftData K L r
  map_point _ := rfl
  map_eps a := (eps_pair a (L.point r)).trans (by rw [L.eps_point,mul_one])
  map_delta a := by
    refine (delta_pair a (L.point r)).trans ?_
    rw [L.delta_point]
    generalize K.delta.val a = u
    induction u using Gr.duo_induction with
    | zero => rw [LinearMap.map_zero,LinearMap.zero_apply,map_zero]
    | add _ _ h k => rw [map_add,LinearMap.add_apply,h,k,map_add]
    | join _ _ _ _ _ _ hb =>
      rw [shuffle_join hb (L.deg_point _),mul_zero,sign_zero,one_smul,HomData.duoMap_join]
      rfl

abbrev right (i : K.Obj) : L.toPreShape.Hom (pre K L) where
  toHomData := rightData K L i
  map_point _ := rfl
  map_eps x := (eps_pair (K.point i) x).trans (by rw [K.eps_point,one_mul])
  map_delta x := by
    refine (delta_pair (K.point i) x).trans ?_
    rw [K.delta_point]
    generalize L.delta.val x = u
    induction u using Gr.duo_induction with
    | zero => rw [map_zero,map_zero]
    | add _ _ h k => rw [map_add,h,k,map_add]
    | join _ _ _ hx =>
      rw [shuffle_join (K.deg_point _) hx,zero_mul,sign_zero,one_smul,HomData.duoMap_join]

end Shape.Box
end OAI.NumberTheory.Langlands.DG
