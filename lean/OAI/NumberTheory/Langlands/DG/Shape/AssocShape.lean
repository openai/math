module

public import OAI.NumberTheory.Langlands.DG.AssocCh
public import OAI.NumberTheory.Langlands.DG.TensorShape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
Tensor associativity for shapes.
-/

namespace Shape
open Box

variable (K L M : Shape)

namespace Associator

abbrev data : (pre (K.tensor L) M).HomData (pre K (L.tensor M)) where
  obj i := (i.1.1,i.1.2,i.2)
  map := Ch.assoc _ _ _

abbrev back : (pre K (L.tensor M)).HomData (pre (K.tensor L) M) where
  obj i := ((i.1,i.2.1),i.2.2)
  map := Ch.unassoc _ _ _

variable {K L M} {i j : K.Obj} {r s : L.Obj} {p q : M.Obj}

theorem dp (x : K.edge i j) (y : L.edge r s) (z : M.edge p q) :
    (data K L M).map (pair (K.tensor L) M (pair K L x y) z) =
      pair K (L.tensor M) x (pair L M y z) :=
  Gr.assoc_pair _ _ _ x y z

theorem bp (x : K.edge i j) (y : L.edge r s) (z : M.edge p q) :
    (back K L M).map (pair K (L.tensor M) x (pair L M y z)) =
      pair (K.tensor L) M (pair K L x y) z :=
  Ch.unassoc_pair _ _ _ x y z

variable (K L M) in
theorem bd {a b} (x : (pre (K.tensor L) M).edge a b) :
    (back K L M).map ((data K L M).map x) = x :=
  (Gr.assoc _ _ _).symm_apply_apply _

variable (K L M) in
theorem db {a b} (x : (pre K (L.tensor M)).edge a b) :
    (data K L M).map ((back K L M).map x) = x :=
  (Gr.assoc _ _ _).apply_symm_apply _

theorem pair_deg {u v} {x : K.edge i j} {y : L.edge r s} (hx : Deg u x) (hy : Deg v y) :
    @Deg ((K.tensor L).edge (i,r) (j,s)) (u+v) (pair K L x y) :=
  hx.pair hy

theorem d_shuffle (x : K.duo i j) (y : L.duo r s) (z : M.duo p q) :
    (data K L M).duoMap (shuffle (K.tensor L) M (shuffle K L x y) z) =
      shuffle K (L.tensor M) x (shuffle L M y z) := by
  induction x using Gr.duo_induction with
  | zero =>
    rw [map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,map_zero,
      map_zero,LinearMap.zero_apply]
  | add _ _ h k =>
    rw [map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,map_add,
      h,k,map_add,LinearMap.add_apply]
  | join _ _ _ _ α _ ha =>
    induction y using Gr.duo_induction with
    | zero =>
      rw [map_zero,map_zero,LinearMap.zero_apply,map_zero,
        map_zero,LinearMap.zero_apply,map_zero]
    | add _ _ h k =>
      rw [map_add,map_add,LinearMap.add_apply,map_add,h,k,map_add,LinearMap.add_apply,map_add]
    | join _ β _ hb γ _ hc =>
      induction z using Gr.duo_induction with
      | zero => rw [map_zero,map_zero,map_zero,map_zero]
      | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
      | join _ δ _ hd =>
        rw [shuffle_join ha hb,map_smul,LinearMap.smul_apply,
          shuffle_join (pair_deg ha hc) hd,
          map_smul,map_smul,PreShape.HomData.duoMap_join,dp,dp,
          shuffle_join hc hd,map_smul,
          shuffle_join ha (pair_deg hb hd),
          smul_smul,smul_smul,← sign_add,← sign_add,
          show α*β+(α+γ)*δ = γ*δ+α*(β+δ) by ring]

variable (K L M)

theorem bd_duo {a b} (x : (pre (K.tensor L) M).duo a b) :
    (back K L M).duoMap ((data K L M).duoMap x) = x := by
  induction x using Gr.duo_induction with
  | zero => rw [map_zero,map_zero]
  | add _ _ h k => rw [map_add,map_add,h,k]
  | join =>
    rw [PreShape.HomData.duoMap_join,PreShape.HomData.duoMap_join,bd,bd]

abbrev forward : (pre (K.tensor L) M).Hom (pre K (L.tensor M)) where
  toHomData := data K L M
  map_point i := dp _ _ _
  map_eps := by
    rintro ⟨⟨i,r⟩,p⟩ ⟨⟨j,s⟩,q⟩ x
    induction x using Gr.left3 with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add]
    | triple => rw [dp,eps_pair,eps_pair,eps_pair,eps_pair,mul_assoc]
  map_delta := by
    rintro ⟨⟨i,r⟩,p⟩ ⟨⟨j,s⟩,q⟩ x
    induction x using Gr.left3 with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    | triple => rw [dp,delta_pair,delta_pair,delta_pair,delta_pair,d_shuffle]

abbrev reverse : (pre K (L.tensor M)).Hom (pre (K.tensor L) M) where
  toHomData := back K L M
  map_point i := bp _ _ _
  map_eps x := by
    rw [← (forward K L M).map_eps, db]
  map_delta x := by
    have e := (forward K L M).map_delta ((back K L M).map x)
    rw [db] at e
    rw [e]
    exact (bd_duo K L M ((pre (K.tensor L) M).delta ((back K L M).map x))).symm

theorem marked {i j} (x : ((K.tensor L).tensor M).edge i j)
    (h : ((K.tensor L).tensor M).marked x) :
    (K.tensor (L.tensor M)).marked ((data K L M).map x) := by
  cases h with
  | left p h =>
    cases h with
    | left r h =>
      rw [dp]; exact Mark.left (L := L.tensor M) (r,p) h
    | right i h =>
      rw [dp]; exact Mark.right i (Mark.left p h)
  | right ir h =>
    rw [dp]; exact Mark.right ir.1 (Mark.right ir.2 h)

theorem marked' {i j} (x : (K.tensor (L.tensor M)).edge i j)
    (h : (K.tensor (L.tensor M)).marked x) :
    ((K.tensor L).tensor M).marked ((back K L M).map x) := by
  cases h with
  | left rp h =>
    rw [bp]; exact Mark.left rp.2 (Mark.left rp.1 h)
  | right i h =>
    cases h with
    | left p h =>
      rw [bp]; exact Mark.left p (Mark.right i h)
    | right r h =>
      rw [bp]; exact Mark.right (K := K.tensor L) (i,r) h

end Associator

/-- Associator. -/
@[reducible] def assoc : ((K.tensor L).tensor M).Hom (K.tensor (L.tensor M)) :=
  .ofMarked (Associator.forward K L M) (Associator.marked K L M)

/-- Inverse associator. -/
@[reducible] def unassoc : (K.tensor (L.tensor M)).Hom ((K.tensor L).tensor M) :=
  .ofMarked (Associator.reverse K L M) (Associator.marked' K L M)

theorem unassoc_assoc : (unassoc K L M).comp (assoc K L M) = .id _ :=
  Hom.ext (fun _ => rfl) (fun x => heq_of_eq (Associator.bd K L M x))

theorem assoc_unassoc : (assoc K L M).comp (unassoc K L M) = .id _ :=
  Hom.ext (fun _ => rfl) (fun x => heq_of_eq (Associator.db K L M x))

variable {K L M} {i j : K.Obj} {r s : L.Obj} {p q : M.Obj}

theorem assoc_pair (x : K.edge i j) (y : L.edge r s) (z : M.edge p q) :
    (assoc K L M).map (pair (K.tensor L) M (pair K L x y) z) =
      pair K (L.tensor M) x (pair L M y z) :=
  Associator.dp x y z

theorem unassoc_pair (x : K.edge i j) (y : L.edge r s) (z : M.edge p q) :
    (unassoc K L M).map (pair K (L.tensor M) x (pair L M y z)) =
      pair (K.tensor L) M (pair K L x y) z :=
  Associator.bp x y z

end Shape
end OAI.NumberTheory.Langlands.DG
