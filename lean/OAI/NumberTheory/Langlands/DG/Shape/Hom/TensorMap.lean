module

public import OAI.NumberTheory.Langlands.DG.TensorShape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Shape
open Box

variable {K L K' L' : Shape}

namespace Hom

variable (r : K.Hom K') (s : L.Hom L')

def tensorChain {i k j l} : Chain (edge K L (i,j) (k,l))
    (edge K' L' (r.obj i,s.obj j) (r.obj k,s.obj l)) :=
  Chain.tensorLift ((pair K' L').compl₁₂ r.map.val s.map.val)
    (fun _ _ ha _ _ hx => (r.map.deg ha).pair (s.map.deg hx))
    (by
      intro m a ha _ x _
      change (edge _ _ _ _).d (pair _ _ (r.map a) (s.map x)) = _
      rw [d_pair _ (r.map.deg ha),r.map.d,s.map.d]
      rfl)

abbrev tensorData : (K.tensor L).toPreShape.HomData (K'.tensor L').toPreShape where
  obj i := (r.obj i.1,s.obj i.2)
  map := tensorChain r s

theorem tensorData_pair {i k j l} (a : K.edge i k) (x : L.edge j l) :
    (tensorData r s).map (pair K L a x) = pair K' L' (r.map a) (s.map x) :=
  Gr.combine_pair ((pair K' L').compl₁₂ r.map.val s.map.val) a x

theorem duoMap_shuffle {i k j l} (u : K.duo i k) (v : L.duo j l) :
    (tensorData r s).duoMap (shuffle K L u v) =
      shuffle K' L' (r.duoMap u) (s.duoMap v) := by
  induction u using Gr.duo_induction with
  | zero =>
    rw [LinearMap.map_zero,LinearMap.zero_apply,map_zero,map_zero,
      LinearMap.map_zero,LinearMap.zero_apply]

  | add _ _ h k => rw [map_add,LinearMap.add_apply,map_add,h,k,map_add,map_add,LinearMap.add_apply]
  | join _ _ _ _ _ _ hb =>
    induction v using Gr.duo_induction with
    | zero => rw [map_zero,map_zero,map_zero,map_zero]
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    | join _ _ _ hx =>
      rw [r.duoMap_join,s.duoMap_join,shuffle_join hb hx,
        shuffle_join (r.map.deg hb) (s.map.deg hx),
        map_smul,PreShape.HomData.duoMap_join,tensorData_pair,tensorData_pair]

abbrev tensorRaw : (K.tensor L).RawHom (K'.tensor L') where
  toHomData := tensorData r s
  map_point i :=
    (tensorData_pair r s (K.point i.1) (L.point i.2)).trans (by rw [r.map_point,s.map_point])
  map_eps := by
    rintro ⟨i,j⟩ ⟨k,l⟩ z
    induction z using Gr.tensor_induction with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add]
    | pair => rw [tensorData_pair,eps_pair,r.map_eps,s.map_eps,eps_pair]
  map_delta := by
    rintro ⟨i,j⟩ ⟨k,l⟩ z
    induction z using Gr.tensor_induction with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    | pair =>
      rw [tensorData_pair,delta_pair,delta_pair,r.map_delta,s.map_delta,duoMap_shuffle]

open CategoryTheory

private theorem of_eq_iso {M : Shape} {D : DGCat} (g : Diag M D) {i j} {a b : M.edge i j}
    (ha : M.Arrow a) (hb : M.Arrow b) (e : a = b) (h : IsIso (g.arm hb)) :
    IsIso (g.arm ha) := by
  cases e
  exact h

theorem tensor_inv {i j} (a : (K.tensor L).edge i j) (h : (K.tensor L).marked a)
    {D : DGCat.{0}} (g : Diag (K'.tensor L') D) :
    IsIso (g.arm ((tensorRaw r s).arrow ((K.tensor L).arrow h))) := by
  cases h with
  | @left _ _ b j hb =>
    let t := K'.inl (s.obj j)
    have e := r.inv b hb ((t.pull D).obj g)
    rw [pull_arm] at e
    refine of_eq_iso g _ _ ?_ e
    exact (tensorData_pair r s b (L.point j)).trans (by rw [s.map_point]; rfl)
  | @right _ _ x i hx =>
    let t := L'.inr (r.obj i)
    have e := s.inv x hx ((t.pull D).obj g)
    rw [pull_arm] at e
    refine of_eq_iso g _ _ ?_ e
    exact (tensorData_pair r s (K.point i) x).trans (by rw [r.map_point]; rfl)

@[instance_reducible]
def tensor : (K.tensor L).Hom (K'.tensor L') where
  toHom := tensorRaw r s
  inv := tensor_inv r s

theorem tensor_pair {i k j l} (a : K.edge i k) (x : L.edge j l) :
    (r.tensor s).map (pair K L a x) = pair K' L' (r.map a) (s.map x) :=
  tensorData_pair r s a x

theorem tensor_inl (j) :
    (r.tensor s).comp (K.inl j) = (K'.inl (s.obj j)).comp r := by
  refine ext (fun _ => rfl) ?_
  intro _ _ a
  apply heq_of_eq
  exact (tensor_pair r s a (L.point j)).trans (by rw [s.map_point]; rfl)

theorem tensor_inr (i) :
    (r.tensor s).comp (L.inr i) = (L'.inr (r.obj i)).comp s := by
  refine ext (fun _ => rfl) ?_
  intro _ _ x
  apply heq_of_eq
  exact (tensor_pair r s (K.point i) x).trans (by rw [r.map_point]; rfl)

end Hom
end Shape
end OAI.NumberTheory.Langlands.DG
