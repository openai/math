module

public import OAI.NumberTheory.Langlands.DG.Shape.ProductCo
public import OAI.NumberTheory.Langlands.DG.Shape.Edge

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Shape

variable (K : Shape) (D : DGCat) (f g : K.Obj → D.Obj)

open Classical in
def vertexMap (x : ∀ i, D.hom (f i) (g i)) (i j : K.Obj) :
    K.edge i j →ₗ[ℚ] D.hom (f i) (g j) :=
  if h : i = j then K.eps.smulRight (h ▸ x i) else 0

theorem vertexMap_deg {n} {x : ∀ i, D.hom (f i) (g i)} (h : ∀ i, Deg n (x i)) (i j) :
    OfDeg n (K.vertexMap D f g x i j) := by
  intro t a ha
  unfold vertexMap
  split
  · next he =>
    subst j
    change Deg (n+t) (K.eps a • x i)
    by_cases ht : t = 0
    · subst t; rw [add_zero]; exact (h i).smul _
    · rw [K.eps_deg ht ha, zero_smul]
      exact Deg.zero _ _
  · exact Deg.zero _ _

def vertexCo (x : ∀ i, D.hom (f i) (g i)) (n) (h : ∀ i, Deg n (x i)) : K.Co D f g :=
  mkCo (K.vertexMap _ _ _ x _ _) n (K.vertexMap_deg _ _ _ h)

theorem vertexCo_deg {x} {n} (h : ∀ i, Deg n (x i)) :
    Deg n (K.vertexCo D f g x n h) :=
  deg_co.mpr fun {i j} => K.vertexMap_deg D f g h i j

theorem vertexCo_pt {x} {n} (h : ∀ i, Deg n (x i)) (i) :
    val (K.vertexCo D f g x n h) (K.point i) = x i := by
  rw [vertexCo,val_mkCo]
  simp [vertexMap]

theorem vertexCo_ker {x} {n} (h : ∀ i, Deg n (x i)) {i j} {a : K.edge i j}
    (ha : K.eps a = 0) :
    val (K.vertexCo D f g x n h) a = 0 := by
  rw [vertexCo,val_mkCo,vertexMap]
  split
  · simp [ha]
  · rfl

def unitCo : K.Co D f f := K.vertexCo D f f (fun _ => D.id _) 0 (fun _ => D.id_deg _)

theorem unit_deg : Deg 0 (K.unitCo D f) := K.vertexCo_deg ..

@[simp] theorem unit_pt (i) : val (K.unitCo D f) (K.point i) = D.id _ :=
  K.vertexCo_pt ..

variable {K D f g} {h : K.Obj → D.Obj}

theorem val_conv_vertex {n x} (hx : ∀ i, Deg n (x i)) (y : K.Co D g h) {i k} (a : K.edge i k) :
    val (conv y (K.vertexCo D f g x n hx)) a =
      D.comp (val y ((K.edge _ _).signs n a)) (x i) := by

  induction a using K.edge_induction with
  | add _ _ _ _ p q => rw [map_add,p,q,map_add,map_add,map_add,LinearMap.add_apply]
  | point i q =>
    rw [map_smul,conv_point,vertexCo_pt,map_smul,Gr.signs_apply _ (K.deg_point i),
      mul_zero,sign_zero,one_smul,map_smul,map_smul,LinearMap.smul_apply]
  | ker i k _ a _ ha =>
    rw [val_conv y (K.vertexCo_deg ..), K.eval_delta _ _ a ha,cross_join,cross_join,
      vertexCo_pt,vertexCo_ker _ _ _ _ _ ha,map_zero,zero_add]
    intro _ _ _ _ _ _ _ _ hb
    rw [cross_join,vertexCo_ker _ _ _ _ _ hb,map_zero]

theorem val_vertex_conv {n y} (hy : ∀ i, Deg n (y i)) (x : K.Co D f g) {i k} (a : K.edge i k) :
    val (conv (K.vertexCo D g h y n hy) x) a = D.comp (y k) (val x a) := by
  induction x using Gr.induction with
  | add _ _ p q => rw [map_add,map_add,LinearMap.add_apply,p,q,map_add,LinearMap.add_apply,map_add]
  | pure m x hx =>
    induction a using K.edge_induction with
    | add _ _ _ _ p q => rw [map_add,p,q,map_add,map_add]
    | point => rw [map_smul,conv_point,vertexCo_pt,map_smul,map_smul]
    | ker i k _ a hd ha =>
      rw [val_conv _ hx,K.eval_delta _ _ a ha,cross_join,cross_join,
        Gr.signs_apply _ (K.deg_point k),mul_zero,sign_zero,one_smul,vertexCo_pt,
        Gr.signs_apply _ hd,map_smul,vertexCo_ker _ _ _ _ _ ha]
      · simp
      intro _ _ _ _ _ hd _ hb _
      rw [cross_join,Gr.signs_apply _ hd,map_smul,vertexCo_ker _ _ _ _ _ hb]
      simp

theorem conv_unit (y : K.Co D f g) : conv y (K.unitCo D f) = y := by
  apply ext_co
  intro i k a
  rw [unitCo,val_conv_vertex,D.comp_id]
  have : (K.edge _ _).signs 0 a = a := by
    induction a using Gr.induction with
    | pure _ _ h => rw [Gr.signs_apply _ h,zero_mul,sign_zero,one_smul]
    | add _ _ p q => rw [map_add,p,q]
  rw [this]

theorem unit_conv (x : K.Co D f g) : conv (K.unitCo D g) x = x :=
  ext_co fun _ _ _ => by rw [unitCo,val_vertex_conv,D.id_comp]

end Shape
end OAI.NumberTheory.Langlands.DG
