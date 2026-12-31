module

public import OAI.NumberTheory.Langlands.DG.Vertical

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Shape

variable {K : Shape} {D : DGCat} {x y z : K.Obj → D.Obj}

private theorem vertical_conv_vertexCo {a b n m}
    (ha : ∀ i, Deg n (a i)) (hb : ∀ i, Deg m (b i)) :
    Vertical (conv (K.vertexCo D y z b m hb) (K.vertexCo D x y a n ha)) :=
  (vertical_vertexCo hb).conv (vertical_vertexCo ha) (K.vertexCo_deg ..)

section

variable {a : ∀ i, D.hom (x i) (y i)} {n}
  (ha : ∀ i, Deg n (a i))

theorem vertex_conv_zero {b m}
    (hb : ∀ i, Deg m (b i))
    (e : ∀ i, D.comp (b i) (a i) = 0) :
    conv (K.vertexCo D y z b m hb) (K.vertexCo D x y a n ha) = 0 :=
  (vertical_conv_vertexCo ..).ext .zero (fun i => by
    rw [conv_point,vertexCo_pt,vertexCo_pt,e,map_zero]; rfl)

theorem vertex_conv_unit {b m}
    (hb : ∀ i, Deg m (b i))
    (e : ∀ i, D.comp (b i) (a i) = D.id _) :
    conv (K.vertexCo D y x b m hb) (K.vertexCo D x y a n ha) = K.unitCo D x :=
  (vertical_conv_vertexCo ..).ext vertical_unit (fun i => by
    rw [conv_point,vertexCo_pt,vertexCo_pt,e,unit_pt])

theorem vertex_conv_total {b m}
    (hb : ∀ i, Deg m (b i))
    {a' b' n' m'}
    (ha' : ∀ i, Deg n' (a' i)) (hb' : ∀ i, Deg m' (b' i))
    (e : ∀ i, D.comp (b i) (a i) + D.comp (b' i) (a' i) = D.id _) :
    conv (K.vertexCo D y x b m hb) (K.vertexCo D x y a n ha) +
      conv (K.vertexCo D z x b' m' hb') (K.vertexCo D x z a' n' ha') = K.unitCo D x :=
  ((vertical_conv_vertexCo ..).add (vertical_conv_vertexCo ..)).ext vertical_unit
    (fun i => by
      rw [map_add,LinearMap.add_apply,conv_point,conv_point,vertexCo_pt,vertexCo_pt,
        vertexCo_pt,vertexCo_pt,e,unit_pt])

theorem vertex_d_zero (e : ∀ i, (D.hom _ _).d (a i) = 0) :
    (K.Co D x y).d (K.vertexCo D x y a n ha) = 0 :=
  ((vertical_vertexCo ha).d (K.vertexCo_deg ..)).ext .zero (fun i => by
    rw [val_d (K.vertexCo_deg ..),vertexCo_pt,K.d_point,e,map_zero,
      smul_zero,sub_zero,map_zero]; rfl)

theorem vertex_d_conv {b c m l} (hb : ∀ i, Deg m (b i)) (hc : ∀ i, Deg l (c i))
    (e : ∀ i, (D.hom _ _).d (a i) = D.comp (c i) (b i)) :
    (K.Co D x y).d (K.vertexCo D x y a n ha) =
      conv (K.vertexCo D z y c l hc) (K.vertexCo D x z b m hb) :=
  ((vertical_vertexCo ha).d (K.vertexCo_deg ..)).ext (vertical_conv_vertexCo ..)
    (fun i => by
      rw [val_d (K.vertexCo_deg ..),vertexCo_pt,K.d_point,e,map_zero,
        smul_zero,sub_zero,conv_point,vertexCo_pt,vertexCo_pt])

end

@[instance_reducible]
def vertexZ (f : ∀ i, D.Z (x i) (y i)) : (K.convolution D).Z x y :=
  let a i := (f i).1
  have ha : ∀ i, Deg 0 (a i) := fun i => (f i).2.1
  ⟨K.vertexCo D x y a 0 ha,K.vertexCo_deg ..,
    (vertex_d_zero ha (fun i => (f i).2.2) : _)⟩

@[instance_reducible]
def coneOfCoords (z : K.Obj → D.Obj)
    (f : K.Co D x y) (i : K.Co D y z)
    (hf : f ∈ (K.Co D x y).cycles 0) (hi : i ∈ (K.Co D y z).cycles 0)
    (p : K.Co D z y) (j : K.Co D x z) (q : K.Co D z x)
    (hp : Deg 0 p) (hj : Deg (-1) j) (hq : Deg 1 q)
    (d : (K.Co D x z).d j = conv i f)
    (pi : conv p i = K.unitCo D y) (qj : conv q j = K.unitCo D x)
    (pj : conv p j = 0) (qi : conv q i = 0)
    (total : conv i p + conv j q = K.unitCo D z) :
    (K.convolution D).Cone (X := x) (Y := y) ⟨f,hf⟩ :=
  ⟨z,⟨i,hi⟩,p,j,q,hp,hj,hq,d,pi,qj,pj,qi,total⟩

@[instance_reducible]
def vertexCone {f : ∀ i, D.Z (x i) (y i)} (c : ∀ i, D.Cone (f i)) :
    (K.convolution D).Cone (vertexZ f) :=
  have hf : ∀ i, Deg 0 (f i).1 := fun i => (f i).2.1
  have hi : ∀ i, Deg 0 (c i).i.1 := fun i => (c i).i.2.1
  have hp := fun i => (c i).p_deg
  have hj := fun i => (c i).j_deg
  have hq := fun i => (c i).q_deg
  have d := vertex_d_conv hj hf hi (fun i => (c i).d_j)
  have pi := vertex_conv_unit hi hp (fun i => (c i).pi)
  have qj := vertex_conv_unit hj hq (fun i => (c i).qj)
  have pj := vertex_conv_zero hj hp (fun i => (c i).pj)
  have qi := vertex_conv_zero hi hq (fun i => (c i).qi)
  have total := vertex_conv_total hp hi hq hj (fun i => (c i).total)
  (coneOfCoords (fun i => (c i).obj)
    (K.vertexCo D x y (fun i => (f i).1) 0 hf)
    (K.vertexCo D y (fun i => (c i).obj) (fun i => (c i).i.1) 0 hi)
    (vertexZ f).2 (vertexZ (fun i => (c i).i)).2
    (K.vertexCo D (fun i => (c i).obj) y (fun i => (c i).p) 0 hp)
    (K.vertexCo D x (fun i => (c i).obj) (fun i => (c i).j) (-1) hj)
    (K.vertexCo D (fun i => (c i).obj) x (fun i => (c i).q) 1 hq)
    (K.vertexCo_deg ..) (K.vertexCo_deg ..) (K.vertexCo_deg ..)
    d pi qj pj qi total : _)

end Shape
end OAI.NumberTheory.Langlands.DG
