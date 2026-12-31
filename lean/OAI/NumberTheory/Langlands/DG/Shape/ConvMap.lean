module

public import OAI.NumberTheory.Langlands.DG.DGVertex
public import OAI.NumberTheory.Langlands.DG.PreShape.Hom.RawMap
public import OAI.NumberTheory.Langlands.DG.Strict.DGStrict

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v

namespace Shape

variable {K L : Shape} {C : DGCat.{u}} {D : DGCat.{v}} (r : K.RawHom L) (F : Strict C D)

abbrev reassign (f : L.Obj → C.Obj) (i : K.Obj) : D.Obj := F.obj (f (r.obj i))

variable {f g h : L.Obj → C.Obj}

def coBoth : L.Co C f g →ₗ[ℚ] K.Co D (reassign r F f) (reassign r F g) :=
  coMap (fun _ _ => LinearMap.compr₂ (val.compl₂ r.map.val) F.map.val) 0
    (by
      intro m x hx i j n a ha
      rw [zero_add]
      exact F.map.deg (hx.val (r.map.deg ha)))

theorem val_both (x : L.Co C f g) {i j} (a : K.edge i j) :
    val (coBoth r F x) a = F.map (val x (r.map a)) := rfl

def bothMap : Chain (L.Co C f g) (K.Co D (reassign r F f) (reassign r F g)) where
  val := coBoth r F
  deg hx := deg_co.mpr fun {_ _ _ _} ha => F.map.deg (hx.val (r.map.deg ha))
  d x := by
    induction x using Gr.induction with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    | pure m x hx =>
      apply ext_co
      intro i j a
      have hy : Deg m (coBoth r F x) :=
        deg_co.mpr fun {_ _ _ _} ha => F.map.deg (hx.val (r.map.deg ha))
      rw [val_d hy,val_both,val_both,val_both,val_d hx,r.map.d,F.map.d,map_sub,map_smul]

theorem cross_both (n) (y : L.Co C g h) (x : L.Co C f g) {i k} (u : K.duo i k) :
    cross n (coBoth r F y) (coBoth r F x) i k u =
      F.map (cross n y x _ _ (r.duoMap u)) := by
  induction u using Gr.duo_induction with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add _ _ h k => rw [map_add,h,k,map_add,map_add,map_add]
  | join _ _ a ha =>
    rw [r.duoMap_join,cross_join,cross_join,val_both,val_both,F.map_comp]
    rw [Gr.signs_apply _ ha,Gr.signs_apply _ (r.map.deg ha),map_smul]

theorem both_conv (y : L.Co C g h) (x : L.Co C f g) :
    coBoth r F (conv y x) = conv (coBoth r F y) (coBoth r F x) := by
  induction x using Gr.induction with
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | pure m x hx =>
    apply ext_co
    intro i j a
    have hy : Deg m (coBoth r F x) := (bothMap r F).deg hx
    rw [val_both,val_conv _ hx,val_conv _ hy,r.map_delta,cross_both]

theorem both_unit (f) :
    coBoth r F (L.unitCo C f) = K.unitCo D (reassign r F f) := by
  apply ext_co
  intro i j a
  induction a using K.edge_induction with
  | point => rw [map_smul,val_both,r.map_point,unit_pt,F.map_id,map_smul,unit_pt]
  | ker i j _ a _ ha =>
    have ha' : L.eps (r.map a) = 0 := (r.map_eps _).trans ha
    rw [val_both,unitCo,vertexCo_ker _ _ _ _ _ ha',map_zero,unitCo,vertexCo_ker _ _ _ _ _ ha]
  | add _ _ _ _ h k => rw [map_add,h,k,map_add]

def convMap : Strict (L.convolution C) (K.convolution D) where
  obj := reassign r F
  map := bothMap r F
  map_comp := both_conv r F
  map_id := both_unit r F

end Shape
end OAI.NumberTheory.Langlands.DG
