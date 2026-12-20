module

public import OAI.NumberTheory.BSD.Cat.Env.TensorData
public import OAI.NumberTheory.BSD.Cat.Env.Induce
public import OAI.NumberTheory.BSD.Cat.Form.ChartOps
public import OAI.NumberTheory.BSD.C03.ExtD.Costs

/-!
# The additive seed associated to a chart

Arrows are integral maps (graph criterion). The model given by evaluation
is faithful. We include the symmetric monoidal structure induced by
tensor data with the appropriate integrality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj
open scoped ShaFiniteness.AddSeed

variable {G : Stage}

namespace Chart

variable [G.Full] {P : Palette G} [Nonempty P.Expr] (D : Chart P)

/-- Additive seed on expressions. -/
@[implicit_reducible] def seed : AddSeed.{2,1} where
  Obj := P.Expr
  nonempty := inferInstance
  Hom x y := D.integralSubgroup x y
  id x := ⟨_, D.integral_id x⟩
  comp g f := ⟨_, Integral.comp g.2 f.2⟩
  prod := P.pair
  fst x y := ⟨_, D.integral_fst x y⟩
  snd x y := ⟨_, D.integral_snd x y⟩
  inl x y := ⟨_, D.integral_inl x y⟩
  inr x y := ⟨_, D.integral_inr x y⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  add_comp _ _ _ := rfl
  comp_add g f f' := Subtype.ext (Hom.ext fun a => map_add g.1 (f.1 a) (f'.1 a))
  fst_inl x y := Subtype.ext (Hom.ext fun a =>
    congrArg Prod.fst ((P.pairIso x y).apply_symm_apply (a,0)))
  fst_inr x y := Subtype.ext (Hom.ext fun a =>
    congrArg Prod.fst ((P.pairIso x y).apply_symm_apply (0,a)))
  snd_inl x y := Subtype.ext (Hom.ext fun a =>
    congrArg Prod.snd ((P.pairIso x y).apply_symm_apply (a,0)))
  snd_inr x y := Subtype.ext (Hom.ext fun a =>
    congrArg Prod.snd ((P.pairIso x y).apply_symm_apply (0,a)))
  total x y := Subtype.ext (Hom.ext fun a => by
    let e := (P.pairIso x y).symm
    change e ((P.pairIso x y a).1,0) + e (0,(P.pairIso x y a).2) = a
    rw [← map_add]
    have aux (p : P.obj x ×ₒ P.obj y) : ((p.1,0) : P.obj x ×ₒ P.obj y) + (0,p.2) = p :=
      Prod.ext (add_zero _) (zero_add _)
    rw [aux]
    exact (P.pairIso x y).symm_apply_apply a)

@[implicit_reducible] def model : D.seed.Model G where
  obj := P.obj
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

theorem model_faithful : D.model.Faithful :=
  fun _ _ _ _ e => Subtype.ext e

theorem model_prodIso (x y) : D.model.prodIso x y = P.pairIso x y := rfl

theorem integral_map {x y} (f : D.seed.Hom x y) :
    D.Integral x y (D.model.map f) :=
  f.2

theorem isom_mapIso {x y} (e : D.seed.Iso x y) :
    D.Isom x y (D.model.mapIso e) := by
  have h : (D.model.mapIso e).symm.hom = D.model.map e.inv :=
    Hom.ext (D.model.mapIso_symm_apply e)
  exact ⟨D.integral_map e.hom, h.symm ▸ D.integral_map e.inv⟩

@[implicit_reducible] def costs (h : D.Closed) : C03.ExtD.Costs D.model where
  d := D.d
  closed := h
  prod := D.add _ _
  iso e U := (D.isom_mapIso e).extd_cut U

variable {D} {x y : P.Expr} {f : P.obj x ⟶ₒ P.obj y} {e : P.obj x ≅ₒ P.obj y}

def Integral.arrow (h : D.Integral x y f) : D.seed.Hom x y :=
  ⟨f, h⟩

@[simp] theorem Integral.map_arrow (h : D.Integral x y f) :
    D.model.map h.arrow = f := rfl

def Isom.iso (h : D.Isom x y e) : D.seed.Iso x y where
  hom := h.hom.arrow
  inv := h.symm_hom.arrow
  hom_inv := Subtype.ext (Hom.ext e.apply_symm_apply)
  inv_hom := Subtype.ext (Hom.ext e.symm_apply_apply)

@[simp] theorem Isom.mapIso_iso (h : D.Isom x y e) :
    D.model.mapIso h.iso = e := rfl

theorem EssSmall.seed (h : D.EssSmall) : D.seed.EssSmall := by
  obtain ⟨I, x, k⟩ := h
  refine ⟨I, x, fun y => ?_⟩
  obtain ⟨i, e, he⟩ := k y
  exact ⟨i, ⟨he.iso.symm⟩⟩

theorem essSmall_iff_seed (D : Chart P) : D.EssSmall ↔ D.seed.EssSmall := by
  refine ⟨EssSmall.seed, ?_⟩
  rintro ⟨I, x, k⟩
  refine ⟨I, x, fun y => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := k y
  exact ⟨i, _, D.isom_mapIso e.symm⟩

end Chart

namespace Palette.TensorData

variable [G.Tensor] {P : Palette G} (T : P.TensorData)

structure Legal [G.Full] (D : Chart P) : Prop extends T.Coherent D where
  map {x x' y y'} {f g} : D.Integral x x' f → D.Integral y y' g →
    D.Integral _ _ (T.mul.map x y x' y' f g)

section
variable (x y z : P.Expr)

/-- Compatibility squares for the structural isomorphisms. -/
theorem sq_assoc :
    Sq ((T.mul.iso x y).hom ⊗ₕ (P.obj z).id ∘ₒ (T.mul.iso _ z).hom)
       ((P.obj x).id ⊗ₕ (T.mul.iso y z).hom ∘ₒ (T.mul.iso x _).hom)
       (T.assocIso x y z).hom (Obj.assoc _ _ _).hom := by
  let r := (T.mul.iso x _).trans ((Iso.refl _).tens (T.mul.iso y z))
  exact Sq.of_apply fun _ => r.apply_symm_apply _

theorem sq_braid :
    Sq (T.mul.iso x y).hom (T.mul.iso y x).hom
       (T.braidIso x y).hom (Obj.braid _ _).hom :=
  Sq.of_apply fun _ => (T.mul.iso y x).apply_symm_apply _

theorem sq_unitLeft :
    Sq (T.unitIso.hom ⊗ₕ (P.obj x).id ∘ₒ (T.mul.iso _ x).hom) (P.obj x).id
       (T.unitLeftIso x).hom (Obj.unitLeft _).hom :=
  ⟨rfl⟩

theorem sq_unitRight :
    Sq ((P.obj x).id ⊗ₕ T.unitIso.hom ∘ₒ (T.mul.iso x _).hom) (P.obj x).id
       (T.unitRightIso x).hom (Obj.unitRight _).hom :=
  ⟨rfl⟩
end

namespace Legal
variable [G.Full] [Nonempty P.Expr] {T} {D : Chart P} (h : T.Legal D)

@[implicit_reducible] def induce : D.model.Induce where
  unit := T.unit
  unitIso := T.unitIso
  obj := T.mul.obj
  iso := T.mul.iso
  map f g := (h.map (D.integral_map f) (D.integral_map g)).arrow
  assoc x y z := (h.assoc x y z).iso
  braid x y := (h.braid x y).iso
  unitLeft x := (h.unitLeft x).iso
  unitRight x := (h.unitRight x).iso
  sq {_ x' _ y'} _ _ := Sq.of_apply fun _ => (T.mul.iso x' y').apply_symm_apply _
  sq_assoc := T.sq_assoc
  sq_braid := T.sq_braid
  sq_unitLeft := T.sq_unitLeft
  sq_unitRight := T.sq_unitRight

@[implicit_reducible] def tensor : D.seed.Tensor :=
  h.induce.tensor D.model_faithful

@[implicit_reducible] def monoidal : letI := h.tensor; D.model.Monoidal :=
  h.induce.monoidal D.model_faithful

end Legal
end Palette.TensorData
end OAI.NumberTheory.BSD
