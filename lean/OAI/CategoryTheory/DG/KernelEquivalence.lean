import OAI.CategoryTheory.DG.DGModule.Cofibrations
import OAI.CategoryTheory.DG.Grassmann.BimoduleActions
import OAI.CategoryTheory.DG.Grassmann.ModuleActions
import OAI.CategoryTheory.DG.TransportedFactorization

/-!
Bimodules are equivalent to modules over the tensor product with the opposite category.
-/

namespace OAI.CategoryTheory

noncomputable section

open _root_.CategoryTheory MonoidalCategory

namespace DG

abbrev Kernel (A B : DG.DGCat) := DGModule (A ⊗ DGCat.opp.obj B)

end DG
open DG DG.DGCat DG.Grassmann

section
variable {I J : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {P P' : BigradedDG.Morita.Bimodule A B} {i i' : I}
  {j j' : J}

namespace BigradedDG.Morita.Bimodule

def duplex (P : Morita.Bimodule A B) :
    CommutingActions A.toCategory (opp.obj B.toCategory) P.c where
  col _ := {
    op := Grassmann.leftAct P
    evenLinear_left := evenLinear_leftAct_left
    evenLinear_right := evenLinear_leftAct_right P
    transform_op := transform_leftAct
    op_ident := fun _ => leftAct_ident
    op_mul := leftAct_mul }
  row _ := {
    op := fun b x => Grassmann.rightAct P x (unop b)
    evenLinear_left := fun x => (evenLinear_rightAct_right x).comp evenLinear_unop
    evenLinear_right := fun b => evenLinear_rightAct_left P (unop b)
    transform_op := fun t u v => transform_rightAct t v (unop u)
    op_ident := fun _ _ => by erw [unop_ident,rightAct_ident]
    op_mul := fun _ _ _ => by erw [unop_mul,rightAct_mul] }
  commute a b x := (rightAct_leftAct a x (unop b)).symm

def kernel (P : Morita.Bimodule A B) : Kernel A.toCategory B.toCategory := P.duplex.rep

lemma kernel_act (P : Morita.Bimodule A B) (a : GrassmannHom A.toCategory i i')
    (b : GrassmannHom (opp.obj B.toCategory) j j')
    (x : BimoduleFiber P i j) :
    act P.kernel (tensorHom a b) x = Grassmann.leftAct P a (Grassmann.rightAct P x (unop b)) :=
  P.duplex.act_rep a b x

lemma kernel_column (P : Morita.Bimodule A B) (j) (a : GrassmannHom A.toCategory i i')
    (x : BimoduleFiber P i j) :
    act (P.kernel.column j) a x = Grassmann.leftAct P a x :=
  P.duplex.act_rep_column j a x

lemma kernel_row (P : Morita.Bimodule A B) (i) (b : GrassmannHom (opp.obj B.toCategory) j j')
    (x : BimoduleFiber P i j) :
    act (P.kernel.row i) b x = Grassmann.rightAct P x (unop b) :=
  P.duplex.act_rep_row i b x

def kernelMap (f : P ⟶ P') : P.kernel ⟶ P'.kernel :=
  assemble (fun p => (Bimodule.component p.1 p.2).map f) (by
    exact natural_tensorHom (M := P.kernel) (N := P'.kernel)
      (fun p => mapFiber f p.1 p.2)
      (fun _ => evenLinear_mapFiber ..)
      (fun a b x => by
        erw [kernel_act P, kernel_act P', mapFiber_leftAct, mapFiber_rightAct]))

def toKernel (A : IndexedCategory I) (B : IndexedCategory J) :
    Morita.Bimodule A B ⥤ Kernel A.toCategory B.toCategory where
  obj := kernel
  map := kernelMap
  map_id _ := rfl
  map_comp _ _ := rfl

lemma kernelMap_weakEquiv (f : P ⟶ P') :
    WeakEq (kernelMap f) ↔ WeakEq f :=
  ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩

lemma toKernel_derives (A : IndexedCategory I) (B : IndexedCategory J) :
    Homotopical (toKernel A B) :=
  fun _ _ f => (kernelMap_weakEquiv f).mpr

end BigradedDG.Morita.Bimodule
end

namespace DG.Kernel

variable {A B : DG.DGCat} {P P' : Kernel A B} {i i' : A.Obj} {j j' : B.Obj}

private def rightPairing {B : DG.DGCat} (M : DGModule (opp.obj B)) (j j' : B.Obj) :
    EquivariantPairing (M.C j) (B.homComplex j' j) (M.C j') where
  op x b := act M (op (A := B) (a := j') (b := j) b) x
  evenLinear_left b := evenLinear_act_right M (op (A := B) (a := j') (b := j) b)
  evenLinear_right x :=
    evenLinear_act_left (A := opp.obj B) (M := M) (a := j) (b := j') x
  stable t x b := transform_act (M := M) t (op (A := B) (a := j') (b := j) b) x

private lemma rightPairing_mul {B : DG.DGCat} (M : DGModule (opp.obj B)) {j j' j'' : B.Obj}
    (x) (a : GrassmannHom B j' j) (b : GrassmannHom B j'' j') :
    (rightPairing M j j'').op x (a ⋄ₛ b) = (rightPairing M j' j'').op ((rightPairing M j j').op x a)
      b := by
  change act M (op (a ⋄ₛ b)) x = _
  erw [op_mul, act_mul]
  rfl

def actions (P : Kernel A B) :
    BimoduleActions (BigradedDG.Morita.IndexedCategory.ofCategory A)
      (BigradedDG.Morita.IndexedCategory.ofCategory B) (fun i j => P.C (i, j)) where
  left i i' j := {
    op := act (P.column j)
    evenLinear_left := evenLinear_act_left (M := P.column j) (a := i) (b := i')
    evenLinear_right := evenLinear_act_right (P.column j) (a := i) (b := i')
    stable := transform_act (M := P.column j) (a := i) (b := i') }
  right i := rightPairing (P.row i)
  left_mul := fun {_ _ _ j} a b x => act_mul (M := P.column j) a b x
  right_mul := fun {i _ _ _} => rightPairing_mul (P.row i)
  left_right a x b := (commute P a (op (A := B) b) x).symm
  left_ident := fun {_ j} x => act_ident (M := P.column j) x
  right_ident := fun {i _} x => act_ident (M := P.row i) x

def bimodule (P : Kernel A B) :
    BigradedDG.Morita.Bimodule (BigradedDG.Morita.IndexedCategory.ofCategory A)
      (BigradedDG.Morita.IndexedCategory.ofCategory B) :=
  P.actions.bimodule

lemma leftAct_bimodule (P : Kernel A B) (a : GrassmannHom A i i') (x : GrassmannFiber P (i, j)) :
    leftAct P.bimodule a x = act (P.column j) a x :=
  P.actions.leftAct_bimodule a x

lemma rightAct_bimodule (P : Kernel A B) (b : GrassmannHom B j' j) (x : GrassmannFiber P (i, j)) :
    rightAct P.bimodule x b = act (P.row i) (op b) x :=
  P.actions.rightAct_bimodule x b

attribute [local irreducible] BigradedDG.Morita.Bimodule.duplex actions Grassmann.map
  Grassmann.leftAct Grassmann.rightAct Grassmann.act
set_option backward.isDefEq.respectTransparency false
def bimoduleMap (f : P ⟶ P') : P.bimodule ⟶ P'.bimodule :=
  bimoduleHom _ _ (fun i j => (DGModule.ev (A := A ⊗ opp.obj B) (i, j)).map f)
    (fun {i i' j} a x => by
      change send f (i', j) (leftAct P.bimodule a x) = leftAct P'.bimodule a (send f (i, j) x)
      erw [leftAct_bimodule P, leftAct_bimodule P', act_column P, act_column P', send_act])
    (fun {i j j'} x b => by
      change send f (i, j') (rightAct P.bimodule x b) = rightAct P'.bimodule (send f (i, j) x) b
      erw [rightAct_bimodule P, rightAct_bimodule P', act_row P, act_row P', send_act])

def toBimodules (A B : DG.DGCat) :
    Kernel A B ⥤ BigradedDG.Morita.Bimodule (BigradedDG.Morita.IndexedCategory.ofCategory A)
      (BigradedDG.Morita.IndexedCategory.ofCategory B) where
  obj := bimodule
  map := bimoduleMap
  map_id _ := rfl
  map_comp _ _ := rfl

lemma mapFiber_bimoduleMap (f : P ⟶ P') (i j) (x : GrassmannFiber P (i, j)) :
    mapFiber (bimoduleMap f) i j x = send f (i, j) x := rfl

lemma bimoduleMap_weakEq (f : P ⟶ P') :
    WeakEq (bimoduleMap f) ↔ WeakEq f :=
  ⟨fun h p => h p.1 p.2, fun h i j => h (i, j)⟩

lemma toBimodules_homotopical (A B : DG.DGCat) : Homotopical (toBimodules A B) :=
  fun _ _ f => (bimoduleMap_weakEq f).mpr

def recurry (P : Kernel A B) : (P.bimodule.kernel : Kernel A B) ≅ P :=
  assembleIso _ _ (fun p => Iso.refl (P.C p)) (by
    refine natural_tensorHom (M := P.bimodule.kernel) (N := P)
      (fun p => Grassmann.map (𝟙 (P.C p))) (fun _ => evenLinear_map _) ?_
    intro _ _ _ _ a b x
    erw [Grassmann.map_id, Grassmann.map_id, BigradedDG.Morita.Bimodule.kernel_act, leftAct_bimodule P, rightAct_bimodule P, op_unop (A := B), act_tensorHom P])

end DG.Kernel

namespace BigradedDG.Morita.Bimodule
variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

attribute [local irreducible] duplex Kernel.actions Grassmann.map Grassmann.leftAct
  Grassmann.rightAct Grassmann.act
set_option backward.isDefEq.respectTransparency false
def uncurrying (P : Morita.Bimodule A B) : P ≅ (P.kernel.bimodule : Morita.Bimodule A B) :=
  bimoduleHomIso _ _ (fun i j => Iso.refl (P.c i j))
    (fun _ _ => by
      erw [Iso.refl_hom, Iso.refl_hom, Grassmann.map_id, Grassmann.map_id, Kernel.leftAct_bimodule P.kernel, kernel_column P])
    (fun _ _ => by
      erw [Iso.refl_hom, Iso.refl_hom, Grassmann.map_id, Grassmann.map_id, Kernel.rightAct_bimodule P.kernel, kernel_row P, unop_op (A := B.toCategory)])

def kernels (A : IndexedCategory I) (B : IndexedCategory J) :
    Morita.Bimodule A B ≌ Kernel A.toCategory B.toCategory where
  functor := toKernel A B
  inverse := Kernel.toBimodules A.toCategory B.toCategory
  unitIso := NatIso.ofComponents (fun X => uncurrying X) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun X => Kernel.recurry X) (fun _ => rfl)
  functor_unitIso_comp _ := by rfl

end BigradedDG.Morita.Bimodule

namespace DG.Ho

set_option backward.isDefEq.respectTransparency false

universe u v u' v'
variable {C : Type u} [Category.{v} C] [Relative C]
variable {D : Type u'} [Category.{v'} D] [Relative D]

def liftEquivalence (e : C ≌ D) (d : Homotopical e.functor) (r : Homotopical e.inverse) :
    Ho C ≌ Ho D where
  functor := d.lift
  inverse := r.lift
  unitIso := NatIso.ofComponents (fun x => (localizationFunctor C).mapIso (e.unitIso.app x.obj))
    (fun {x y} f => Ho.naturality (𝟭 _) (d.lift ⋙ r.lift)
      (fun z => ho (e.unit.app z)) (by
        intro _ _ _
        simp only [Functor.id_map, Functor.comp_map, Homotopical.lift_map, Homotopical.map_ho,
            ← ho_comp]
        exact congrArg ho (e.unit.naturality _)) (x := x.obj) (y := y.obj) f)
  counitIso := NatIso.ofComponents (fun x => (localizationFunctor D).mapIso (e.counitIso.app x.obj))
    (fun {x y} f => Ho.naturality (r.lift ⋙ d.lift) (𝟭 _)
      (fun z => ho (e.counit.app z)) (by
        intro _ _ _
        simp only [Functor.id_map, Functor.comp_map, Homotopical.lift_map, Homotopical.map_ho,
            ← ho_comp]
        exact congrArg ho (e.counit.naturality _)) (x := x.obj) (y := y.obj) f)
  functor_unitIso_comp x := by
    change d.map (ho (e.unitIso.hom.app x.obj)) ≫ ho (e.counitIso.hom.app (e.functor.obj x.obj)) = _
    rw [Homotopical.map_ho, ← ho_comp]
    exact (congrArg ho (e.functor_unitIso_comp x.obj)).trans (ho_id _)

end DG.Ho

def BigradedDG.Morita.Bimodule.kernelsHo {I J : Type} (A : BigradedDG.Morita.IndexedCategory I)
    (B : BigradedDG.Morita.IndexedCategory J) :
    Ho (BigradedDG.Morita.Bimodule A B) ≌ Ho (Kernel A.toCategory B.toCategory) :=
  Ho.liftEquivalence (BigradedDG.Morita.Bimodule.kernels A B)
    (BigradedDG.Morita.Bimodule.toKernel_derives A B) (Kernel.toBimodules_homotopical A.toCategory
      B.toCategory)

def DG.Kernel.derivedEquivalence (A B : DG.DGCat) :
    Ho (Kernel A B) ≌ Ho (BigradedDG.Morita.Bimodule (BigradedDG.Morita.IndexedCategory.ofCategory
          A) (BigradedDG.Morita.IndexedCategory.ofCategory B)) :=
  (BigradedDG.Morita.Bimodule.kernelsHo (BigradedDG.Morita.IndexedCategory.ofCategory A)
      (BigradedDG.Morita.IndexedCategory.ofCategory B)).symm

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory Category Functor Limits MorphismProperty

variable {I J : Type} (A : BigradedDG.Morita.IndexedCategory I)
  (B : BigradedDG.Morita.IndexedCategory J)

namespace BigradedDG.Morita.Bimodule

instance : HasColimitsOfSize.{0, 0} (Morita.Bimodule A B) :=
  ⟨fun _ _ => Adjunction.hasColimitsOfShape_of_equivalence (kernels A B).functor⟩

instance : HasCofFactorization (Morita.Bimodule A B) :=
  TransportedFactorization.hasCofFactorization (kernels A B)

instance : CofCategory (Morita.Bimodule A B) :=
  TransportedFactorization.cofCategory _ (fun _ _ f => (kernelMap_weakEquiv f).symm)

instance : LeftProper (Morita.Bimodule A B) :=
  TransportedFactorization.leftProper _ (fun _ _ f => (kernelMap_weakEquiv f).symm)

end BigradedDG.Morita.Bimodule

variable {A B} {P Q : BigradedDG.Morita.Bimodule A B}

namespace DG.DerivedHom

lemma isIso_of_fiberH (u : DerivedHom P Q)
    (h : ∀ i j, Function.Bijective (fiberH u (i := i) (j := j))) :
    IsIso u := by
  obtain ⟨_, p, _, g, q, hp, hq, e⟩ := cofibrationAxioms.zig u
  have := hp.isIso
  have := hq.isIso
  have wg : WeakEq g := by
    intro i j
    apply (BigradedDG.quasi_iff_total _).mpr
    change Function.Bijective (g.mapCohomology (i := i) (j := j))
    rw [← funext (fiberH_ho g), ← e, funext (fiberH_comp _ _), funext (fiberH_comp _ _)]

    exact (fiberH_bijective (ho q) i j).comp ((h _ _).comp (fiberH_bijective (ho p) i j))
  have := wg.isIso
  have : u = inv (ho p) ≫ ho g ≫ inv (ho q) := by rw [← e]; simp
  rw [this]
  infer_instance

theorem exists_derivedEquiv_of_isIso (u : DerivedHom P Q) [IsIso u] :
    ∃ z : BigradedDG.Morita.DerivedEquivalence P Q, z.derivedHom = u := by
  obtain ⟨_, p, _, g, q, hp, hq, e⟩ := cofibrationAxioms.zig u
  have := hp.isIso
  have := hq.isIso
  have wg : WeakEq g := CofCategory.sat _ (by rw [← e]; infer_instance)
  refine ⟨(.backward p hp : BigradedDG.Morita.DerivedEquivalence _ _).trans
      ((.forward g (fun _ => wg) : BigradedDG.Morita.DerivedEquivalence _ _).trans
        (.backward q hq)), ?_⟩
  rw [BigradedDG.Morita.Zigzag.trans_derivedHom, BigradedDG.Morita.Zigzag.trans_derivedHom,
      BigradedDG.Morita.Zigzag.backward_derivedHom, BigradedDG.Morita.Zigzag.forward_derivedHom,
      BigradedDG.Morita.Zigzag.backward_derivedHom]
  change hp.isoHo.inv ≫ ho g ≫ hq.isoHo.inv = u
  rw [← e, ← hp.isoHo_hom, ← hq.isoHo_hom]
  simp only [assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, comp_id]

end DG.DerivedHom

end

end OAI.CategoryTheory
