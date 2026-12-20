module
public import OAI.NumberTheory.BSD.C06.Transfer.Shape
public import OAI.NumberTheory.BSD.C06.Transfer.TileSMC
public import OAI.NumberTheory.BSD.Cat.Gen.TensorBasic
public import OAI.NumberTheory.BSD.Cat.SMC.Prod

/-!
# Symmetric monoidal structure of transfer shapes

Adapter to the SMC API. We record split coherence including
coefficients in the first factor, and monoidal structure on
pure tile and pure coefficient functors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer.Shape
open Cat Cat.SMC ShaFiniteness
open scoped ShaFiniteness.AddSeed

variable {N : Stage} [N.Tensor] (P : Shape N)

abbrev pairs (N : Stage) : SMC :=
  (Tile.smc ℚ).prod N.smc

@[implicit_reducible] def pair (a : Tile ℚ) (X : N.Obj) : (pairs N).Obj := (a,X)

def functor : (pairs N).Fun P.S.smc where
  obj X := P.atom X.1 X.2
  map f := P.map f.1 f.2
  map_id _ := P.map_id _ _
  map_comp _ _ := P.map_comp ..

instance : P.functor.Monoidal where
  unit := P.unit.toSMC
  tens X Y := (P.tens X.1 Y.1 X.2 Y.2).toSMC
  naturality f g := P.tens_nat f.1 g.1 f.2 g.2
  assoc X Y Z := P.assoc X.1 Y.1 Z.1 X.2 Y.2 Z.2
  braid X Y := P.braid X.1 Y.1 X.2 Y.2
  unitLeft X := P.unitLeft X.1 X.2
  unitRight X := P.unitRight X.1 X.2

/-- Package a shape using a monoidal functor out of the category of pairs. -/
@[implicit_reducible] def ofFunctor (S : AddSeed.{2,1}) [S.Tensor] (F : (pairs N).Fun S.smc)
    [μ : F.Monoidal]
    (h : ∀ (X Y : (pairs N).Obj) (f : X.1 ⟶ˢ Y.1) (g g' : X.2 ⟶ₒ Y.2),
      let k : (X.2 ⟶ₒ Y.2) → S.Hom (F.obj X) (F.obj Y) := fun v => F.map (X := X) (Y := Y) (f,v)
      k (g + g') = k g + k g') :
    Shape N where
  S := S
  atom a X := F.obj (pair a X)
  map {a b X Y} f u := F.map (X := pair a X) (Y := pair b Y) (f,u)
  map_id a X := F.map_id (pair a X)
  map_comp {a b c X Y Z} g f v u := F.map_comp
    (X := pair a X) (Y := pair b Y) (Z := pair c Z) (g,v) (f,u)
  map_add {a b X Y} f u v := h (pair a X) (pair b Y) f u v
  tens a b X Y := .ofSMC (F.tensIso (pair a X) (pair b Y))
  unit := .ofSMC F.unitIso
  tens_nat {a a' b b' X X' Y Y'} f g φ ψ :=
    F.tensIso_nat (X := pair a X) (Y := pair b Y)
      (X' := pair a' X') (Y' := pair b' Y') (f,φ) (g,ψ)
  assoc a b c X Y Z := μ.assoc (pair a X) (pair b Y) (pair c Z)
  braid a b X Y := μ.braid (pair a X) (pair b Y)
  unitLeft a X := μ.unitLeft (pair a X)
  unitRight a X := μ.unitRight (pair a X)

/-- Embedding of pure tiles. -/
def genFunctor : (Tile.smc ℚ).Fun P.S.smc :=
  P.functor.comp ((Fun.identity _).pair (toUnit _ _))

instance : P.genFunctor.Monoidal := by unfold genFunctor; infer_instance

theorem genFunctor_obj (a : Tile ℚ) : P.genFunctor.obj a.sObj = P.S.sObj (P.gen a) := rfl
theorem genFunctor_map {a b : Tile ℚ} (f : a.Edge b) :
    P.genFunctor.map f = P.genMap f := rfl
theorem genFunctor_tensIso (a b : Tile ℚ) :
    P.genFunctor.tensIso a.sObj b.sObj = (P.genSplit a b).toSMC := by
  apply Obj.Iso.ext
  rfl

theorem genFunctor_unitIso : P.genFunctor.unitIso = P.unit.toSMC := by
  apply Obj.Iso.ext
  change P.unit.hom ∘ₚ P.map (Tile.unit ℚ).id N.unit.id = _
  rw [P.map_id, P.S.comp_id]
  rfl

/-- Additive embedding of pure coefficients. -/
@[implicit_reducible] def coeffFunctor : N.toAddSeed.AddFun P.S := P.coeff (Tile.unit ℚ)

set_option smartUnfolding false in
instance : P.coeffFunctor.Monoidal :=
  AddSeed.AddFun.monoidalOfSMC _ (inferInstance :
    (P.functor.comp ((toUnit _ _).pair (Fun.identity N.smc))).Monoidal)

theorem coeffFunctor_unitIso : P.coeffFunctor.unitIso = P.unit := by
  apply AddSeed.Iso.ext
  change P.unit.hom ∘ₚ P.map (Tile.unit ℚ).id N.unit.id = _
  rw [P.map_id, P.S.comp_id]

theorem coeffFunctor_tensIso_hom (X Y : N.Obj) :
    (P.coeffFunctor.tensIso X Y).hom =
    (P.tens _ _ X Y).hom ∘ₚ P.map ((Tile.unit ℚ).sObj.unitRight.inv) (X ⊗ₒ Y).id := rfl

section

variable {C D : SMC} [C.Tensor] [D.Tensor]
  (F : C.Fun D) [F.Monoidal] {X Y Z V W L R : C.Obj}

/-- Transport coherence of splitting arrows through a monoidal functor. -/
private theorem split_transport
    (g : V ⟶ˢ X ⊗ˢ Y) (h : W ⟶ˢ Y ⊗ˢ Z)
    (l : L ⟶ˢ V ⊗ˢ Z) (r : R ⟶ˢ X ⊗ˢ W) (k : L ⟶ˢ R)
    (e : X.id ⊗ʰ h ∘ˢ r ∘ˢ k = (X.assoc Y Z).hom ∘ˢ g ⊗ʰ Z.id ∘ˢ l) :
    (F.obj X).id ⊗ʰ ((F.tensIso _ _).hom ∘ˢ F.map h) ∘ˢ
      ((F.tensIso _ _).hom ∘ˢ F.map r) ∘ˢ F.map k =
    ((F.obj X).assoc (F.obj Y) (F.obj Z)).hom ∘ˢ
      ((F.tensIso _ _).hom ∘ˢ F.map g) ⊗ʰ (F.obj Z).id ∘ˢ
      ((F.tensIso _ _).hom ∘ˢ F.map l) := by
  rw [Obj.Hom.assoc (F.tensIso _ _).hom, ← F.map_comp,
    F.tensIso_combo_l, F.tensIso_combo_r, e, F.map_comp,
    ← Obj.Hom.assoc (F.tensIso _ _).hom, ← Obj.Hom.assoc]
  unfold Fun.tensIso
  rw [Fun.Monoidal.assoc (F := F)]
  simp only [Obj.Hom.assoc]

end

private def splitArrow (a b : Tile ℚ) (X : N.Obj) :
    pair (a.block b) X ⟶ˢ pair a X ⊗ˢ pair b N.unit :=
  ((a.block b).id, X.unitRight.symm.hom)

theorem split_assoc (a b c : Tile ℚ) (X : N.Obj) :
    P.S.id (P.atom a X) ⊗ₘₚ (P.genSplit b c).hom ∘ₚ
      (P.split a (b.block c) X).hom ∘ₚ P.map (Tile.assoc a b c) X.id =
    (P.S.associator _ _ _).hom ∘ₚ (P.split a b X).hom ⊗ₘₚ P.S.id (P.gen c) ∘ₚ
      (P.split (a.block b) c X).hom := by
  refine split_transport P.functor
    (splitArrow a b X) (splitArrow b c N.unit)
    (splitArrow (a.block b) c X) (splitArrow a (b.block c) X)
    (Tile.assoc a b c, X.id) ?_
  apply Prod.ext
  · let z := Tile.assoc a b c
    change (a.id.block (b.block c).id).comp ((a.block (b.block c)).id.comp z) =
      z.comp (((a.block b).id.block c.id).comp ((a.block b).block c).id)
    simp
  · have e := Obj.coact_unit X.sObj
    exact congrArg (· ∘ˢ X.sObj.unitRight.inv) e

/-- Factor an atom as coefficient times generator. -/
def factor (a : Tile ℚ) (X : N.Obj) :
    P.atom a X ≅ₚ P.coeffFunctor.obj X ⊗ₚ P.gen a :=
  let u := (Tile.unit ℚ).block a
  (P.perm u a _ (Tile.unitLeft_width _) X).symm.trans (P.split _ _ _)

theorem factor_hom (a : Tile ℚ) (X : N.Obj) :
    (P.factor a X).hom =
      (P.split _ _ _).hom ∘ₚ P.map (a.sObj.unitLeft.inv) X.id := rfl

private theorem inverse_nat {a b : Tile ℚ} (f : a.Edge b) :
    Tile.Edge.comp (b.sObj.unitLeft.inv) f =
      ((Tile.unit ℚ).id.block f).comp a.sObj.unitLeft.inv := by
  change b.sObj.unitLeft.inv ∘ˢ f =
    (Tile.smc ℚ).unit.id ⊗ʰ (show a.sObj ⟶ˢ b.sObj from f) ∘ˢ a.sObj.unitLeft.inv
  apply b.sObj.unitLeft.cancel_left
  rw [Obj.Iso.hom_inv_assoc, ← Obj.Hom.assoc, Obj.unitLeft_nat,
    Obj.Hom.assoc, Obj.Iso.hom_inv, Obj.Hom.comp_id]

theorem factor_nat {a b : Tile ℚ} {X Y : N.Obj} (f : a.Edge b) (u : X ⟶ₒ Y) :
    (P.factor b Y).hom ∘ₚ P.map f u =
      P.coeffFunctor.map u ⊗ₘₚ P.genMap f ∘ₚ (P.factor a X).hom := by
  rw [P.factor_hom, P.factor_hom, P.S.assoc, ← P.map_comp, inverse_nat]
  have e : Y.id ∘ₒ u = u ∘ₒ X.id := rfl
  rw [e, P.map_comp, ← P.S.assoc, P.split_nat, P.S.assoc]
  rfl

end OAI.NumberTheory.BSD.Transfer.Shape
