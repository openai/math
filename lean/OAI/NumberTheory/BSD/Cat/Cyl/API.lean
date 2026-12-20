module
public import OAI.NumberTheory.BSD.Cat.Gen.Tensor
public import OAI.NumberTheory.BSD.Cat.Henkin.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace OAI.NumberTheory.ShaFiniteness
open HeckeWeil.AR
open AddSeed

namespace AddSeed.Model

variable {S : AddSeed.{u,v}} [S.Tensor] {C : Stage}

/-- Cylinder data on generators for reconstructing a tensor product on
the whole category. We use right cylinders (tensor on the right by `Y`);
left cylinders are given by braiding. -/
structure Cyl (M : S.Model C) where
  right (Y : S.Obj) {X : S.Obj} (U : (M.obj X).Cut) : (M.obj (X ⊗ₚ Y)).Cut
  bot (Y X) : right Y (⊥ : (M.obj X).Cut) = ⊥
  top (Y X) : right Y (⊤ : (M.obj X).Cut) = ⊤
  inf (Y) {X} (U V : (M.obj X).Cut) :
    right Y (U ⊓ V) = right Y U ⊓ right Y V
  pre (Y) {X X' : S.Obj} (f : X ⟶ₚ X') (U : (M.obj X').Cut) :
    right Y ((M.map f).comap U) = (M.map (f ⊗ₘₚ S.id Y)).comap (right Y U)
  natural {Y Y' : S.Obj} (g : Y ⟶ₚ Y') {X} (U : (M.obj X).Cut) :
    (M.map (S.id X ⊗ₘₚ g)).map (right Y U) ≤ right Y' U
  assoc (Y Z) {X} (U : (M.obj X).Cut) :
    (M.map (S.associator X Y Z).hom).map (right Z (right Y U)) = right (Y ⊗ₚ Z) U
  right_unit {X} (U : (M.obj X).Cut) :
    (M.map (S.unitRight X).hom).map (right S.unit U) = U
  vol_unit : (M.obj S.unit).vol = 1
  rectangle {X Y} (U : (M.obj X).Cut) (V : (M.obj Y).Cut) :
    len (right Y U ⊓ (M.map (S.braid Y X).hom).map (right X V)) = len U * len V

variable {M : S.Model C}

def Cyl.left (p : M.Cyl) (X : S.Obj) {Y} (V : (M.obj Y).Cut) :
    (M.obj (X ⊗ₚ Y)).Cut :=
  (M.map (S.braid Y X).hom).map (p.right X V)

/-- A tensor structure extending these cylinders. -/
structure Cyl.Realizes (p : M.Cyl) [C.Tensor] [M.Monoidal] : Prop where
  right (Y) {X} (U : (M.obj X).Cut) : M.rightCut Y U = p.right Y U
  left (X) {Y} (V : (M.obj Y).Cut) : M.leftCut X V = p.left X V

end AddSeed.Model

/-- Cylinder reconstruction API. -/
class CylAPI : Prop where
  build {S : AddSeed.{u,v}} [S.Tensor] {C : Stage} [C.Strict] {M : S.Model C}
    (p : M.Cyl) (h : M.Generates) :
    ∃ (_ : C.Tensor) (_ : M.Monoidal), C.TensorFlat ∧ C.TensorVol ∧ p.Realizes

/-- Reconstruct a tensor product extending the given cylinders. -/
theorem AddSeed.Model.Cyl.reconstruct
    [CylAPI.{u,v}] {S : AddSeed.{u,v}} [S.Tensor] {C : Stage} [C.Strict] {M : S.Model C}
    (p : M.Cyl) (h : M.Generates) :
    ∃ (_ : C.Tensor) (_ : M.Monoidal), C.TensorFlat ∧ C.TensorVol ∧ p.Realizes :=
  CylAPI.build p h

namespace Doctrine

variable {S : AddSeed.{u,v}} [S.Tensor]

/-- A version using abstract predicate semantics. Since each cut lattice
is implemented with a preorder, we ask for two-sided inequalities. -/
structure Cyl (D : Doctrine S) where
  right (Y : S.Obj) {X} (U : D.Cut X) : D.Cut (X ⊗ₚ Y)
  mono (Y) {X} : Monotone (right Y (X := X))
  bot (Y X) : right Y (⊥ : D.Cut X) ≤ ⊥
  top (Y X) : ⊤ ≤ right Y (⊤ : D.Cut X)
  inf (Y) {X} (U V : D.Cut X) :
    right Y (U ⊓ V) ≤ right Y U ⊓ right Y V ∧ right Y U ⊓ right Y V ≤ right Y (U ⊓ V)
  pre (Y) {X X' : S.Obj} (f : X ⟶ₚ X') (U : D.Cut X') :
    right Y (D.pull f U) ≤ D.pull (f ⊗ₘₚ S.id Y) (right Y U) ∧
    D.pull (f ⊗ₘₚ S.id Y) (right Y U) ≤ right Y (D.pull f U)
  natural {Y Y' : S.Obj} (g : Y ⟶ₚ Y') {X} (U : D.Cut X) :
    D.push (S.id X ⊗ₘₚ g) (right Y U) ≤ right Y' U
  assoc (Y Z) {X} (U : D.Cut X) :
    D.push (S.associator X Y Z).hom (right Z (right Y U)) ≤ right (Y ⊗ₚ Z) U ∧
    right (Y ⊗ₚ Z) U ≤ D.push (S.associator X Y Z).hom (right Z (right Y U))
  right_unit {X} (U : D.Cut X) :
    D.push (S.unitRight X).hom (right S.unit U) ≤ U ∧
    U ≤ D.push (S.unitRight X).hom (right S.unit U)
  vol_unit : D.wt (⊤ : D.Cut S.unit) = 1
  rectangle {X Y} (U : D.Cut X) (V : D.Cut Y) :
    D.wt (right Y U ⊓ D.push (S.braid Y X).hom (right X V)) = D.wt U * D.wt V

namespace Cyl

variable {D : Doctrine S} (p : D.Cyl) {C : Stage} (R : D.Realization C)

def left (X : S.Obj) {Y} (V : D.Cut Y) : D.Cut (X ⊗ₚ Y) :=
  D.push (S.braid Y X).hom (p.right X V)

structure Realizes [C.Tensor] [R.toModel.Monoidal] : Prop where
  right (Y) {X} (U : D.Cut X) : R.toModel.rightCut Y (R.cut U) = R.cut (p.right Y U)
  left (X) {Y} (V : D.Cut Y) : R.toModel.leftCut X (R.cut V) = R.cut (p.left X V)

/-- Extend to a tensor structure on any strict realization. -/
theorem reconstruct [CylAPI.{u,v}] [C.Strict] :
    ∃ (_ : C.Tensor) (_ : R.toModel.Monoidal),
      C.TensorFlat ∧ C.TensorVol ∧ p.Realizes R := by
  let right (Y : S.Obj) {X} (U : (R.obj X).Cut) : (R.obj (X ⊗ₚ Y)).Cut :=
    R.cut (p.right Y ((R.surj X U).choose))
  have eqn (Y : S.Obj) {X} (U : D.Cut X) : right Y (R.cut U) = R.cut (p.right Y U) := by
    obtain ⟨l,r⟩ := R.cut_eq.mp (R.surj X (R.cut U)).choose_spec
    exact R.cut_eq.mpr ⟨p.mono Y l, p.mono Y r⟩
  let q : R.toModel.Cyl := {
    right := right
    bot := fun Y X => by
      rw [← R.cut_bot, eqn, ← R.cut_bot]
      exact R.cut_eq.mpr ⟨p.bot Y X,bot_le⟩
    top := fun Y X => by
      rw [← R.cut_top, eqn, ← R.cut_top]
      exact R.cut_eq.mpr ⟨le_top,p.top Y X⟩
    inf := fun Y {X} U V => by
      obtain ⟨U,rfl⟩ := R.surj X U
      obtain ⟨V,rfl⟩ := R.surj X V
      rw [← R.cut_inf, eqn, eqn, eqn, ← R.cut_inf]
      exact R.cut_eq.mpr (p.inf Y U V)
    pre := fun Y {_ _} f U => by
      obtain ⟨U,rfl⟩ := R.surj _ U
      rw [← R.cut_pull, eqn, eqn, ← R.cut_pull]
      exact R.cut_eq.mpr (p.pre Y f U)
    natural := fun {_ _} g {_} U => by
      obtain ⟨U,rfl⟩ := R.surj _ U
      rw [eqn, eqn, ← R.cut_push]
      exact R.cut_le.mpr (p.natural g U)
    assoc := fun Y Z {_} U => by
      obtain ⟨U,rfl⟩ := R.surj _ U
      rw [eqn Y U, eqn, eqn, ← R.cut_push]
      exact R.cut_eq.mpr (p.assoc Y Z U)
    right_unit := fun U => by
      obtain ⟨U,rfl⟩ := R.surj _ U
      rw [eqn, ← R.cut_push]
      exact R.cut_eq.mpr (p.right_unit U)
    vol_unit := R.vol_obj.trans p.vol_unit
    rectangle := fun U V => by
      obtain ⟨U,rfl⟩ := R.surj _ U
      obtain ⟨V,rfl⟩ := R.surj _ V
      rw [eqn, eqn, ← R.cut_push, ← R.cut_inf, R.len_cut, R.len_cut, R.len_cut]
      exact p.rectangle U V
  }
  obtain ⟨t,m,hf,hv,h⟩ := q.reconstruct R.gen
  refine ⟨t,m,hf,hv,⟨fun Y _ U => (h.right _ _).trans (eqn Y U),?_⟩⟩
  intro X Y V
  rw [h.left, left, R.cut_push, ← eqn]
  rfl

end Doctrine.Cyl
end ShaFiniteness

namespace BSD

/-- Provides `ShaFiniteness.CylAPI` instances at fixed generator universes ≤ 3. -/
class Cylinders : Prop where
  case00 : ShaFiniteness.CylAPI.{0,0}
  case01 : ShaFiniteness.CylAPI.{0,1}
  case02 : ShaFiniteness.CylAPI.{0,2}
  case03 : ShaFiniteness.CylAPI.{0,3}
  case10 : ShaFiniteness.CylAPI.{1,0}
  case11 : ShaFiniteness.CylAPI.{1,1}
  case12 : ShaFiniteness.CylAPI.{1,2}
  case13 : ShaFiniteness.CylAPI.{1,3}
  case20 : ShaFiniteness.CylAPI.{2,0}
  case21 : ShaFiniteness.CylAPI.{2,1}
  case22 : ShaFiniteness.CylAPI.{2,2}
  case23 : ShaFiniteness.CylAPI.{2,3}
  case30 : ShaFiniteness.CylAPI.{3,0}
  case31 : ShaFiniteness.CylAPI.{3,1}
  case32 : ShaFiniteness.CylAPI.{3,2}
  case33 : ShaFiniteness.CylAPI.{3,3}

namespace Cylinders
attribute [instance] case00 case01 case02 case03
attribute [instance] case10 case11 case12 case13
attribute [instance] case20 case21 case22 case23
attribute [instance] case30 case31 case32 case33

end Cylinders
end BSD
