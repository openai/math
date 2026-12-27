module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.SliceCost

/-!
# Category of Banach objects with sliced morphisms

Morphisms are linear maps of the restricted sheaves, satisfying
operator-cost continuity. This file provides the category itself
and the scalar and slice restrictions. See `OverBan` for the
operator-cost structure and comparison with the unsliced category.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {U V W : P.C}

namespace BanSlice

structure Hom (X Y : BanSlice 𝕜 U) where
  hom : X.obj ⟶ Y.obj
  linear : X.scalar.Inter Y.scalar hom
  cont : Cont X Y hom

variable {X Y Z : BanSlice 𝕜 U}

theorem Hom.inj {f g : Hom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (BanSlice 𝕜 U) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, X.scalar.inter_id, cont_id X⟩
  comp f g := ⟨f.hom ≫ g.hom, f.linear.comp g.linear, f.cont.comp g.cont⟩
  id_comp f := Hom.inj (Category.id_comp f.hom)
  comp_id f := Hom.inj (Category.comp_id f.hom)
  assoc f g h := Hom.inj (Category.assoc f.hom g.hom h.hom)

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.inj h

@[simp] theorem id_hom : Hom.hom (𝟙 X) = 𝟙 X.obj := rfl

@[simp] theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

def homSubgroup (X Y : BanSlice 𝕜 U) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := {f | X.scalar.Inter Y.scalar f ∧ Cont X Y f}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  neg_mem' hf := ⟨hf.1.neg, hf.2.neg⟩
  zero_mem' := ⟨Scalars.inter_zero _ _, cont_zero X Y⟩

def homEquiv (X Y : BanSlice 𝕜 U) : (X ⟶ Y) ≃ homSubgroup X Y where
  toFun f := ⟨f.hom, f.linear, f.cont⟩
  invFun f := ⟨f.val, f.property.1, f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Preadditive (BanSlice 𝕜 U) where
  homGroup X Y := Equiv.addCommGroup (homEquiv X Y)
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

@[simp] theorem zero_hom : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl
@[simp] theorem neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := rfl
@[simp] theorem sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := rfl
@[simp] theorem nsmul_hom (f : X ⟶ Y) (n : ℕ) : (n • f).hom = n • f.hom := rfl
@[simp] theorem zsmul_hom (f : X ⟶ Y) (n : ℤ) : (n • f).hom = n • f.hom := rfl

/-- Forgetting down to sliced reduced abelian sheaves. -/
@[instance_reducible]
def forget (𝕜 : Type) [RCLike 𝕜] (U : P.C) : BanSlice 𝕜 U ⥤ SliceR U where
  obj X := X.obj
  map f := f.hom

instance : (forget 𝕜 U).Additive where

instance : (forget 𝕜 U).Faithful where
  map_injective h := hom_ext h

@[simp] theorem forget_obj : (forget 𝕜 U).obj X = X.obj := rfl
@[simp] theorem forget_map (f : X ⟶ Y) : (forget 𝕜 U).map f = f.hom := rfl

@[simp] theorem sum_hom {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom := by
  exact (forget 𝕜 U).map_sum f s

instance (f : X ⟶ Y) [IsIso f] : IsIso f.hom := by
  change IsIso ((forget 𝕜 U).map f); infer_instance

@[simp] theorem inv_hom (f : X ⟶ Y) [IsIso f] : (inv f).hom = inv f.hom :=
  (forget 𝕜 U).map_inv f

@[simp] theorem mk_hom (f : X.obj ⟶ Y.obj) (h c) : (Hom.mk f h c).hom = f := rfl

@[reassoc] theorem Hom.comm (f : X ⟶ Y) (a : 𝕜) :
    X.scalar a ≫ f.hom = f.hom ≫ Y.scalar a := f.linear a

def action (X : BanSlice 𝕜 U) : Scalars 𝕜 X where
  toFun a := ⟨_, X.scalar.inter_self a, cont_scalar X a⟩
  zero' := hom_ext X.scalar.zero
  one' := hom_ext X.scalar.one
  add' a b := hom_ext (X.scalar.add a b)
  mul' a b := hom_ext (X.scalar.mul a b)

@[simp] theorem action_hom (a : 𝕜) : (X.action a).hom = X.scalar a := rfl

instance : Linear 𝕜 (BanSlice 𝕜 U) :=
  Scalars.linear action fun f a => hom_ext (f.linear a)

theorem smul_hom (a : 𝕜) (f : X ⟶ Y) :
    (a • f).hom = f.hom ≫ Y.scalar a := rfl

theorem action_eq_smul (a : 𝕜) : X.action a = a • 𝟙 X := (Category.id_comp _).symm

instance : Linear ℝ (BanSlice 𝕜 U) := restrictLinear _ (algebraMap ℝ 𝕜)

theorem smul_real_hom (a : ℝ) (f : X ⟶ Y) :
    (a • f).hom = f.hom ≫ Y.scalar a := rfl

instance : IsScalarTower ℝ 𝕜 (X ⟶ Y) where
  smul_assoc a b f := by rw [Algebra.smul_def]; exact mul_smul _ b f

instance : IsScalarTower ℝ 𝕜 (End X) := inferInstanceAs (IsScalarTower ℝ 𝕜 (X ⟶ X))

/-- Restrict scalars to real. -/
@[instance_reducible]
def real (X : BanSlice 𝕜 U) : BanSlice ℝ U := ⟨X.base.real⟩

@[simp] theorem real_obj : X.real.obj = X.obj := rfl
@[simp] theorem real_base : X.real.base = X.base.real := rfl
@[simp] theorem real_ball (r) : X.real.ball r = X.ball r := rfl
@[simp] theorem real_scalar (a : ℝ) : X.real.scalar a = X.scalar a := rfl
theorem real_self (X : BanSlice ℝ U) : X.real = X := rfl

def Hom.real (f : X ⟶ Y) : X.real ⟶ Y.real := ⟨f.hom, (fun a => f.linear a), f.cont⟩
@[simp] theorem real_hom (f : X ⟶ Y) : f.real.hom = f.hom := rfl

@[instance_reducible]
def forgetReal (𝕜 : Type) [RCLike 𝕜] (U : P.C) : BanSlice 𝕜 U ⥤ BanSlice ℝ U where
  obj X := X.real
  map f := f.real
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem forgetReal_obj : (forgetReal 𝕜 U).obj X = X.real := rfl
@[simp] theorem forgetReal_map (f : X ⟶ Y) : (forgetReal 𝕜 U).map f = f.real := rfl

instance : (forgetReal 𝕜 U).Additive where
  map_add := rfl

instance : (forgetReal 𝕜 U).Linear ℝ where
  map_smul := by intros; rfl

instance : (forgetReal 𝕜 U).Faithful where
  map_injective h := by
    have e := congrArg Hom.hom h
    exact hom_ext e

theorem forgetReal_comp_forget : forgetReal 𝕜 U ⋙ forget ℝ U = forget 𝕜 U := rfl

@[simp] theorem id_real : Hom.real (𝟙 X) = 𝟙 X.real := rfl
@[simp] theorem comp_real (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).real = f.real ≫ g.real := rfl

instance (f : X ⟶ Y) [IsIso f] : IsIso f.real :=
  inferInstanceAs (IsIso ((forgetReal 𝕜 U).map f))

@[simp] theorem inv_real (f : X ⟶ Y) [IsIso f] : (inv f).real = inv f.real :=
  (forgetReal 𝕜 U).map_inv f

@[simp] theorem zero_real : (0 : X ⟶ Y).real = 0 := rfl
@[simp] theorem add_real (f g : X ⟶ Y) : (f + g).real = f.real + g.real := rfl
@[simp] theorem neg_real (f : X ⟶ Y) : (-f).real = -f.real := rfl
@[simp] theorem sub_real (f g : X ⟶ Y) : (f - g).real = f.real - g.real := rfl
@[simp] theorem smul_real (r : ℝ) (f : X ⟶ Y) : (r • f).real = r • f.real := rfl

theorem real_injective : Function.Injective (fun f : X ⟶ Y => f.real) :=
  (forgetReal 𝕜 U).map_injective

/-- Iso on underlying sliced sheaves. -/
def isoHom (e : X ≅ Y) : X.obj ≅ Y.obj := (forget 𝕜 U).mapIso e

@[simp] theorem isoHom_hom (e : X ≅ Y) : (isoHom e).hom = e.hom.hom := rfl
@[simp] theorem isoHom_inv (e : X ≅ Y) : (isoHom e).inv = e.inv.hom := rfl

@[simp] theorem Hom.apply_scalar (f : X ⟶ Y) (z : 𝕜) (a : V ⟶ U) (x : X.base.obj V) :
    f.hom a (X.base.scalar z x) = Y.base.scalar z (f.hom a x) :=
  linear_iff.mp f.linear z a x

theorem isIso_of_inv_cont (f : X ⟶ Y) [IsIso f.hom]
    (h : Cont Y X (inv f.hom)) : IsIso f :=
  ⟨⟨⟨inv f.hom, f.linear.inv, h⟩, hom_ext (IsIso.hom_inv_id _),
    hom_ext (IsIso.inv_hom_id _)⟩⟩

instance : (forgetReal 𝕜 U).ReflectsIsomorphisms where
  reflects f hf := by
    change IsIso f.real at hf
    have : IsIso f.hom := inferInstanceAs (IsIso f.real.hom)
    apply isIso_of_inv_cont
    have := (inv f.real).cont
    rw [inv_hom] at this
    exact this

abbrev over (X : BanSlice 𝕜 U) (V : P.C) := X.base.over V

/-- Restrict a sliced map. -/
def Hom.res (f : X ⟶ Y) (a : V ⟶ U) : X.over V ⟶ Y.over V where
  hom := (overMap a).map f.hom
  linear := f.linear.map (overMap a)
  cont := f.cont.restrict _

@[simp] theorem res_hom (f : X ⟶ Y) (a : V ⟶ U) :
    (f.res a).hom = (overMap a).map f.hom := rfl

@[simp] theorem res_id (f : X ⟶ Y) : f.res (𝟙 U) = f := hom_ext (overMap_id_map _)

theorem res_comp (f : X ⟶ Y) (a : V ⟶ U) (b : W ⟶ V) :
    f.res (b ≫ a) = (f.res a).res b := hom_ext (overMap_comp_map ..)

@[simp] theorem id_res (a : V ⟶ U) : Hom.res (𝟙 X) a = 𝟙 (X.over V) := rfl

@[simp] theorem comp_res (f : X ⟶ Y) (g : Y ⟶ Z) (a : V ⟶ U) :
    (f ≫ g).res a = f.res a ≫ g.res a := rfl

@[instance_reducible]
def restrict (𝕜 : Type) [RCLike 𝕜] (a : V ⟶ U) : BanSlice 𝕜 U ⥤ BanSlice 𝕜 V where
  obj X := X.over V
  map f := f.res a
  map_id _ := rfl
  map_comp _ _ := rfl

variable (a : V ⟶ U)

@[simp] theorem restrict_obj : (restrict 𝕜 a).obj X = X.over V := rfl
@[simp] theorem restrict_map (f : X ⟶ Y) : (restrict 𝕜 a).map f = f.res a := rfl

instance : (restrict 𝕜 a).Additive where
  map_add := rfl
instance : (restrict 𝕜 a).Linear 𝕜 where
  map_smul := by intros; rfl
instance : (restrict 𝕜 a).Linear ℝ where
  map_smul := by intros; rfl

instance (f : X ⟶ Y) [IsIso f] : IsIso (f.res a) :=
  inferInstanceAs (IsIso ((restrict 𝕜 a).map f))

@[simp] theorem inv_res (f : X ⟶ Y) [IsIso f] : (inv f).res a = inv (f.res a) :=
  (restrict 𝕜 a).map_inv f

@[simp] theorem zero_res : (0 : X ⟶ Y).res a = 0 := rfl
@[simp] theorem add_res (f g : X ⟶ Y) : (f + g).res a = f.res a + g.res a := rfl
@[simp] theorem neg_res (f : X ⟶ Y) : (-f).res a = -(f.res a) := rfl
@[simp] theorem sub_res (f g : X ⟶ Y) : (f - g).res a = f.res a - g.res a := rfl
@[simp] theorem smul_res (f : X ⟶ Y) (z : 𝕜) : (z • f).res a = z • f.res a := rfl
@[simp] theorem real_smul_res (f : X ⟶ Y) (r : ℝ) : (r • f).res a = r • f.res a := rfl

@[simp] theorem sum_res {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).res a = ∑ i ∈ s, (f i).res a :=
  (restrict 𝕜 a).map_sum f s

theorem eq_of_loc {f g : X ⟶ Y} (h : Loc (fun a => f.res a = g.res a)) : f = g :=
  hom_ext (SliceR.eq_of_loc _ _ (h.mono fun _ e => congrArg Hom.hom e))

end BanSlice

@[simp] theorem Ban.over_base (X : Ban 𝕜 P) : (X.over U).base = X := rfl
@[simp] theorem Ban.over_obj (X : Ban 𝕜 P) : (X.over U).obj = X.obj.over U := rfl

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
