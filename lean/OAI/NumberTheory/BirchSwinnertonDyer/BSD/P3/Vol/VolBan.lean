module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Gauge


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

/-- Banach objects over `𝕜`. -/
structure Ban (𝕜 : Type) [RCLike 𝕜] (P : Probe.{u}) where
  obj : P.RAb
  gauge : Banach 𝕜 obj

namespace Ban

abbrev ball (X : Ban 𝕜 P) := X.gauge.ball
abbrev scalar (X : Ban 𝕜 P) := X.gauge.scalar
abbrev rank (X : Ban 𝕜 P) := X.gauge.rank
protected abbrev Finite (X : Ban 𝕜 P) := FiniteBan X.obj
protected abbrev dim (X : Ban 𝕜 P) := Vol.dim X.obj

structure Hom (X Y : Ban 𝕜 P) where
  hom : X.obj ⟶ Y.obj
  linear : X.scalar.Inter Y.scalar hom

variable {X Y Z : Ban 𝕜 P}

theorem Hom.inj {f g : Hom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (Ban 𝕜 P) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, X.scalar.inter_id⟩
  comp f g := ⟨f.hom ≫ g.hom, f.linear.comp g.linear⟩
  id_comp f := Hom.inj (Category.id_comp f.hom)
  comp_id f := Hom.inj (Category.comp_id f.hom)
  assoc f g h := Hom.inj (Category.assoc f.hom g.hom h.hom)

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.inj h

@[simp] theorem id_hom : Hom.hom (𝟙 X) = 𝟙 X.obj := rfl

@[simp] theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

def homSubgroup (X Y : Ban 𝕜 P) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := {f | X.scalar.Inter Y.scalar f}
  add_mem' := Scalars.Inter.add
  neg_mem' := Scalars.Inter.neg
  zero_mem' := Scalars.inter_zero _ _

def homEquiv (X Y : Ban 𝕜 P) : (X ⟶ Y) ≃ homSubgroup X Y where
  toFun f := ⟨f.hom, f.linear⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Preadditive (Ban 𝕜 P) where
  homGroup X Y := Equiv.addCommGroup (homEquiv X Y)
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

@[simp] theorem zero_hom : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl
@[simp] theorem neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := rfl
@[simp] theorem sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := rfl
@[simp] theorem nsmul_hom (f : X ⟶ Y) (n : ℕ) : (n • f).hom = n • f.hom := rfl
@[simp] theorem zsmul_hom (f : X ⟶ Y) (n : ℤ) : (n • f).hom = n • f.hom := rfl

/-- Forgetting down to reduced abelian sheaves. -/
@[instance_reducible]
def forget (𝕜 : Type) [RCLike 𝕜] (P : Probe.{u}) : Ban 𝕜 P ⥤ P.RAb where
  obj X := X.obj
  map f := f.hom

instance : (forget 𝕜 P).Additive where

instance : (forget 𝕜 P).Faithful where
  map_injective h := hom_ext h

@[simp] theorem forget_obj : (forget 𝕜 P).obj X = X.obj := rfl
@[simp] theorem forget_map (f : X ⟶ Y) : (forget 𝕜 P).map f = f.hom := rfl

@[simp] theorem sum_hom {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom := by
  exact (forget 𝕜 P).map_sum f s

instance : (forget 𝕜 P).ReflectsIsomorphisms where
  reflects f hf := by
    change IsIso f.hom at hf
    exact ⟨⟨⟨inv f.hom, f.linear.inv⟩, hom_ext (IsIso.hom_inv_id _),
      hom_ext (IsIso.inv_hom_id _)⟩⟩

instance (f : X ⟶ Y) [IsIso f] : IsIso f.hom := by
  change IsIso ((forget 𝕜 P).map f); infer_instance

theorem isIso_of_isIso_hom (f : X ⟶ Y) [hf : IsIso f.hom] : IsIso f :=
  letI : IsIso ((forget 𝕜 P).map f) := hf
  isIso_of_reflects_iso f (forget 𝕜 P)

theorem isIso_hom_iff (f : X ⟶ Y) : IsIso f.hom ↔ IsIso f :=
  ⟨fun _ => isIso_of_isIso_hom _, fun _ => inferInstance⟩

@[simp] theorem inv_hom (f : X ⟶ Y) [IsIso f] : (inv f).hom = inv f.hom :=
  (forget 𝕜 P).map_inv f

@[simp] theorem mk_hom (f : X.obj ⟶ Y.obj) (h) : (Hom.mk f h).hom = f := rfl

@[reassoc] theorem Hom.comm (f : X ⟶ Y) (a : 𝕜) :
    X.scalar a ≫ f.hom = f.hom ≫ Y.scalar a := f.linear a

@[simp] theorem Hom.apply_scalar (f : X ⟶ Y) (a : 𝕜) {U : P.C} (x : X.obj U) :
    f.hom (X.scalar a x) = Y.scalar a (f.hom x) :=
  RAb.congr_apply (f.linear a) x

def action (X : Ban 𝕜 P) : Scalars 𝕜 X where
  toFun a := ⟨_, X.scalar.inter_self a⟩
  zero' := hom_ext X.scalar.zero
  one' := hom_ext X.scalar.one
  add' a b := hom_ext (X.scalar.add a b)
  mul' a b := hom_ext (X.scalar.mul a b)

@[simp] theorem action_hom (a : 𝕜) : (X.action a).hom = X.scalar a := rfl

instance : Linear 𝕜 (Ban 𝕜 P) :=
  Scalars.linear action fun f a => hom_ext (f.linear a)

theorem smul_hom (a : 𝕜) (f : X ⟶ Y) :
    (a • f).hom = f.hom ≫ Y.scalar a := rfl

theorem action_eq_smul (a : 𝕜) : X.action a = a • 𝟙 X := (Category.id_comp _).symm

instance : Linear ℝ (Ban 𝕜 P) := restrictLinear _ (algebraMap ℝ 𝕜)

theorem smul_real_hom (a : ℝ) (f : X ⟶ Y) :
    (a • f).hom = f.hom ≫ Y.scalar a := rfl

instance : IsScalarTower ℝ 𝕜 (X ⟶ Y) where
  smul_assoc a b f := by rw [Algebra.smul_def]; exact mul_smul _ b f

instance : IsScalarTower ℝ 𝕜 (End X) := inferInstanceAs (IsScalarTower ℝ 𝕜 (X ⟶ X))

/-- Restrict scalars to real. -/
@[instance_reducible]
def real (X : Ban 𝕜 P) : Ban ℝ P := ⟨X.obj, X.gauge.real⟩

@[simp] theorem real_obj : X.real.obj = X.obj := rfl
@[simp] theorem real_gauge : X.real.gauge = X.gauge.real := rfl
@[simp] theorem real_ball (r) : X.real.ball r = X.ball r := rfl
@[simp] theorem real_scalar (a : ℝ) : X.real.scalar a = X.scalar a := rfl
@[simp] theorem real_rank : X.real.rank = X.rank := rfl
@[simp] theorem real_dim : X.real.dim = X.dim := rfl
@[simp] theorem real_finite_iff : X.real.Finite ↔ X.Finite := Iff.rfl
theorem real_self (X : Ban ℝ P) : X.real = X := rfl

def Hom.real (f : X ⟶ Y) : X.real ⟶ Y.real := ⟨f.hom, fun a => f.linear a⟩
@[simp] theorem real_hom (f : X ⟶ Y) : f.real.hom = f.hom := rfl

@[instance_reducible]
def forgetReal (𝕜 : Type) [RCLike 𝕜] (P : Probe.{u}) : Ban 𝕜 P ⥤ Ban ℝ P where
  obj X := X.real
  map f := f.real
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem forgetReal_obj : (forgetReal 𝕜 P).obj X = X.real := rfl
@[simp] theorem forgetReal_map (f : X ⟶ Y) : (forgetReal 𝕜 P).map f = f.real := rfl

instance : (forgetReal 𝕜 P).Additive where
  map_add := rfl

instance : (forgetReal 𝕜 P).Linear ℝ where
  map_smul := by intros; rfl

instance : (forgetReal 𝕜 P).Faithful where
  map_injective h := by
    have e := congrArg Hom.hom h
    exact hom_ext e

instance : (forgetReal 𝕜 P).ReflectsIsomorphisms where
  reflects f _ := (isIso_hom_iff f).mp (inferInstance : IsIso (((forgetReal 𝕜 P).map f).hom))

theorem forgetReal_comp_forget : forgetReal 𝕜 P ⋙ forget ℝ P = forget 𝕜 P := rfl

@[simp] theorem id_real : Hom.real (𝟙 X) = 𝟙 X.real := rfl
@[simp] theorem comp_real (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).real = f.real ≫ g.real := rfl

instance (f : X ⟶ Y) [IsIso f] : IsIso f.real :=
  inferInstanceAs (IsIso ((forgetReal 𝕜 P).map f))

@[simp] theorem inv_real (f : X ⟶ Y) [IsIso f] : (inv f).real = inv f.real :=
  (forgetReal 𝕜 P).map_inv f

@[simp] theorem zero_real : (0 : X ⟶ Y).real = 0 := rfl
@[simp] theorem add_real (f g : X ⟶ Y) : (f + g).real = f.real + g.real := rfl
@[simp] theorem neg_real (f : X ⟶ Y) : (-f).real = -f.real := rfl
@[simp] theorem sub_real (f g : X ⟶ Y) : (f - g).real = f.real - g.real := rfl
@[simp] theorem smul_real (r : ℝ) (f : X ⟶ Y) : (r • f).real = r • f.real := rfl

theorem real_injective : Function.Injective (fun f : X ⟶ Y => f.real) :=
  (forgetReal 𝕜 P).map_injective

/-- Iso on underlying reduced sheaves. -/
def isoHom (e : X ≅ Y) : X.obj ≅ Y.obj := (forget 𝕜 P).mapIso e

@[simp] theorem isoHom_hom (e : X ≅ Y) : (isoHom e).hom = e.hom.hom := rfl
@[simp] theorem isoHom_inv (e : X ≅ Y) : (isoHom e).inv = e.inv.hom := rfl

def isoMk (e : X.obj ≅ Y.obj) (he : X.scalar.Inter Y.scalar e.hom) : X ≅ Y where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by simpa using he.inv⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp] theorem isoMk_hom_hom (e : X.obj ≅ Y.obj) (he) :
    (isoMk e he).hom.hom = e.hom := rfl
@[simp] theorem isoMk_inv_hom (e : X.obj ≅ Y.obj) (he) :
    (isoMk e he).inv.hom = e.inv := rfl
@[simp] theorem isoHom_isoMk (e : X.obj ≅ Y.obj) (he) : isoHom (isoMk e he) = e := rfl

theorem finite_iff_lc : X.Finite ↔ LC X.obj := ⟨fun h => h.lc, fun h => ⟨h, ⟨X.real.gauge⟩⟩⟩

end Ban

namespace FiniteBan

variable {X : P.RAb}

/-- Promote a finite Banach sheaf to a bundled real Banach object. -/
@[instance_reducible]
def ban (hX : FiniteBan X) : Ban ℝ P := ⟨X, hX.banach⟩

@[simp] theorem ban_obj (hX : FiniteBan X) : hX.ban.obj = X := rfl
@[simp] theorem ban_gauge (hX : FiniteBan X) : hX.ban.gauge = hX.banach := rfl
theorem finite_ban (hX : FiniteBan X) : hX.ban.Finite := hX

end FiniteBan
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
