module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Logic

/-!
# Sheaves on the entropy site

Lightweight section API. The sheaf property is unique gluing
expressed for a compatible family whose domain contains a cover.
`Probe.Topology` compares to Mathlib.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Probe

universe u

/-- Presheaf of sets. -/
structure Pre (P : Probe.{u}) where
  val : P.C → Type u
  res {U V : P.C} (f : V ⟶ U) : val U → val V
  res_id {U} (x : val U) : res (𝟙 U) x = x
  res_comp {U V W} (g : W ⟶ V) (f : V ⟶ U) (x : val U) :
    res (g ≫ f) x = res g (res f x)

attribute [simp] Pre.res_id Pre.res_comp

variable {P : Probe.{u}}

instance : CoeFun (Pre P) (fun _ => P.C → Type u) := ⟨Pre.val⟩

namespace Pre

structure IsSheaf (X : P.Pre) : Prop where
  sep {U} {x y : X U} (h : Loc (fun f => X.res f x = X.res f y)) : x = y
  glue {U : P.C} (p : ∀ {V}, (V ⟶ U) → X V → Prop)
      (stable : ∀ {V} (f : V ⟶ U) (x : X V), p f x →
        ∀ {W} (g : W ⟶ V), p (g ≫ f) (X.res g x))
      (uniq : ∀ {V} (f : V ⟶ U) (x y : X V), p f x → p f y → x = y)
      (loc : Loc (fun {V} (f : V ⟶ U) => ∃ x, p f x)) :
      ∃ x : X U, ∀ {V} (f : V ⟶ U) y, p f y → X.res f x = y

@[ext (flat := false)]
structure Hom (X Y : P.Pre) where
  app {U : P.C} : X U → Y U
  natural {U V : P.C} (f : V ⟶ U) (x : X U) :
    Y.res f (app x) = app (X.res f x)

variable {X Y Z : P.Pre}

instance : CoeFun (Hom X Y) (fun _ => ∀ {U}, X U → Y U) := ⟨fun f => @f.app⟩

attribute [simp] Hom.natural

theorem ext (f g : Hom X Y) (h : ∀ {U} (x : X U), f x = g x) : f = g :=
  Hom.ext (by funext U x; exact h x)

def Hom.id (X : P.Pre) : Hom X X := ⟨fun x => x, fun _ _ => rfl⟩

def Hom.comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  app x := g (f x)
  natural := by intros; simp

@[simp] theorem Hom.id_apply {U} (x : X U) : Hom.id X x = x := rfl
@[simp] theorem Hom.comp_apply (g : Hom Y Z) (f : Hom X Y) {U} (x : X U) :
    g.comp f x = g (f x) := rfl

end Pre

/-- Sheaf of sets. -/
structure Sh (P : Probe.{u}) extends Pre P where
  sheaf : toPre.IsSheaf

instance : CoeFun (Sh P) (fun _ => P.C → Type u) := ⟨fun X => X.val⟩

/-- Presheaf of abelian groups. Restriction is the same `res`
function as for `Pre`; see also `resAdd`. -/
structure PreAb (P : Probe.{u}) extends Pre P where
  [addGroup : ∀ U, AddCommGroup (val U)]
  res_add {U V} (f : V ⟶ U) (x y : val U) : res f (x + y) = res f x + res f y

attribute [instance] PreAb.addGroup
attribute [simp] PreAb.res_add

instance : CoeFun (PreAb P) (fun _ => P.C → Type u) := ⟨fun X => X.val⟩

namespace PreAb

variable {U V : P.C}

@[simp] theorem res_zero (X : P.PreAb) (f : V ⟶ U) : X.res f 0 = 0 := by
  apply add_left_cancel (a := X.res f 0)
  rw [← res_add, add_zero, add_zero]

def resAdd (X : P.PreAb) (f : V ⟶ U) : X U →+ X V :=
  ⟨⟨X.res f, X.res_zero f⟩, X.res_add f⟩

@[simp] theorem resAdd_apply (X : P.PreAb) (f : V ⟶ U) (x : X U) :
    X.resAdd f x = X.res f x := rfl

@[simp] theorem res_neg (X : P.PreAb) (f : V ⟶ U) (x : X U) :
    X.res f (-x) = -X.res f x := map_neg (X.resAdd f) _

@[simp] theorem res_sub (X : P.PreAb) (f : V ⟶ U) (x y : X U) :
    X.res f (x - y) = X.res f x - X.res f y := map_sub (X.resAdd f) _ _


@[simp] theorem res_zsmul (X : P.PreAb) (f : V ⟶ U) (n : ℤ) (x : X U) :
    X.res f (n • x) = n • X.res f x := map_zsmul (X.resAdd f) _ _

@[simp] theorem res_nsmul (X : P.PreAb) (f : V ⟶ U) (n : ℕ) (x : X U) :
    X.res f (n • x) = n • X.res f x := map_nsmul (X.resAdd f) _ _

/-- A morphism of presheaves of abelian groups. -/
structure Hom (X Y : P.PreAb) where
  app {U : P.C} : X U → Y U
  natural {U V : P.C} (f : V ⟶ U) (x : X U) :
    Y.res f (app x) = app (X.res f x)
  app_add {U : P.C} (x y : X U) : app (x + y) = app x + app y

namespace Hom

variable {X Y Z : P.PreAb}

instance : CoeFun (Hom X Y) (fun _ => ∀ {U}, X U → Y U) := ⟨fun f => @f.app⟩

attribute [simp] Hom.natural Hom.app_add

def toPre (f : Hom X Y) : Pre.Hom X.toPre Y.toPre := ⟨f.app, f.natural⟩

@[simp] theorem toPre_apply (f : Hom X Y) (x : X U) : f.toPre x = f x := rfl

@[ext] theorem ext (f g : Hom X Y) (h : ∀ {U} (x : X U), f x = g x) : f = g := by
  have : @f.app = @g.app := by funext U x; exact h x
  cases f; cases g; cases this; rfl

@[simp] theorem app_zero (f : Hom X Y) : f.app (U := U) 0 = 0 := by
  apply add_left_cancel (a := f 0)
  rw [← app_add, add_zero, add_zero]

def appAdd (f : Hom X Y) (U : P.C) : X U →+ Y U :=
  ⟨⟨f.app, f.app_zero⟩, f.app_add⟩

@[simp] theorem appAdd_apply (f : Hom X Y) (x : X U) : f.appAdd U x = f x := rfl

@[simp] theorem app_neg (f : Hom X Y) (x : X U) : f (-x) = -f x :=
  map_neg (f.appAdd U) _

@[simp] theorem app_sub (f : Hom X Y) (x y : X U) : f (x - y) = f x - f y :=
  map_sub (f.appAdd U) _ _

@[simp] theorem app_nsmul (f : Hom X Y) (n : ℕ) (x : X U) : f (n • x) = n • f x :=
  map_nsmul (f.appAdd U) _ _

@[simp] theorem app_zsmul (f : Hom X Y) (n : ℤ) (x : X U) : f (n • x) = n • f x :=
  map_zsmul (f.appAdd U) _ _

def id (X : P.PreAb) : Hom X X :=
  ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩

def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z :=
  ⟨fun x => g (f x), by intros; simp, by intros; simp⟩

@[simp] theorem id_apply (x : X U) : id X x = x := rfl
@[simp] theorem comp_apply (g : Hom Y Z) (f : Hom X Y) (x : X U) :
    g.comp f x = g (f x) := rfl

end Hom

def Reduced (X : P.PreAb) : Prop :=
  ∀ {U}, P.k.quiet U → Subsingleton (X U)

theorem Reduced.res_silent {X : P.PreAb} (h : X.Reduced) (f : V ⟶ U)
    (hf : P.k.silent f) (x : X U) : X.res f x = 0 := by
  obtain ⟨Q, hQ, a, b, rfl⟩ := P.k.silent_factors hf
  rw [X.res_comp, (h hQ).allEq (X.res b x) 0, X.res_zero]

end PreAb

/-- Reduced abelian sheaf. -/
structure RAb (P : Probe.{u}) extends PreAb P where
  sheaf : toPre.IsSheaf
  reduced : toPreAb.Reduced

namespace RAb

instance : CoeFun (RAb P) (fun _ => P.C → Type u) := ⟨fun X => X.val⟩

def toSh (X : P.RAb) : P.Sh := ⟨X.toPre, X.sheaf⟩

instance : Category P.RAb where
  Hom X Y := PreAb.Hom X.toPreAb Y.toPreAb
  id X := PreAb.Hom.id _
  comp f g := PreAb.Hom.comp g f


variable {X Y Z : P.RAb} {U V : P.C}

instance : CoeFun (X ⟶ Y) (fun _ => ∀ {U}, X U → Y U) :=
  ⟨@PreAb.Hom.app _ _ _⟩

@[ext] theorem hom_ext (f g : X ⟶ Y) (h : ∀ {U} (x : X U), f x = g x) : f = g :=
  PreAb.Hom.ext f g h

@[simp] theorem id_apply (x : X U) : (𝟙 X) x = x := rfl
@[simp] theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X U) : (f ≫ g) x = g (f x) := rfl

theorem res_silent (X : P.RAb) (f : V ⟶ U) (hf : P.k.silent f) (x : X U) : X.res f x = 0 :=
  PreAb.Reduced.res_silent X.reduced f hf x

end RAb
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
