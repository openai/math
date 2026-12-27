module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Slice maps

Elementary slice API: for each probe `U` we have a category, with objects
the reduced sheaves (not themselves on the slice), but morphisms over the
slice of `U`.

To work in an ambient abelian category import `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Slice`, which
provides the fully faithful embedding into all abelian sheaves on the
slice.

As elsewhere in this project, deep definitional equalities (e.g.
`(X.over U).obj = X`) mean `simp` may fail to apply a rule
(e.g. `SliceR.Hom.app_add`) due to discrimination-tree indexing. If
this happens try `simp (index := false) only [...]`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Probe

universe u
variable {P : Probe.{u}} {U V W T : P.C}

/-- Wrapper on reduced sheaves for the slice category structure. -/
structure SliceR (U : P.C) where
  obj : P.RAb

/-- Restrict a sheaf to a slice. -/
abbrev RAb.over (X : P.RAb) (U : P.C) : SliceR U := ⟨X⟩

namespace SliceR

/-- Sliced map. -/
structure Hom (X Y : SliceR U) where
  app {V : P.C} (a : V ⟶ U) : X.obj V → Y.obj V
  natural {V W : P.C} (a : V ⟶ U) (b : W ⟶ V) (x : X.obj V) :
    Y.obj.res b (app a x) = app (b ≫ a) (X.obj.res b x)
  app_add {V : P.C} (a : V ⟶ U) (x y : X.obj V) :
    app a (x + y) = app a x + app a y

attribute [simp] Hom.natural Hom.app_add

instance : Category (SliceR U) where
  Hom := Hom
  id _ := ⟨fun _ x => x, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  comp f g := ⟨fun a x => g.app a (f.app a x), by intros; simp, by intros; simp⟩

variable {X Y Z : SliceR U}

instance : CoeFun (X ⟶ Y) (fun _ => ∀ {V}, (V ⟶ U) → X.obj V → Y.obj V) :=
  ⟨@Hom.app _ _ _ _⟩

@[ext] theorem hom_ext (f g : X ⟶ Y)
    (h : ∀ {V} (a : V ⟶ U) (x : X.obj V), f a x = g a x) : f = g := by
  have : @f.app = @g.app := by funext V a x; exact h a x
  cases f; cases g; cases this; rfl

theorem congr_apply {f g : X ⟶ Y} (h : f = g) (a : V ⟶ U) (x : X.obj V) : f a x = g a x :=
  h ▸ rfl

variable (f g : X ⟶ Y) (a : V ⟶ U) (x y : X.obj V)

@[simp] theorem id_apply : (𝟙 X) a x = x := rfl
@[simp] theorem comp_apply (g : Y ⟶ Z) : (f ≫ g) a x = g a (f a x) := rfl

@[simp] theorem Hom.app_zero : f a 0 = 0 := by
  simpa using f.app_add a 0 0

def Hom.appAdd (f : X ⟶ Y) (a : V ⟶ U) : X.obj V →+ Y.obj V :=
  ⟨⟨f a, f.app_zero a⟩, f.app_add a⟩

@[simp] theorem Hom.appAdd_apply : f.appAdd a x = f a x := rfl
@[simp] theorem Hom.app_neg : f a (-x) = -f a x := map_neg (f.appAdd a) _
@[simp] theorem Hom.app_sub : f a (x - y) = f a x - f a y := map_sub (f.appAdd a) _ _
@[simp] theorem Hom.app_nsmul (n : ℕ) : f a (n • x) = n • f a x := map_nsmul (f.appAdd a) _ _
@[simp] theorem Hom.app_zsmul (n : ℤ) : f a (n • x) = n • f a x := map_zsmul (f.appAdd a) _ _
@[simp] theorem Hom.app_sum {ι : Type*} (s : Finset ι) (x : ι → X.obj V) :
    f a (∑ i ∈ s, x i) = ∑ i ∈ s, f a (x i) := map_sum (f.appAdd a) _ _

instance : Preadditive (SliceR U) where
  homGroup X Y :=
    letI : Zero (X ⟶ Y) := ⟨⟨fun _ _ => 0, by intros; simp, by intros; simp⟩⟩
    letI : Add (X ⟶ Y) := ⟨fun f g => ⟨fun a x => f a x + g a x, by intros; simp,
      by intros; simp; exact add_add_add_comm ..⟩⟩
    letI : Neg (X ⟶ Y) := ⟨fun f => ⟨fun a x => -f a x, by intros; simp,
      by intros; simp [add_comm]⟩⟩
    letI : Sub (X ⟶ Y) := ⟨fun f g => ⟨fun a x => f a x - g a x, by intros; simp,
      by intros; simp; exact add_sub_add_comm ..⟩⟩
    letI : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨fun a x => n • f a x, by intros; simp,
      by intros; simp [smul_add]⟩⟩
    letI : SMul ℤ (X ⟶ Y) := ⟨fun n f => ⟨fun a x => n • f a x, by intros; simp,
      by intros; simp [smul_add]⟩⟩
    Function.Injective.addCommGroup (fun f => @f.app)
      (fun _ _ h => hom_ext _ _ <| fun a x => congrFun (congrFun (congrFun h _) a) x)
      rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ _ _ h := hom_ext _ _ fun _ _ => h.app_add _ _ _
  comp_add _ _ _ _ _ _ := rfl

@[simp] theorem zero_apply : (0 : X ⟶ Y) a x = 0 := rfl
@[simp] theorem add_apply : (f + g) a x = f a x + g a x := rfl
@[simp] theorem neg_apply : (-f) a x = -f a x := rfl
@[simp] theorem sub_apply : (f - g) a x = f a x - g a x := rfl
@[simp] theorem nsmul_apply (n : ℕ) : (n • f) a x = n • f a x := rfl
@[simp] theorem zsmul_apply (n : ℤ) : (n • f) a x = n • f a x := rfl

def evalHom (Y : SliceR U) (a : V ⟶ U) (x : X.obj V) : (X ⟶ Y) →+ Y.obj V where
  toFun f := f a x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i) a x = ∑ i ∈ s, f i a x :=
  map_sum (evalHom Y a x) _ _

end SliceR

abbrev SliceHom (U : P.C) (X Y : P.RAb) := X.over U ⟶ Y.over U

variable {X Y : P.RAb}

/-- Restrict morphisms to the slice. -/
@[instance_reducible]
def over (P : Probe.{u}) (U : P.C) : P.RAb ⥤ SliceR U where
  obj X := X.over U
  map f :=
    { app := fun _ x => f x
      natural := fun _ b x => f.natural b x
      app_add := fun _ x y => f.app_add x y }
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem over_obj : (P.over U).obj X = X.over U := rfl
@[simp] theorem RAb.over_obj : (X.over U).obj = X := rfl
@[simp] theorem over_map_apply (f : X ⟶ Y) (a : V ⟶ U) (x : X V) :
    (P.over U).map f a x = f x := rfl

instance : (P.over U).Additive where
  map_add := rfl

instance : (P.over U).Faithful where
  map_injective h := RAb.hom_ext _ _ fun x =>
    SliceR.congr_apply h (P.k.nonempty_hom _ _).some x

instance : (P.over P.k.term).Full where
  map_surjective f := by
    refine ⟨⟨fun x => f (P.k.exit _) x, ?_, fun _ _ => f.app_add _ _ _⟩, ?_⟩
    · intro A B b x
      simpa using f.natural (P.k.exit A) b x
    · apply SliceR.hom_ext
      intro A a x
      show f (P.k.exit _) x = f a x; rw [P.k.term_unique (P.k.exit _) a]

/-- Restrict slice morphisms. -/
@[instance_reducible]
def overMap (a : V ⟶ U) : SliceR U ⥤ SliceR V where
  obj X := X.obj.over V
  map f :=
    { app := fun b x => f (b ≫ a) x
      natural := fun _ _ _ => by simp
      app_add := fun _ x y => f.app_add _ x y }
  map_id _ := rfl
  map_comp _ _ := rfl

instance (a : V ⟶ U) : (overMap a).Additive where
  map_add := rfl

@[simp] theorem over_comp_overMap (a : V ⟶ U) : P.over U ⋙ overMap a = P.over V := rfl

@[simp] theorem overMap_map_over (f : X ⟶ Y) (a : V ⟶ U) :
    (overMap a).map ((P.over U).map f) = (P.over V).map f := rfl

variable {X Y : SliceR U}

@[simp] theorem overMap_obj (a : V ⟶ U) : (overMap a).obj X = X.obj.over V := rfl

@[simp] theorem overMap_map_apply (a : V ⟶ U) (f : X ⟶ Y) (b : W ⟶ V) (x : X.obj W) :
    (overMap a).map f b x = f (b ≫ a) x := rfl

theorem overMap_id_map (f : X ⟶ Y) : (overMap (𝟙 U)).map f = f :=
  SliceR.hom_ext _ _ fun _ _ => by simp

theorem overMap_comp_map (f : X ⟶ Y) (a : V ⟶ U) (b : W ⟶ V) :
    (overMap (b ≫ a)).map f = (overMap b).map ((overMap a).map f) :=
  SliceR.hom_ext _ _ fun _ _ => by simp

theorem SliceR.eq_of_loc (f g : X ⟶ Y) (h : Loc (fun a => (overMap a).map f = (overMap a).map g)) :
    f = g := by
  apply SliceR.hom_ext
  intro V a x
  apply Y.obj.sheaf.sep
  refine (h.res a).mono fun b e => ?_
  simpa using SliceR.congr_apply e (𝟙 _) (X.obj.res b x)

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
