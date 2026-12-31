module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.DisplayMap.RestrictSh
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Functions

/-!
The structure ring and comparing action functors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

namespace Sonic

open Function Opposite Limits

variable {k l : Type} [Field k] [Field l]
variable {D : Display k} {E : Display l}
variable {C : Type 2} [Category.{1} C]

variable {X Y : D.Test} {A B : D.Sh}

/-- Structure ring, evaluated at an arbitrary sheaf. -/
def notes (A : D.Sh) : Subalgebra k (∀ X, SAt A.obj X → X.base.unop) where
  carrier := {z | ∀ {X Y} (p : X ⟶ Y) y, z X (rsec _ p y) = coeff (baseMap p) (z Y y)}
  algebraMap_mem' c _ _ p _ := (AlgHom.commutes (coeff (baseMap p)) c).symm
  add_mem' := by
    intro a b ha hb X Y p y
    simp [ha p y,hb p y]
  mul_mem' := by
    intro a b ha hb X Y p y
    simp [ha p y,hb p y]

def val (x : SAt A.obj X) : notes A →ₐ[k] X.base.unop where
  toFun a := a.val X x
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

lemma val_res (p : X ⟶ Y) (y : SAt A.obj Y) (a : notes A) :
    val (rsec _ p y) a = coeff (baseMap p) (val y a) :=
  a.property p y

lemma val_ext {a b : notes A} (h : ∀ {X} (x : SAt A.obj X), val x a = val x b) :
    a = b :=
  Subtype.ext (funext fun _ => funext fun x => h x)

def sub (f : A ⟶ B) : notes B →ₐ[k] notes A where
  toFun b := ⟨fun _ x => val (asec f.hom _ x) b, fun p y => by
    dsimp only; rw [← rsec_asec,val_res]⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

lemma val_sub (f : A ⟶ B) (x : SAt A.obj X) (b : notes B) :
    val x (sub f b) = val (asec f.hom _ x) b := rfl

lemma sub_id (a : notes A) : sub (𝟙 A) a = a := rfl

lemma sub_comp {Z} (f : A ⟶ B) (g : B ⟶ Z) (a : notes Z) :
    sub (f ≫ g) a = sub f (sub g a) := rfl

variable [IsSite D]

def flow (T : DisplayMap D D) [IsSiteMap T] :
    notes A →ₐ[k] notes (T.restrictSh.obj A) where
  toFun a := ⟨fun X x => val (X := T.obj X) x a, fun p y =>
    (val_res (T.map p) y a).trans (by rw [T.base_map])⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

lemma flow_sub (T : DisplayMap D D) [IsSiteMap T] (f : A ⟶ B) (b : notes B) :
    flow T (sub f b) = sub (T.restrictSh.map f) (flow T b) := rfl

variable (D)

def tone : D.Sh where
  obj := D.pullBase (functionsBase k) ⋙ uliftFunctor.{1}
  property := Presheaf.isSheaf_comp_of_isSheaf _ _ _ D.isSheaf_functions

variable {D}

def hum (a : notes A) : A ⟶ tone D where
  hom := {
    app := fun _ => ↾fun x => ULift.up (val x a)
    naturality := fun _ _ p => by
      ext x
      exact congrArg ULift.up (val_res p.unop x a)
  }

lemma hum_bij : Bijective (hum (A := A)) := by
  constructor
  · intro a b e
    exact val_ext fun {X} x => congrArg (fun f => (asec (f : A ⟶ tone D).hom X x).down) e
  · intro f
    let a : notes A :=
      ⟨fun X x => (asec f.hom X x).down,
        fun p y => congrArg ULift.down (rsec_asec f.hom p y).symm⟩
    exact ⟨a,rfl⟩

lemma hum_sub (f : A ⟶ B) (b : notes B) :
    hum (sub f b) = f ≫ hum b := rfl

variable [IsSite E]

/-- Identify ring structures across equivalences to a common category.
On generalized sections, without requiring scalar compatibility. -/
structure Across (p : C ⥤ D.Sh) (q : C ⥤ E.Sh) where
  ring (A : C) : notes (p.obj A) ≃+* notes (q.obj A)
  natural {A B : C} (f : A ⟶ B) a :
    ring A (sub (p.map f) a) = sub (q.map f) (ring B a)

/-- Match a motion to a given functor. -/
def Run (p : C ⥤ D.Sh) (T : DisplayMap D D) [IsSiteMap T] (F : C ⥤ C) :=
  (F ⋙ p) ≅ (p ⋙ T.restrictSh)

variable {p : C ⥤ D.Sh} {q : C ⥤ E.Sh}
variable {T : DisplayMap D D} [IsSiteMap T] {F : C ⥤ C}

/-- Action on functions. -/
def Run.start (r : Run p T F) {A : C} (a : notes (p.obj A)) :
    notes (p.obj (F.obj A)) :=
  sub ((Iso.hom r).app A) (flow T a)

/-- Comparing action functors with their action on functions. -/
def Across.Action (w : Across p q)
    (T : DisplayMap D D) (U : DisplayMap E E) [IsSiteMap T] [IsSiteMap U] : Prop :=
  ∃ F : C ⥤ C, ∃ r : Run p T F, ∃ s : Run q U F,
    ∀ {A : C} a, w.ring (F.obj A) (r.start a) = s.start (w.ring A a)
