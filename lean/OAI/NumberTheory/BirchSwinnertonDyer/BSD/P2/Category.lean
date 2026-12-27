module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Rate
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Category.Grp.Preadditive


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open Filter Topology
open scoped ENNReal

namespace BSD.P2.Count

section Reduced

variable (σ : Scale) (I : Index) (G : ℕ → Type) [∀ n, AddCommGroup (G n)]

def negligible : AddSubgroup (∀ n, I n → G n) where
  carrier := {x | cost σ x = 0}
  zero_mem' := cost_zero σ
  add_mem' {x y} hx hy := by
    change cost σ x = 0 at hx
    change cost σ y = 0 at hy
    exact eq_bot_iff.mpr ((cost_add_le σ x y).trans (by rw [hx,hy,add_zero];rfl))
  neg_mem' {_} hx := (cost_neg σ _).trans hx

abbrev Reduced := (∀ n, I n → G n) ⧸ negligible σ I G

end Reduced

namespace Reduced
variable {σ : Scale} {I J : Index} {G : ℕ → Type} [∀ n, AddCommGroup (G n)]

/-- Quotient map; parameters explicit for easy elaboration. -/
def mk (σ : Scale) (I : Index) (G : ℕ → Type) [∀ n, AddCommGroup (G n)] :
    (∀ n, I n → G n) →+ Reduced σ I G :=
  QuotientAddGroup.mk' _


theorem mk_surj : Function.Surjective (mk σ I G) :=
  QuotientAddGroup.mk'_surjective _

theorem mk_eq_mk (x y : ∀ n, I n → G n) :
    mk σ I G x = mk σ I G y ↔ cost σ (x-y) = 0 :=
  QuotientAddGroup.eq_iff_sub_mem

def reindex (f : ∀ n, J n → I n) : Reduced σ I G →+ Reduced σ J G :=
  QuotientAddGroup.lift _
    { toFun := fun x => mk σ J G (fun n j => x n (f n j))
      map_zero' := map_zero (mk σ J G)
      map_add' := fun _ _ => map_add (mk σ J G) _ _ }
    (by
      intro x hx
      show mk σ J G _ = 0
      rw [← map_zero (mk σ J G), mk_eq_mk, sub_zero]
      exact le_antisymm ((cost_reindex_le σ x f).trans hx.le) zero_le)

def charge : Reduced σ I G → ℝ≥0∞ :=
  Quotient.lift (cost σ) (by
    intro x y h
    exact cost_eq_of_sub ((mk_eq_mk _ _).mp (Quotient.sound h)))

@[simp] theorem charge_mk (x : ∀ n, I n → G n) : charge (mk σ I G x) = cost σ x := rfl

end Reduced

/-- Object condition: subexponentially many carry patterns through cyclic coordinates. -/
def Thin (σ : Scale) (G : ℕ → Type) [∀ n, AddCommGroup (G n)] : Prop :=
  ∃ (I : Index) (m : ∀ n, I n → ℕ),
    Tendsto (fun n => (I.card n : ℝ) / σ.s n) σ.f (𝓝 0) ∧
    (∀ n i, m n i ≠ 0) ∧
    (∀ n, Nonempty (G n ≃+ (∀ i, ZMod (m n i))))


end BSD.P2.Count

namespace BSD.P2

open Count

structure CountCat (σ : Scale) where
  val : ℕ → Type
  [grp (n : ℕ) : AddCommGroup (val n)]
  [fin (n : ℕ) : Finite (val n)]
  thin : Thin σ val
  bounded : rate σ (fun n => Nat.card (val n)) ≠ ∞

namespace CountCat
attribute [instance] grp fin
variable {σ : Scale}

instance : CoeFun (CountCat σ) (fun _ => ℕ → Type) := ⟨val⟩

def weight (X : CountCat σ) : ℝ≥0∞ := rate σ (fun n => Nat.card (X n))

abbrev Test (X : CountCat σ) (I : Index) := Reduced σ I X

abbrev test (X : CountCat σ) (I : Index) : (∀ n, I n → X n) →+ X.Test I := Reduced.mk _ _ _

def Natural {X Y : CountCat σ} (u : ∀ I : Index, X.Test I →+ Y.Test I) : Prop :=
  ∀ (I J : Index) (p : ∀ n, J n → I n) (x : X.Test I),
    Reduced.reindex p (u I x) = u J (Reduced.reindex p x)

def homGroup (X Y : CountCat σ) : AddSubgroup (∀ I : Index, X.Test I →+ Y.Test I) where
  carrier := {u | Natural (X:=X) (Y:=Y) u}
  zero_mem' _ _ p _ := map_zero (Reduced.reindex p)
  add_mem' {u v} hu hv I J p x := by
    simp only [Pi.add_apply, AddMonoidHom.add_apply, map_add, hu I J p x, hv I J p x]
  neg_mem' {u} hu I J p x := by
    simp only [Pi.neg_apply, AddMonoidHom.neg_apply, map_neg, hu I J p x]


instance : SmallCategory (CountCat σ) where
  Hom X Y := homGroup X Y
  id _ := ⟨fun _ => AddMonoidHom.id _, fun _ _ _ _ => rfl⟩
  comp u v := ⟨fun I => (v.1 I).comp (u.1 I), fun I J p x =>
    (v.2 I J p (u.1 I x)).trans (congrArg (v.1 J) (u.2 I J p x))⟩

variable {X Y Z : CountCat σ}

def app (I : Index) (u : X ⟶ Y) : X.Test I →+ Y.Test I := u.1 I

theorem naturality (u : X ⟶ Y) {I J : Index} (p : ∀ n, J n → I n) (x : X.Test I) :
    Reduced.reindex p (app I u x) = app J u (Reduced.reindex p x) := u.2 I J p x

@[ext] theorem hom_ext {u v : X ⟶ Y}
    (h : ∀ I x, app I u x = app I v x) : u = v :=
  Subtype.ext <| funext fun I => AddMonoidHom.ext (h I)

def mkHom (u : ∀ I, X.Test I →+ Y.Test I)
    (hu : Natural (X:=X) (Y:=Y) u) : X ⟶ Y := ⟨u, hu⟩

instance : Preadditive (CountCat σ) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homGroup X Y))
  add_comp _ _ _ u v w := hom_ext fun I x => map_add (app I w) (app I u x) (app I v x)
  comp_add _ _ _ _ _ _ := rfl


@[simp] theorem app_id (I : Index) (x : X.Test I) : app I (𝟙 X) x = x := rfl

@[simp] theorem app_comp (I : Index) (u : X ⟶ Y) (v : Y ⟶ Z) (x : X.Test I) :
    app I (u ≫ v) x = app I v (app I u x) := rfl

@[simp] theorem app_add (I : Index) (u v : X ⟶ Y) (x : X.Test I) :
    app I (u + v) x = app I u x + app I v x := rfl

@[simp] theorem app_sub (I : Index) (u v : X ⟶ Y) (x : X.Test I) :
    app I (u - v) x = app I u x - app I v x := rfl

@[simp] theorem app_zero (I : Index) (x : X.Test I) : app I (0 : X ⟶ Y) x = 0 := rfl

def testFunctor (I : Index) : CountCat σ ⥤ AddCommGrpCat where
  obj X := .of (X.Test I)
  map u := AddCommGrpCat.ofHom (app I u)

instance (I : Index) : (testFunctor (σ:=σ) I).Additive where
  map_add := by intros; rfl

end CountCat
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
