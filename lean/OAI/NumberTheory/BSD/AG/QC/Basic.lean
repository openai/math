module
public import OAI.NumberTheory.BSD.AG.Space.Germ
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Sheaves in stalk form

A sheaf of modules (`Sh`) has stalk obstruction-free indexing: just one
family of stalk modules indexed by points. We store their topology as the
predicate on sections that they be continuous in a neighborhood of the
given point. The axioms `repr` and `determines` say the resulting space
is étalé, i.e. the fibers are really the stalks.

No comparison with Mathlib sheaves is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG
open Filter Topology

structure Sh (X : Space) where
  /-- The stalk at a point, over the germ ring (not the test local ring). -/
  stalk : Point X → Type 1
  [instAdd : ∀ x, AddCommGroup (stalk x)]
  [instModule : ∀ x, Module (Germ x) (stalk x)]
  /-- This raw section defines a section around a point. -/
  RegAt : Point X → (∀ x, stalk x) → Prop
  congr {x} {s t : ∀ y, stalk y} :
    RegAt x s → (∀ᶠ y in 𝓝 x, s y = t y) → RegAt x t
  spread {x s} : RegAt x s → ∀ᶠ y in 𝓝 x, RegAt y s
  zero {x} : RegAt x 0
  add {x s t} : RegAt x s → RegAt x t → RegAt x (s + t)
  smul {x s} {a : Val X} :
    RegAt x s → AG.RegAt x a → RegAt x (fun y => Germ.mouth y a • s y)

  repr {x} : ∀ v : stalk x, ∃ s, RegAt x s ∧ s x = v
  determines {x s t} : RegAt x s → RegAt x t → s x = t x → ∀ᶠ y in 𝓝 x, s y = t y

namespace Sh
attribute [instance] instAdd instModule

variable {X Y Z : Space}

abbrev Raw (M : Sh X) := ∀ x, M.stalk x

/-! ### Scalar actions -/

section

variable (M : Sh X)

instance {x : Point X} : Module (O X) (M.stalk x) :=
  .compHom _ (algebraMap _ (Germ x))

instance {A : Type} [CommRing A] [Over A X] {x : Point X} :
    Module A (M.stalk x) :=
  .compHom _ (algebraMap _ (Germ x))

instance {x : Point X} : IsScalarTower (O X) (Germ x) (M.stalk x) where
  smul_assoc a b c := by
    rw [Algebra.smul_def, mul_smul]
    rfl

instance {A : Type} [CommRing A] [Over A X] {x : Point X} :
    IsScalarTower A (Germ x) (M.stalk x) where
  smul_assoc a b c := by
    rw [Algebra.smul_def, mul_smul]
    rfl

instance {A : Type} [CommRing A] [Over A X] {x : Point X} :
    IsScalarTower A (O X) (M.stalk x) where
  smul_assoc a b c := by
    rw [Algebra.smul_def, mul_smul]
    rfl

end

/-! ### Local sections -/

namespace RegAt
variable {M : Sh X} {x : Point X} {s t : M.Raw}

theorem congr (hs : M.RegAt x s) (h : ∀ᶠ y in 𝓝 x, s y = t y) : M.RegAt x t :=
  M.congr hs h

theorem spread (hs : M.RegAt x s) : ∀ᶠ y in 𝓝 x, M.RegAt y s :=
  M.spread hs

@[simp] theorem zero : M.RegAt x 0 := M.zero

theorem add (hs : M.RegAt x s) (ht : M.RegAt x t) : M.RegAt x (s + t) :=
  M.add hs ht

theorem smul {a : Val X} (hs : M.RegAt x s) (ha : AG.RegAt x a) :
    M.RegAt x (fun y => Germ.mouth y a • s y) :=
  M.smul hs ha

theorem smulO (hs : M.RegAt x s) (a : O X) : M.RegAt x (a • s) :=
  hs.smul (a.reg.regAt x)

theorem smul_base {A : Type} [CommRing A] [Over A X]
    (hs : M.RegAt x s) (a : A) : M.RegAt x (a • s) :=
  hs.smulO (algebraMap A (O X) a)

theorem neg (hs : M.RegAt x s) : M.RegAt x (-s) := by
  simpa only [neg_smul, one_smul] using hs.smulO (-1)

theorem sub (hs : M.RegAt x s) (ht : M.RegAt x t) : M.RegAt x (s - t) :=
  sub_eq_add_neg s t ▸ hs.add ht.neg

theorem determines (hs : M.RegAt x s) (ht : M.RegAt x t)
    (h : s x = t x) : ∀ᶠ y in 𝓝 x, s y = t y := M.determines hs ht h

end RegAt

/-! ### Global sections -/

/-- The module of global sections. -/
@[implicit_reducible] def Γ (M : Sh X) := {s : M.Raw // ∀ x, M.RegAt x s}

@[implicit_reducible] def globalSubmodule (M : Sh X) : Submodule (O X) M.Raw where
  carrier := {s | ∀ x, M.RegAt x s}
  zero_mem' _ := .zero
  add_mem' hs ht x := (hs x).add (ht x)
  smul_mem' a _ hs x := (hs x).smulO a

instance (M : Sh X) : AddCommGroup M.Γ :=
  inferInstanceAs <| AddCommGroup M.globalSubmodule
instance (M : Sh X) : Module (O X) M.Γ :=
  inferInstanceAs <| Module (O X) M.globalSubmodule
instance (M : Sh X) {A : Type} [CommRing A] [Over A X] : Module A M.Γ :=
  inferInstanceAs <| Module A M.globalSubmodule
instance (M : Sh X) {A : Type} [CommRing A] [Over A X] :
    IsScalarTower A (O X) M.Γ :=
  inferInstanceAs <| IsScalarTower A (O X) M.globalSubmodule

namespace Γ
variable {M : Sh X}

@[ext] theorem ext {s t : M.Γ} (h : ∀ x, s.val x = t.val x) : s = t :=
  Subtype.ext (funext h)

@[simp] theorem zero_val : (0 : M.Γ).val = 0 := rfl
@[simp] theorem add_val (s t : M.Γ) : (s + t).val = s.val + t.val := rfl
@[simp] theorem neg_val (s : M.Γ) : (-s).val = -s.val := rfl
@[simp] theorem sub_val (s t : M.Γ) : (s - t).val = s.val - t.val := rfl
@[simp] theorem smul_val (a : O X) (s : M.Γ) : (a • s).val = a • s.val := rfl
@[simp] theorem smul_base_val {A : Type} [CommRing A] [Over A X] (a : A) (s : M.Γ) :
    (a • s).val = a • s.val := rfl
end Γ

def eval (M : Sh X) (x : Point X) : M.Γ →ₗ[O X] M.stalk x where
  toFun s := s.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem eval_apply (M : Sh X) (x : Point X) (s : M.Γ) :
    M.eval x s = s.1 x := rfl

/-! ### Maps -/

/-- An arrow of sheaves over a map of spaces in the opposite direction.
For a fixed space use `Arrow`. -/
structure Map (f : Hom Y X) (M : Sh X) (N : Sh Y) where
  app (y : Point Y) : M.stalk (f.point y) → N.stalk y
  map_add (y) : ∀ a b, app y (a + b) = app y a + app y b
  map_smul (y) : ∀ r a, app y (r • a) = f.germ y r • app y a
  reg {y s} : M.RegAt (f.point y) s → N.RegAt y (fun z => app z (s (f.point z)))

abbrev Arrow (M N : Sh X) := Map (Hom.id X) M N

variable {M : Sh X} {N : Sh Y} {P : Sh Z}
variable {f : Hom Y X} {g : Hom Z Y}

@[implicit_reducible] protected def id (M : Sh X) : Arrow M M where
  app _ := id
  map_add _ _ _ := rfl
  map_smul x _ _ := by rw [Hom.germ_id]; rfl
  reg h := h

namespace Map

@[ext] theorem ext {φ ψ : Map f M N} (h : ∀ y a, φ.app y a = ψ.app y a) : φ = ψ := by
  have e : φ.app = ψ.app := funext fun y => funext (h y)
  cases φ
  cases ψ
  cases e
  rfl

attribute [simp] map_add
@[simp] theorem map_zero (φ : Map f M N) (y : Point Y) : φ.app y 0 = 0 :=
  by simpa using φ.map_add y 0 0

def semi (φ : Map f M N) (y : Point Y) :
    M.stalk (f.point y) →ₛₗ[f.germ y] N.stalk y :=
  ⟨⟨φ.app y, φ.map_add y⟩, φ.map_smul y⟩

@[simp] theorem semi_apply (φ : Map f M N) (y : Point Y) (a) : φ.semi y a = φ.app y a :=
  rfl

@[simp] theorem map_neg (φ : Map f M N) (y : Point Y) (a) :
    φ.app y (-a) = -φ.app y a := (φ.semi y).map_neg a

@[simp] theorem map_sub (φ : Map f M N) (y : Point Y) (a b) :
    φ.app y (a - b) = φ.app y a - φ.app y b := (φ.semi y).map_sub a b

theorem map_smulO (φ : Map f M N) (y : Point Y) (a : O X) (b) :
    φ.app y (a • b) = f.reg a • φ.app y b := by
  change φ.app y (algebraMap _ (Germ (f.point y)) a • _) = _
  rw [map_smul, Germ.algebraMap_apply, Hom.germ_mouth _ _ (a.reg.regAt _)]
  rfl

def lin {K : Sh X} (φ : Arrow M K) (x : Point X) :
    M.stalk x →ₗ[Germ x] K.stalk x where
  toFun := φ.app x
  map_add' := φ.map_add x
  map_smul' r a := by
    rw [map_smul, Hom.germ_id]

@[simp] theorem lin_apply {K : Sh X} (φ : Arrow M K) (x : Point X) (a) :
    φ.lin x a = φ.app x a := rfl

theorem map_smul_id {K : Sh X} (φ : Arrow M K) (x : Point X) (r : Germ x) (a : M.stalk x) :
    φ.app x (r • a) = r • φ.app x a :=
  (φ.lin x).map_smul _ _

@[implicit_reducible] def comp (ψ : Map g N P) (φ : Map f M N) : Map (f.comp g) M P where
  app z a := ψ.app z (φ.app (g.point z) a)
  map_add z a b := by rw [map_add, map_add]
  map_smul z r a := by rw [map_smul, map_smul, Hom.germ_comp]; rfl
  reg h := ψ.reg (φ.reg h)

@[simp] theorem id_app (x : Point X) (a : M.stalk x) : (Sh.id M).app x a = a := rfl

@[simp] theorem comp_app (ψ : Map g N P) (φ : Map f M N) (z : Point Z) (a) :
    (ψ.comp φ).app z a = ψ.app z (φ.app (g.point z) a) := rfl

@[simp] theorem id_comp (φ : Map f M N) : (Sh.id N).comp φ = φ := rfl

@[simp] theorem comp_id (φ : Map f M N) : φ.comp (Sh.id M) = φ := rfl

theorem comp_assoc {W : Space} {Q : Sh W} {h : Hom W Z}
    (χ : Map h P Q) (ψ : Map g N P) (φ : Map f M N) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

def act (φ : Map f M N) (s : M.Raw) : N.Raw :=
  fun y => φ.app y (s (f.point y))

theorem act_apply (φ : Map f M N) (s) (y) :
    φ.act s y = φ.app y (s (f.point y)) := rfl

@[simp] theorem id_act (s : M.Raw) : (Sh.id M).act s = s := rfl

@[simp] theorem comp_act (ψ : Map g N P) (φ : Map f M N) (s : M.Raw) :
    (ψ.comp φ).act s = ψ.act (φ.act s) := rfl

theorem ext_act {φ ψ : Map f M N} (h : ∀ s, φ.act s = ψ.act s) : φ = ψ := by
  apply ext
  intro y a
  obtain ⟨s, _, rfl⟩ := M.repr a
  exact congrFun (h s) y

/-- Map on global sections. -/
@[implicit_reducible] def Γ (φ : Map f M N) : M.Γ →ₛₗ[f.reg] N.Γ where
  toFun s := ⟨φ.act s.1, fun _ => φ.reg (s.2 _)⟩
  map_add' _ _ := Sh.Γ.ext fun y => φ.map_add y _ _
  map_smul' _ _ := Sh.Γ.ext fun y => φ.map_smulO y _ _

@[simp] theorem Γ_val (φ : Map f M N) (s : M.Γ) : (φ.Γ s).val = φ.act s.val := rfl

@[simp] theorem id_Γ_apply (s : M.Γ) : (Sh.id M).Γ s = s := rfl

@[simp] theorem comp_Γ_apply (ψ : Map g N P) (φ : Map f M N) (s : M.Γ) :
    (ψ.comp φ).Γ s = ψ.Γ (φ.Γ s) := rfl

def G {K : Sh X} (φ : Arrow M K) : M.Γ →ₗ[O X] K.Γ := φ.Γ

@[simp] theorem G_apply {K : Sh X} (φ : Arrow M K) (s) : φ.G s = φ.Γ s := rfl

def over {A : Type} [CommRing A] [Over A X] [Over A Y]
    (φ : Map f M N) (hf : f.IsOver A) : M.Γ →ₗ[A] N.Γ where
  toFun := φ.Γ
  map_add' := φ.Γ.map_add
  map_smul' a s := by
    change φ.Γ (algebraMap A (O X) a • s) = _
    rw [LinearMap.map_smulₛₗ, hf]
    rfl

@[simp] theorem over_apply {A : Type} [CommRing A] [Over A X] [Over A Y]
    (φ : Map f M N) (hf : f.IsOver A) (s : M.Γ) : φ.over hf s = φ.Γ s := rfl

def Injective (φ : Map f M N) : Prop := ∀ y, Function.Injective (φ.app y)
def Surjective (φ : Map f M N) : Prop := ∀ y, Function.Surjective (φ.app y)
def Bijective (φ : Map f M N) : Prop := φ.Injective ∧ φ.Surjective

theorem Injective.Γ {K : Sh X} {φ : Arrow M K} (h : φ.Injective) :
    Function.Injective (fun s => φ.Γ s) := fun _ _ e =>
  Sh.Γ.ext fun x => h x (congrArg (fun t => t.val x) e)

def Exact {K L : Sh X} (φ : Arrow M K) (ψ : Arrow K L) : Prop :=
  ∀ x, Function.Exact (φ.app x) (ψ.app x)

theorem Injective.comp {φ : Map f M N} {ψ : Map g N P}
    (hψ : ψ.Injective) (hφ : φ.Injective) : (ψ.comp φ).Injective :=
  fun z => (hψ z).comp (hφ (g.point z))

theorem Surjective.comp {φ : Map f M N} {ψ : Map g N P}
    (hψ : ψ.Surjective) (hφ : φ.Surjective) : (ψ.comp φ).Surjective :=
  fun z => (hψ z).comp (hφ (g.point z))

theorem Bijective.comp {φ : Map f M N} {ψ : Map g N P}
    (hψ : ψ.Bijective) (hφ : φ.Bijective) : (ψ.comp φ).Bijective :=
  ⟨hψ.1.comp hφ.1, hψ.2.comp hφ.2⟩

theorem Bijective.app {φ : Map f M N} (hφ : φ.Bijective) (y : Point Y) :
    Function.Bijective (φ.app y) := ⟨hφ.1 y, hφ.2 y⟩

@[simp] theorem bijective_id : (Sh.id M).Bijective :=
  ⟨fun _ => Function.injective_id, fun _ => Function.surjective_id⟩

end Map

def SES {K L : Sh X} (φ : Arrow M K) (ψ : Arrow K L) : Prop :=
  φ.Injective ∧ φ.Exact ψ ∧ ψ.Surjective

namespace Map

/-! ### Addition and scaling of maps -/

instance : Zero (Map f M N) where
  zero :=
    { app := fun _ _ => 0
      map_add := by simp
      map_smul := by simp
      reg := fun _ => .zero }

instance : Add (Map f M N) where
  add φ ψ :=
    { app := fun y a => φ.app y a + ψ.app y a
      map_add := by intros; simp only [map_add]; exact add_add_add_comm _ _ _ _
      map_smul := by intros; simp only [map_smul, smul_add]
      reg := fun h => (φ.reg h).add (ψ.reg h) }

instance : Neg (Map f M N) where
  neg φ :=
    { app := fun y a => -φ.app y a
      map_add := by simp [add_comm]
      map_smul := by simp [map_smul]
      reg := fun h => (φ.reg h).neg }

instance : SMul (O Y) (Map f M N) where
  smul c φ :=
    { app := fun y a => c • φ.app y a
      map_add := by simp [smul_add]
      map_smul := by
        intro y r a
        rw [map_smul]
        exact smul_comm (algebraMap _ (Germ y) c) _ _
      reg := fun h => (φ.reg h).smulO c }

@[simp] theorem zero_app (y) (a) : (0 : Map f M N).app y a = 0 := rfl
@[simp] theorem neg_app (φ : Map f M N) (y) (a) :
    (-φ).app y a = -φ.app y a := rfl
@[simp] theorem add_app (φ ψ : Map f M N) (y) (a) :
    (φ + ψ).app y a = φ.app y a + ψ.app y a := rfl
@[simp] theorem smul_app (c : O Y) (φ : Map f M N) (y) (a) :
    (c • φ).app y a = c • φ.app y a := rfl

instance : AddCommGroup (Map f M N) where
  add_assoc _ _ _ := ext fun _ _ => add_assoc _ _ _
  zero_add _ := ext fun _ _ => zero_add _
  add_zero _ := ext fun _ _ => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ _ => neg_add_cancel _
  add_comm _ _ := ext fun _ _ => add_comm _ _

instance : Module (O Y) (Map f M N) where
  one_smul _ := ext fun _ _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ _ => mul_smul _ _ _
  smul_zero _ := ext fun _ _ => smul_zero _
  smul_add _ _ _ := ext fun _ _ => smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ => add_smul _ _ _
  zero_smul _ := ext fun _ _ => zero_smul _ _

instance {A : Type} [CommRing A] [Over A Y] : Module A (Map f M N) :=
  .compHom _ (algebraMap _ (O Y))

instance {A : Type} [CommRing A] [Over A Y] : IsScalarTower A (O Y) (Map f M N) where
  smul_assoc a c φ := by
    rw [Algebra.smul_def, mul_smul]
    rfl

@[simp] theorem sub_app (φ ψ : Map f M N) (y) (a) :
    (φ - ψ).app y a = φ.app y a - ψ.app y a :=
  (sub_eq_add_neg _ _).symm

@[simp] theorem smul_base_app {A : Type} [CommRing A] [Over A Y]
    (a : A) (φ : Map f M N) (y) (u) :
    (a • φ).app y u = a • φ.app y u := rfl

@[simp] theorem zero_act (s) : (0 : Map f M N).act s = 0 := rfl
@[simp] theorem add_act (φ ψ : Map f M N) (s) :
    (φ + ψ).act s = φ.act s + ψ.act s := rfl
@[simp] theorem neg_act (φ : Map f M N) (s) : (-φ).act s = -φ.act s := rfl
@[simp] theorem sub_act (φ ψ : Map f M N) (s) :
    (φ - ψ).act s = φ.act s - ψ.act s := (sub_eq_add_neg _ _).symm
@[simp] theorem smul_act (a : O Y) (φ : Map f M N) (s) :
    (a • φ).act s = a • φ.act s := rfl

/-! ### Lifting and descent along monos and epis -/

section lifting

variable {L : Sh Y} {u : Arrow L N}

theorem Injective.reg_iff (h : u.Injective) (y : Point Y) (s : L.Raw) :
    N.RegAt y (u.act s) ↔ L.RegAt y s := by
  refine ⟨fun hs => ?_, fun hs => u.reg hs⟩
  obtain ⟨t, ht, e⟩ := L.repr (s y)
  refine ht.congr ?_
  have h' : N.RegAt y (u.act t) := u.reg ht
  filter_upwards [h'.determines hs (congrArg (u.app y) e)] with z hz
  exact h z hz

theorem Injective.exists_lift (h : u.Injective) (φ : Map f M N)
    (hφ : ∀ y a, ∃ b, u.app y b = φ.app y a) :
    ∃! v : Map f M L, u.comp v = φ := by
  choose a ha using hφ
  refine ⟨⟨a, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y b c
    apply h y
    rw [map_add, ha, ha, ha, map_add]
  · intro y r b
    apply h y
    rw [map_smul, ha, ha, map_smul, Hom.germ_id]
    rfl
  · intro y s hs
    rw [← h.reg_iff]
    exact (φ.reg hs).congr (Eventually.of_forall (fun z => (ha z _).symm))
  · exact ext ha
  · intro v hv
    apply ext
    intro y b
    apply h y
    exact (congrArg (fun (k : Map f M N) => k.app y b) hv).trans (ha y b).symm

theorem Injective.cancel (h : u.Injective) {φ ψ : Map f M L}
    (e : u.comp φ = u.comp ψ) : φ = ψ :=
  ext fun y b => h y (congrArg (fun k : Map f M N => k.app y b) e)

end lifting

section descend

variable {L : Sh X} {u : Arrow M L}

theorem Surjective.local_lift (h : u.Surjective) {x : Point X} {s : L.Raw}
    (hs : L.RegAt x s) :
    ∃ t, M.RegAt x t ∧ ∀ᶠ p in 𝓝 x, u.app p (t p) = s p := by
  obtain ⟨a, e⟩ := h x (s x)
  obtain ⟨t, ht, rfl⟩ := M.repr a
  exact ⟨t, ht, (u.reg ht).determines hs e⟩

theorem Surjective.cancel (h : u.Surjective) {φ ψ : Map f L N}
    (e : φ.comp u = ψ.comp u) : φ = ψ :=
  ext fun y b => by
    obtain ⟨a, rfl⟩ := h (f.point y) b
    exact congrArg (fun k : Map f M N => k.app y a) e

theorem Surjective.exists_descend (h : u.Surjective) (φ : Map f M N)
    (hφ : ∀ y a, u.app (f.point y) a = 0 → φ.app y a = 0) :
    ∃! v : Map f L N, v.comp u = φ := by
  choose g hg using (fun x => h x)
  let q (y : Point Y) (b : L.stalk (f.point y)) := φ.app y (g _ b)
  have hq (y : Point Y) (a) : q y (u.app _ a) = φ.app y a := by
    unfold q
    rw [← sub_eq_zero, ← map_sub]
    apply hφ
    rw [map_sub, hg, sub_self]
  refine ⟨⟨q, ?_, ?_, ?_⟩, ext hq, ?_⟩
  · intro y b c
    obtain ⟨b, rfl⟩ := h _ b
    obtain ⟨c, rfl⟩ := h _ c
    rw [← map_add, hq, hq, hq, map_add]
  · intro y r b
    obtain ⟨b, rfl⟩ := h _ b
    rw [hq]
    have e := u.map_smul_id _ r b
    rw [← e, hq, map_smul]
  · intro y s hs
    obtain ⟨t, ht, e⟩ := h.local_lift hs
    apply (φ.reg ht).congr
    filter_upwards [(f.continuous_point.tendsto y).eventually e] with z hz
    rw [← hz, hq]
  · intro v hv
    exact h.cancel (hv.trans (ext hq).symm)

end descend

section inverse

variable {L : Sh X} {u : Arrow M L}

def Bijective.inv (h : u.Bijective) : Arrow L M :=
  (h.1.exists_lift (Sh.id L) h.2).exists.choose

theorem Bijective.comp_inv (h : u.Bijective) : u.comp h.inv = Sh.id L :=
  (h.1.exists_lift (Sh.id L) h.2).exists.choose_spec

theorem Bijective.inv_comp (h : u.Bijective) : h.inv.comp u = Sh.id M := by
  apply h.1.cancel
  exact congrArg (fun k : Arrow L L => k.comp u) h.comp_inv

theorem Bijective.Γ (h : u.Bijective) : Function.Bijective (fun s => u.Γ s) :=
  ⟨h.1.Γ, fun s => ⟨h.inv.Γ s, congrArg (fun k : Arrow L L => k.Γ s) h.comp_inv⟩⟩

end inverse
end Map
end Sh
end OAI.NumberTheory.BSD.AG
