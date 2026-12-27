module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pair
public import Mathlib.Topology.Category.TopCat.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory

universe v v' v'' u u' u''

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
  {F G H : C ⥤ TopCat.{0}}

/-- Projection on point-maps (defeq ordinary point-maps). -/
abbrev CMap.top {X Y : TopCat.{0}} (f : X ⟶ Y) : CMap X Y :=
  ⟨f.hom.toFun, f.hom.continuous⟩

theorem CMap.top_apply {X Y : TopCat.{0}} (f : X ⟶ Y) (x) : CMap.top f x = f x := rfl

namespace SheafFamily

/-- Reducible identity functor. -/
abbrev stay (C : Type u) [Category.{v} C] : C ⥤ C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Reducible functor composition. -/
abbrev thenF (P : C ⥤ C') (Q : C' ⥤ C'') : C ⥤ C'' where
  obj X := Q.obj (P.obj X)
  map f := Q.map (P.map f)
  map_id X := (P ⋙ Q).map_id X
  map_comp f g := (P ⋙ Q).map_comp f g

theorem stay_eq : stay C = 𝟭 C := rfl

theorem thenF_eq (P : C ⥤ C') (Q : C' ⥤ C'') : thenF P Q = P ⋙ Q := rfl

/-- Underlying map of spaces. -/
abbrev base (F : C ⥤ TopCat.{0}) {X Y} (f : X ⟶ Y) : CMap (F.obj X) (F.obj Y) :=
  CMap.top (F.map f)

theorem base_apply (F : C ⥤ TopCat.{0}) {X Y} (f : X ⟶ Y) (x) :
    base F f x = F.map f x := rfl

theorem base_id (F : C ⥤ TopCat.{0}) (X) : base F (𝟙 X) = .id _ := by
  unfold base
  rw [F.map_id]
  rfl

theorem base_comp (F : C ⥤ TopCat.{0}) {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    base F (f ≫ g) = (base F g).comp (base F f) := by
  unfold base
  rw [F.map_comp]
  rfl

/-- Like a natural transformation, with reducible maps of spaces for id and comp. -/
structure Base (F G : C ⥤ TopCat.{0}) where
  app (X) : CMap (F.obj X) (G.obj X)
  natural {X Y} (f : X ⟶ Y) (x) : app Y (base F f x) = base G f (app X x)

namespace Base

@[ext] theorem ext {α β : Base F G} (h : ∀ X x, α.app X x = β.app X x) : α = β := by
  have : α.app = β.app := funext fun X => CMap.ext (h X)
  cases α; cases β
  congr

theorem natural_eq (α : Base F G) {X Y} (f : X ⟶ Y) :
    (α.app Y).comp (base F f) = (base G f).comp (α.app X) :=
  CMap.ext (α.natural f)

abbrev id (F : C ⥤ TopCat.{0}) : Base F F where
  app _ := .id _
  natural _ _ := rfl

abbrev comp (β : Base G H) (α : Base F G) : Base F H where
  app X := (β.app X).comp (α.app X)
  natural f x := by rw [CMap.comp_apply, α.natural, β.natural]

abbrev pre (α : Base F G) (K : C' ⥤ C) : Base (thenF K F) (thenF K G) where
  app X := α.app (K.obj X)
  natural f x := α.natural (K.map f) x

abbrev ofNat (α : F ⟶ G) : Base F G where
  app X := CMap.top (α.app X)
  natural {X Y} f x :=
    congrArg (fun g : F.obj X ⟶ G.obj Y => g x) (α.naturality f)

instance : Coe (F ⟶ G) (Base F G) := ⟨ofNat⟩

abbrev whisker (F : C ⥤ TopCat.{0}) {K L : C' ⥤ C} (η : K ⟶ L) :
    Base (thenF K F) (thenF L F) where
  app X := base F (η.app X)
  natural {X Y} f x := by
    change base F (η.app Y) (base F (K.map f) x) = base F (L.map f) _
    rw [← CMap.comp_apply, ← base_comp, η.naturality, base_comp]

def toNat (α : Base F G) : F ⟶ G where
  app X := TopCat.ofHom (α.app X).toContinuousMap
  naturality _ _ f := TopCat.ext (α.natural f)

@[simp] theorem ofNat_toNat (α : Base F G) : ofNat α.toNat = α := rfl
@[simp] theorem toNat_ofNat (α : F ⟶ G) : (ofNat α).toNat = α := rfl

end Base
end SheafFamily

open SheafFamily

/--
Functorial family of sheaves. The functoriality axioms are formulated on arbitrary families of
stalk elements; this avoids dependent transport along equality of maps of spaces.
-/
structure SheafFamily (F : C ⥤ TopCat.{0}) where
  obj (X) : Sheaf (F.obj X)
  pull {X Y} (f : X ⟶ Y) : (obj Y).Map (base F f) (obj X)
  pull_id (X) (x) (s : ∀ y, (obj X).stalk y) : pull (𝟙 X) x (s _) = s x
  pull_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) (x) (s : ∀ z, (obj Z).stalk z) :
    pull (f ≫ g) x (s _) = pull f x (pull g _ (s _))

namespace SheafFamily

structure Map (T : SheafFamily F) (α : Base G F) (U : SheafFamily G) (i : ℤ := 0) where
  app (X) : (T.obj X).Map (α.app X) (U.obj X) i
  natural {X Y} (f : X ⟶ Y) (x) (s : ∀ y, (T.obj Y).stalk y) :
    app X x (T.pull f _ (s _)) = U.pull f x (app Y _ (s _))

abbrev Hom (T U : SheafFamily F) (i : ℤ := 0) := T.Map (.id F) U i

structure Pair (T U V : SheafFamily F) where
  app (X) : (T.obj X).Pair (U.obj X) (V.obj X)
  natural {X Y} (f : X ⟶ Y) (x a b) :
    V.pull f x (app Y _ a b) = app X x (T.pull f x a) (U.pull f x b)

/-- Scalars. -/
class Linear (T : SheafFamily F) (R : Type) [CommRing R]
    [∀ X x, Module R ((T.obj X).stalk x)] : Prop where
  obj (X) : (T.obj X).Linear R
  pull {X Y} (f : X ⟶ Y) : (T.pull f).Linear R

variable {α : Base G F} {β : Base H G}
  {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S} {i j : ℤ}
  {T : SheafFamily F}

theorem rebase_pull_id (T : SheafFamily F) (X) :
    (T.pull (𝟙 X)).rebase (base_id F X) = (T.obj X).id :=
  (Sheaf.Map.rebase_eq_iff ..).2 (T.pull_id X)

theorem rebase_pull_comp (T : SheafFamily F) {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (T.pull (f ≫ g)).rebase (base_comp F f g) = (T.pull f).comp (T.pull g) :=
  (Sheaf.Map.rebase_eq_iff ..).2 (T.pull_comp f g)

instance [m : ∀ X x, Module R ((T.obj X).stalk x)] [T.Linear R]
    (X) {n : ∀ x, Module R ((T.obj X).stalk x)} [e : Sheaf.Same (m X) n] :
    @Sheaf.Linear _ _ (T.obj X) R _ n := by
  obtain rfl := e.eq
  exact Linear.obj X

instance (T : SheafFamily F) : T.Linear ℤ where
  obj _ := inferInstance
  pull _ := Sheaf.Map.linear_int _

theorem pull_linear (T : SheafFamily F) (R : Type) [CommRing R]
    [∀ X x, Module R ((T.obj X).stalk x)] [T.Linear R]
    {X Y} (f : X ⟶ Y) : (T.pull f).Linear R :=
  Linear.pull f

section
variable (T)

/-- Global sections theory. -/
@[instance_reducible] def ΓTh : Theory C where
  obj X := (T.obj X).Γ
  pull f := (T.pull f).Γ
  pull_id X s := Sheaf.Γ.ext fun x => T.pull_id X x s
  pull_comp f g s := Sheaf.Γ.ext fun x => T.pull_comp f g x s

theorem ΓTh_obj (X) : T.ΓTh.obj X = (T.obj X).Γ := rfl

theorem ΓTh_pull {X Y} (f : X ⟶ Y) : T.ΓTh.pull f = (T.pull f).Γ := rfl

variable [∀ X x, Module R ((T.obj X).stalk x)] [T.Linear R]

instance ΓTh_module (X) : Module R (T.ΓTh.obj X) :=
  (inferInstance : Module R (T.obj X).Γ)

theorem ΓTh_linear : T.ΓTh.Linear R where
  obj X := (inferInstance : (T.obj X).Γ.Linear R)
  pull f := (T.pull_linear R f).Γ

instance {n : ∀ X, Module R (T.ΓTh.obj X)} [e : Sheaf.Same (ΓTh_module T) n] :
    @Theory.Linear _ _ T.ΓTh R _ n := by
  obtain rfl := e.eq
  exact T.ΓTh_linear

end

section
variable (T) (K : C' ⥤ C)

@[instance_reducible] def pre : SheafFamily (thenF K F) where
  obj X := T.obj (K.obj X)
  pull f := T.pull (K.map f)
  pull_id X x s := by
    change T.pull (K.map (𝟙 X)) x (s (base F (K.map (𝟙 X)) x)) = _
    rw [K.map_id]
    exact T.pull_id _ x s
  pull_comp f g x s := by
    change T.pull (K.map (f ≫ g)) x (s (base F (K.map (f ≫ g)) x)) = _
    rw [K.map_comp]
    exact T.pull_comp _ _ x s

theorem pre_obj (X) : (T.pre K).obj X = T.obj (K.obj X) := rfl

theorem pre_pull {X Y} (f : X ⟶ Y) : (T.pre K).pull f = T.pull (K.map f) := rfl

theorem pre_pre (L : C'' ⥤ C') : (T.pre K).pre L = T.pre (thenF L K) := rfl

theorem pre_identity : T.pre (stay C) = T := rfl

theorem pre_ΓTh : (T.pre K).ΓTh = T.ΓTh.pre K := rfl

variable [m : ∀ X x, Module R ((T.obj X).stalk x)]

instance pre_module (X x) : Module R (((T.pre K).obj X).stalk x) :=
  m (K.obj X) x

variable [T.Linear R]

theorem pre_linear : (T.pre K).Linear R where
  obj X := (inferInstance : (T.obj (K.obj X)).Linear R)
  pull f := T.pull_linear R (K.map f)

instance {n : ∀ X x, Module R (((T.pre K).obj X).stalk x)}
    [e : Sheaf.Same (pre_module T K) n] : @Linear _ _ _ (T.pre K) R _ n := by
  obtain rfl := e.eq
  exact T.pre_linear K (R:=R)

end

namespace Map

variable {U : SheafFamily G} {V : SheafFamily H}

@[ext] theorem ext {u v : T.Map α U i}
    (h : ∀ X x a, u.app X x a = v.app X x a) : u = v := by
  have : u.app = v.app := funext fun X => Sheaf.Map.ext fun x => DG.Hom.ext (h X x)
  cases u; cases v
  congr

theorem rebase_natural (u : T.Map α U i) {X Y} (f : X ⟶ Y) :
    ((u.app X).composeRight (T.pull f)).rebase (α.natural_eq f).symm =
      (U.pull f).composeLeft (u.app Y) :=
  (Sheaf.Map.rebase_eq_iff ..).2 (u.natural f)

theorem natural_id {U : SheafFamily F} (u : T.Hom U i) {X Y} (f : X ⟶ Y) (x a) :
    u.app X x (T.pull f x a) = U.pull f x (u.app Y _ a) := by
  obtain ⟨s, hs⟩ := (T.obj Y).realize a
  rw [← hs.2]
  exact u.natural f x s

@[instance_reducible] def pre (u : T.Map α U i) (K : C' ⥤ C) :
    (T.pre K).Map (α.pre K) (U.pre K) i where
  app X := u.app (K.obj X)
  natural f x s := u.natural (K.map f) x s

theorem pre_app (u : T.Map α U i) (K : C' ⥤ C) (X) : (u.pre K).app X = u.app (K.obj X) := rfl

def Semilinear (u : T.Map α U i)
    [∀ X x, Module R ((T.obj X).stalk x)] [∀ X x, Module S ((U.obj X).stalk x)]
    (σ : R →+* S) : Prop :=
  ∀ X, (u.app X).Semilinear σ

abbrev Linear (u : T.Map α U i) (R : Type) [CommRing R]
    [∀ X x, Module R ((T.obj X).stalk x)] [∀ X x, Module R ((U.obj X).stalk x)] : Prop :=
  u.Semilinear (.id R)

theorem Semilinear.pre {u : T.Map α U i}
    [∀ X x, Module R ((T.obj X).stalk x)] [∀ X x, Module S ((U.obj X).stalk x)]
    (hu : u.Semilinear σ) (K : C' ⥤ C) : (u.pre K).Semilinear σ :=
  fun X => hu (K.obj X)

@[instance_reducible] def ΓTh (u : T.Map α U i) : T.ΓTh.Hom U.ΓTh i where
  app X := (u.app X).Γ
  natural f s := Sheaf.Γ.ext fun x => u.natural f x s.val

theorem ΓTh_app (u : T.Map α U i) (X) : u.ΓTh.app X = (u.app X).Γ := rfl

theorem pre_ΓTh (u : T.Map α U i) (K : C' ⥤ C) : (u.pre K).ΓTh = u.ΓTh.pre K := rfl

theorem Semilinear.ΓTh {u : T.Map α U i}
    [∀ X x, Module R ((T.obj X).stalk x)] [T.Linear R]
    [∀ X x, Module S ((U.obj X).stalk x)] [U.Linear S]
    (hu : u.Semilinear σ) : u.ΓTh.Semilinear σ :=
  fun X => (hu X).Γ

def cast (u : T.Map α U i) (e : i = j) : T.Map α U j where
  app X := (u.app X).cast e
  natural f x s := u.natural f x s

def compose (v : U.Map β V j) (u : T.Map α U i) : T.Map (α.comp β) V (i+j) where
  app X := (v.app X).compose (u.app X)
  natural {X Y} f x s := by
    change v.app X x (u.app X (β.app X x) (T.pull f _ (s _))) = _
    rw [u.natural f _ s]
    exact v.natural f x (fun y => u.app Y y (s _))

def composeLeft (v : U.Map β V) (u : T.Map α U i) : T.Map (α.comp β) V i :=
  (v.compose u).cast (add_zero _)

def composeRight (v : U.Map β V i) (u : T.Map α U) : T.Map (α.comp β) V i :=
  (v.compose u).cast (zero_add _)

def comp (v : U.Map β V) (u : T.Map α U) : T.Map (α.comp β) V :=
  v.compose u

@[simp] theorem cast_app (u : T.Map α U i) (e : i = j) (X) :
    (u.cast e).app X = (u.app X).cast e := rfl

@[simp] theorem compose_app (v : U.Map β V j) (u : T.Map α U i) (X) :
    (v.compose u).app X = (v.app X).compose (u.app X) := rfl

@[simp] theorem composeLeft_app (v : U.Map β V) (u : T.Map α U i) (X) :
    (v.composeLeft u).app X = (v.app X).composeLeft (u.app X) := rfl

@[simp] theorem composeRight_app (v : U.Map β V i) (u : T.Map α U) (X) :
    (v.composeRight u).app X = (v.app X).composeRight (u.app X) := rfl

@[simp] theorem comp_app (v : U.Map β V) (u : T.Map α U) (X) :
    (v.comp u).app X = (v.app X).comp (u.app X) := rfl

theorem cast_ΓTh (u : T.Map α U i) (e : i = j) : (u.cast e).ΓTh = u.ΓTh.cast e := rfl

theorem compose_ΓTh (v : U.Map β V j) (u : T.Map α U i) :
    (v.compose u).ΓTh = v.ΓTh.compose u.ΓTh := rfl

theorem composeLeft_ΓTh (v : U.Map β V) (u : T.Map α U i) :
    (v.composeLeft u).ΓTh = v.ΓTh.composeLeft u.ΓTh := rfl

theorem composeRight_ΓTh (v : U.Map β V i) (u : T.Map α U) :
    (v.composeRight u).ΓTh = v.ΓTh.composeRight u.ΓTh := rfl

theorem comp_ΓTh (v : U.Map β V) (u : T.Map α U) :
    (v.comp u).ΓTh = v.ΓTh.comp u.ΓTh := rfl

namespace Semilinear

variable {R' : Type} [CommRing R'] {τ : S →+* R'}
  [∀ X x, Module R ((T.obj X).stalk x)]
  [∀ X x, Module S ((U.obj X).stalk x)]
  [∀ X x, Module R' ((V.obj X).stalk x)]

theorem cast {u : T.Map α U i} (hu : u.Semilinear σ) (e : i = j) : (u.cast e).Semilinear σ :=
  hu

theorem compose {v : U.Map β V j} {u : T.Map α U i}
    (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.compose u).Semilinear (τ.comp σ) :=
  fun X => (hv X).compose (hu X)

theorem composeLeft {v : U.Map β V} {u : T.Map α U i}
    (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.composeLeft u).Semilinear (τ.comp σ) :=
  fun X => (hv X).composeLeft (hu X)

theorem composeRight {v : U.Map β V i} {u : T.Map α U}
    (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.composeRight u).Semilinear (τ.comp σ) :=
  fun X => (hv X).composeRight (hu X)

theorem comp {v : U.Map β V} {u : T.Map α U}
    (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.comp u).Semilinear (τ.comp σ) :=
  fun X => (hv X).comp (hu X)

end Semilinear
end Map

variable {K L : C' ⥤ C}

section
variable (T)

def id : T.Hom T where
  app X := (T.obj X).id
  natural _ _ _ := rfl

@[simp] theorem id_app (X) : T.id.app X = (T.obj X).id := rfl

theorem id_ΓTh : T.id.ΓTh = T.ΓTh.id := rfl

@[instance_reducible] def nat (η : K ⟶ L) :
    (T.pre L).Map (.whisker F η) (T.pre K) where
  app X := T.pull (η.app X)
  natural {X Y} f x s := by
    refine (T.pull_comp (η.app X) (L.map f) x s).symm.trans ?_
    rw [← η.naturality]
    exact T.pull_comp (K.map f) (η.app Y) x s

theorem nat_app (η : K ⟶ L) (X) : (T.nat η).app X = T.pull (η.app X) := rfl

theorem nat_ΓTh (η : K ⟶ L) : (T.nat η).ΓTh = T.ΓTh.nat η := rfl

end

theorem id_linear (T : SheafFamily F) (R : Type) [CommRing R]
    [∀ X x, Module R ((T.obj X).stalk x)] : T.id.Linear R :=
  fun _ _ _ _ => rfl

theorem nat_linear (T : SheafFamily F) (R : Type) [CommRing R]
    [∀ X x, Module R ((T.obj X).stalk x)] [T.Linear R]
    (η : K ⟶ L) : (T.nat η).Linear R :=
  fun X => T.pull_linear R (η.app X)

namespace Pair

variable {U V : SheafFamily F} {T' U' V' : SheafFamily G}

@[ext] theorem ext {p q : T.Pair U V}
    (h : ∀ X x a b, p.app X x a b = q.app X x a b) : p = q := by
  have : p.app = q.app := funext fun X => Sheaf.Pair.ext fun x => DG.Pair.ext (h X x)
  cases p; cases q
  congr

def Bilinear (p : T.Pair U V) (R : Type) [CommRing R]
    [∀ X x, Module R ((T.obj X).stalk x)]
    [∀ X x, Module R ((U.obj X).stalk x)]
    [∀ X x, Module R ((V.obj X).stalk x)] : Prop :=
  ∀ X, (p.app X).Bilinear R

def CommSq (p : T.Pair U V) (q : T'.Pair U' V')
    (u : T.Map α T') (v : U.Map α U') (w : V.Map α V') : Prop :=
  ∀ X x a b, w.app X x (p.app X _ a b) = q.app X x (u.app X x a) (v.app X x b)

section
variable (p : T.Pair U V)

@[instance_reducible] def ΓTh : T.ΓTh.Pair U.ΓTh V.ΓTh where
  app X := (p.app X).Γ
  natural f s t := Sheaf.Γ.ext fun x => p.natural f x (s.val _) (t.val _)

theorem ΓTh_app (X) : p.ΓTh.app X = (p.app X).Γ := rfl

@[instance_reducible] def pre (K : C' ⥤ C) : (T.pre K).Pair (U.pre K) (V.pre K) where
  app X := p.app (K.obj X)
  natural f x a b := p.natural (K.map f) x a b

theorem pre_app (K : C' ⥤ C) (X) : (p.pre K).app X = p.app (K.obj X) := rfl

theorem pre_ΓTh (K : C' ⥤ C) : (p.pre K).ΓTh = p.ΓTh.pre K := rfl

theorem commSq_nat (η : K ⟶ L) :
    (p.pre L).CommSq (p.pre K) (T.nat η) (U.nat η) (V.nat η) :=
  fun X => p.natural (η.app X)
end

variable {p : T.Pair U V}

namespace Bilinear

variable [∀ X x, Module R ((T.obj X).stalk x)]
  [∀ X x, Module R ((U.obj X).stalk x)]
  [∀ X x, Module R ((V.obj X).stalk x)]

theorem pre (hp : p.Bilinear R) (K : C' ⥤ C) : (p.pre K).Bilinear R := fun X => hp (K.obj X)

theorem ΓTh [T.Linear R] [U.Linear R] [V.Linear R]
    (hp : p.Bilinear R) : p.ΓTh.Bilinear R :=
  fun X => (hp X).Γ

end Bilinear

namespace CommSq

variable {q : T'.Pair U' V'} {u : T.Map α T'} {v : U.Map α U'} {w : V.Map α V'}

theorem pre (h : p.CommSq q u v w) (K : C' ⥤ C) :
    (p.pre K).CommSq (q.pre K) (u.pre K) (v.pre K) (w.pre K) :=
  fun X => h (K.obj X)

theorem ΓTh (h : p.CommSq q u v w) :
    p.ΓTh.CommSq q.ΓTh u.ΓTh v.ΓTh w.ΓTh :=
  fun X s t => Sheaf.Γ.ext fun x => h X x (s.val _) (t.val _)

theorem trans {T'' U'' V'' : SheafFamily H} {r : T''.Pair U'' V''}
    {u' : T'.Map β T''} {v' : U'.Map β U''} {w' : V'.Map β V''}
    (h : p.CommSq q u v w) (h' : q.CommSq r u' v' w') :
    p.CommSq r (u'.comp u) (v'.comp v) (w'.comp w) := by
  intro X x a b
  change w'.app X x (w.app X (β.app X x) (p.app X (α.app X (β.app X x)) a b)) = _
  rw [h X, h' X]
  rfl

end CommSq
end Pair
end SheafFamily
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
