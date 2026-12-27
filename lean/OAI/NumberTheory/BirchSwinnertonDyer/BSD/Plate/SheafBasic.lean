module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGProducts
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Sheaves

A concrete germ formulation for bounded below complexes of sheaves of abelian
groups. Maps here are maps of coefficients over continuous maps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology

/-- A bounded-below complex of sheaves of abelian groups. Data: stalks and
which families of values are sections locally. No degree-uniformity required
of such a family, but it follows locally. -/
structure Sheaf (X : Type) [TopologicalSpace X] where
  stalk : X → DG
  Good : X → (∀ x, stalk x) → Prop
  good_congr {x s t} : Good x s → (∀ᶠ z in 𝓝 x, s z = t z) → Good x t
  good_eventually {x s} : Good x s → ∀ᶠ z in 𝓝 x, Good z s
  good_zero (x) : Good x 0
  good_add {x s t} : Good x s → Good x t → Good x (s+t)
  good_neg {x s} : Good x s → Good x (-s)
  good_part {x s} : Good x s → ∀ i, Good x (fun z => (stalk z).part i (s z))
  good_d {x s} : Good x s → Good x (fun z => (stalk z).d (s z))
  separated {x s} : Good x s → s x = 0 → ∀ᶠ z in 𝓝 x, s z = 0
  realize {x} (a : stalk x) : ∃ s, Good x s ∧ s x = a
  bdd : ∃ i, ∀ x, (stalk x).GE i

/-- Small wrapper like ContinuousMap, but coercion to function is via direct
projection, for good defeq behavior of identity and composition on indices
of stalks. -/
structure CMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  fn : X → Y
  continuous : Continuous fn

namespace CMap

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

instance : CoeFun (CMap X Y) (fun _ => X → Y) where
  coe := fn

@[ext] theorem ext {f g : CMap X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext h

theorem congr_point {f g : CMap X Y} (e : f = g) (x) : f x = g x := by rw [e]

theorem tendsto (f : CMap X Y) (x) : Tendsto f (𝓝 x) (𝓝 (f x)) :=
  f.continuous.tendsto x

abbrev id (X : Type) [TopologicalSpace X] : CMap X X := ⟨fun x => x,continuous_id⟩

abbrev comp (f : CMap Y Z) (g : CMap X Y) : CMap X Z :=
  ⟨fun x => f (g x),f.continuous.comp g.continuous⟩

theorem id_apply (x : X) : id X x = x := rfl
theorem comp_apply (f : CMap Y Z) (g : CMap X Y) (x) : f.comp g x = f (g x) := rfl

abbrev ofContinuousMap (f : C(X,Y)) : CMap X Y := ⟨f, f.continuous⟩
instance : Coe C(X,Y) (CMap X Y) := ⟨ofContinuousMap⟩

def toContinuousMap (f : CMap X Y) : C(X,Y) := ⟨f, f.continuous⟩

@[simp] theorem toContinuousMap_apply (f : CMap X Y) (x) : f.toContinuousMap x = f x := rfl

abbrev const (X : Type) [TopologicalSpace X] (y : Y) : CMap X Y :=
  ⟨fun _ => y,continuous_const⟩

abbrev subtype (U : Set X) : CMap U X := ⟨Subtype.val,continuous_subtype_val⟩

abbrev inclusion {U V : Set X} (h : U ⊆ V) : CMap U V :=
  ⟨fun x => ⟨x.1,h x.2⟩,continuous_subtype_val.subtype_mk _⟩

abbrev restrict (f : CMap X Y) {U V} (h : Set.MapsTo f U V) : CMap U V :=
  ⟨fun x => ⟨f x,h x.2⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩

end CMap

namespace Sheaf

attribute [simp] good_zero

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Sheaf X} {x : X} {i j : ℤ}

namespace Good

variable {s t : ∀ x, A.stalk x}

theorem congr (h : A.Good x s) (e : ∀ᶠ z in 𝓝 x, s z = t z) : A.Good x t :=
  A.good_congr h e

theorem eventually (h : A.Good x s) : ∀ᶠ z in 𝓝 x, A.Good z s :=
  A.good_eventually h

theorem add (h : A.Good x s) (k : A.Good x t) : A.Good x (s+t) := A.good_add h k
theorem neg (h : A.Good x s) : A.Good x (-s) := A.good_neg h
theorem sub (h : A.Good x s) (k : A.Good x t) : A.Good x (s-t) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem part (h : A.Good x s) (i) : A.Good x (fun z => (A.stalk z).part i (s z)) :=
  A.good_part h i
theorem d (h : A.Good x s) : A.Good x (fun z => (A.stalk z).d (s z)) :=
  A.good_d h

theorem tw (h : A.Good x s) (i) : A.Good x (fun z => tw i (s z)) := by
  unfold Plate.tw
  by_cases e : Even i
  · simpa [e] using h
  · simp only [_root_.ite_eq_right e]; exact h.neg

theorem eq_zero (h : A.Good x s) (e : s x = 0) : ∀ᶠ z in 𝓝 x, s z = 0 := A.separated h e

theorem eq (h : A.Good x s) (k : A.Good x t) (e : s x = t x) : ∀ᶠ z in 𝓝 x, s z = t z :=
  ((h.sub k).eq_zero (sub_eq_zero.mpr e)).mono fun _ => sub_eq_zero.mp

theorem deg (h : A.Good x s) (hx : (A.stalk x).Deg i (s x)) :
    ∀ᶠ z in 𝓝 x, (A.stalk z).Deg i (s z) :=
  (h.part i).eq h hx.eq

theorem cycle (h : A.Good x s) (hx : (A.stalk x).Cycle (s x)) :
    ∀ᶠ z in 𝓝 x, (A.stalk z).Cycle (s z) :=
  h.d.eq_zero hx.eq

end Good

theorem isOpen_good (A : Sheaf X) (s) : IsOpen { x | A.Good x s } :=
  isOpen_iff_mem_nhds.mpr (fun _ hs => A.good_eventually hs)

theorem good_sum {I : Type*} {t : Finset I} {s : I → ∀ x, A.stalk x} (h : ∀ i ∈ t, A.Good x (s i)) :
    A.Good x (∑ i ∈ t, s i) :=
  Finset.sum_induction _ _ (fun _ _ => Good.add) (A.good_zero _) h

theorem realize_deg (A : Sheaf X) {a : A.stalk x} (ha : (A.stalk x).Deg i a) :
    ∃ s, A.Good x s ∧ (∀ z, (A.stalk z).Deg i (s z)) ∧ s x = a := by
  obtain ⟨s,hs,rfl⟩ := A.realize a
  exact ⟨_,hs.part i,fun _ => DG.deg_part ..,ha.eq⟩

/-- Reduction for local families: if a property is additive on good families
and respects restriction near the given point, it suffices to know it for
everywhere homogeneous good families. -/
theorem Good.of_deg {s : ∀ x, A.stalk x} (h : A.Good x s) (P : (∀ x, A.stalk x) → Prop)
    (congr : ∀ s t, A.Good x s → (∀ᶠ z in 𝓝 x, s z = t z) → P s → P t)
    (add : ∀ s t, A.Good x s → A.Good x t → P s → P t → P (s+t))
    (deg : ∀ i s, A.Good x s → (∀ z, (A.stalk z).Deg i (s z)) → P s) :
    P s := by
  have aux (a : A.stalk x) : ∃ t, A.Good x t ∧ t x = a ∧ P t := by
    induction a using DG.induction with
    | deg i a ha =>
      obtain ⟨t,ht,dt,rfl⟩ := A.realize_deg ha
      exact ⟨_,ht,rfl,deg i t ht dt⟩
    | add a b ha hb =>
      obtain ⟨t,ht,rfl,pt⟩ := ha
      obtain ⟨u,hu,rfl,pu⟩ := hb
      exact ⟨_,ht.add hu,rfl,add t u ht hu pt pu⟩
  obtain ⟨t,ht,e,pt⟩ := aux (s x)
  exact congr t s ht (ht.eq h e) pt

theorem Good.par {s} (h : A.Good x s) (n) :
    A.Good x (fun z => (A.stalk z).par n (s z)) := by
  apply h.of_deg (fun s => A.Good x (fun z => (A.stalk z).par n (s z)))
  · exact fun s t _ e hs => hs.congr (e.mono fun _ hz => by rw [hz])
  · intro s t _ _ hs ht
    simp only [Pi.add_apply,map_add]
    exact hs.add ht
  · intro i s hs ds
    simp only [(ds _).par]
    exact hs.tw _

theorem Good.odd {s} (h : A.Good x s) :
    A.Good x (fun z => (A.stalk z).odd (s z)) := h.par 1

theorem realize_joint (A : Sheaf X) (a : A.stalk x) :
    ∃ s, A.Good x s ∧ DG.Joint A.stalk s ∧ s x = a := by
  induction a using DG.induction with
  | deg i a ha =>
    obtain ⟨s,hs,ds,e⟩ := A.realize_deg ha
    exact ⟨_,hs,DG.joint_of_deg i ds,e⟩
  | add a b ha hb =>
    obtain ⟨s,hs,js,rfl⟩ := ha
    obtain ⟨t,ht,jt,rfl⟩ := hb
    exact ⟨_,hs.add ht,js.add jt,rfl⟩

theorem Good.joint {s} (h : A.Good x s) :
    ∃ t, DG.Joint A.stalk t ∧ A.Good x t ∧ (∀ᶠ z in 𝓝 x, t z = s z) := by
  obtain ⟨t,ht,jt,e⟩ := A.realize_joint (s x)
  exact ⟨_,jt,ht,ht.eq h e⟩

section Bounds
variable (A)

def GE (i : ℤ) : Prop := ∀ x, (A.stalk x).GE i
def LE (i : ℤ) : Prop := ∀ x, (A.stalk x).LE i
def Single (i : ℤ) : Prop := ∀ x, (A.stalk x).Single i
def Acyclic : Prop := ∀ x, (A.stalk x).Acyclic

theorem exists_ge : ∃ i, A.GE i := A.bdd

theorem stalk_bdd (x) : (A.stalk x).BddBelow := A.bdd.imp fun _ h => h x

variable {A}

theorem GE.mono (h : A.GE i) (e : j ≤ i) : A.GE j := fun x => (h x).mono e
theorem LE.mono (h : A.LE i) (e : i ≤ j) : A.LE j := fun x => (h x).mono e
theorem Single.ge (h : A.Single i) : A.GE i := fun x => (h x).ge
theorem Single.le (h : A.Single i) : A.LE i := fun x => (h x).le
end Bounds

class Linear (A : Sheaf X) (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] : Prop where
  stalk (x : X) : (A.stalk x).Linear R
  smul {x : X} {s} : A.Good x s → ∀ r : R, A.Good x (r • s)

/-- A reflexive class. Used to shield instance search from higher-order
unification problems with module families: when projecting a sheaf's linearity
to a stalk with known module structure, we tell Lean to synthesize the whole
module family separately and only then compare module structures. -/
class Same {α : Sort*} (a b : α) : Prop where
  eq : a = b

instance {α : Sort*} (a : α) : Same a a := ⟨rfl⟩

instance {R : Type} [CommRing R] [m : ∀ x, Module R (A.stalk x)] [A.Linear R] {n : Module R (A.stalk x)}
    [e : Same (m x) n] : @DG.Linear (A.stalk x) R _ n := by
  obtain rfl := e.eq
  exact Linear.stalk x

@[instance_reducible]
def localGroup (A : Sheaf X) (x : X) : AddSubgroup (∀ x, A.stalk x) where
  carrier := { s | A.Good x s }
  zero_mem' := A.good_zero x
  add_mem' := Good.add
  neg_mem' := Good.neg

theorem Good.nsmul {s} (h : A.Good x s) (n : ℕ) : A.Good x (n • s) :=
  (A.localGroup x).nsmul_mem h n
theorem Good.zsmul {s} (h : A.Good x s) (n : ℤ) : A.Good x (n • s) :=
  (A.localGroup x).zsmul_mem h n

instance : A.Linear ℤ := ⟨fun _ => inferInstance,fun h => h.zsmul⟩

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem Good.smul [∀ x, Module R (A.stalk x)] [A.Linear R] {s} (h : A.Good x s) (r : R) :
    A.Good x (r • s) :=
  Linear.smul h r

/-- Map of coefficients over a continuous map of spaces. -/
structure Map (A : Sheaf X) (f : CMap Y X) (B : Sheaf Y) (k : ℤ := 0) where
  at_ (y) : (A.stalk (f y)).Hom (B.stalk y) k
  good' {y s} : A.Good (f y) s → B.Good y (fun z => at_ z (s (f z)))

abbrev Hom (A D : Sheaf X) (k : ℤ := 0) := A.Map (CMap.id X) D k

variable {B : Sheaf Y} {C : Sheaf Z} {D : Sheaf X}
  {f : CMap Y X} {g : CMap Z Y}

namespace Map

instance : DFunLike (A.Map f B i) Y (fun y => (A.stalk (f y)).Hom (B.stalk y) i) where
  coe := at_
  coe_injective := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

@[simp] theorem at_eq (u : A.Map f B i) : u.at_ = ⇑u := rfl

@[ext] theorem ext {u v : A.Map f B i} (h : ∀ y, u y = v y) : u = v := by
  cases u; cases v; congr; exact funext h

@[simp] theorem mk_apply (φ : ∀ y, (A.stalk (f y)).Hom (B.stalk y) i) (h y) :
    Map.mk φ h y = φ y := rfl

theorem good (u : A.Map f B i) {y s} (h : A.Good (f y) s) :
    B.Good y (fun z => u z (s (f z))) := u.good' h

def cast (u : A.Map f B i) (e : i = j) : A.Map f B j where
  at_ y := (u y).cast e
  good' h := u.good' h

@[simp] theorem cast_apply (u : A.Map f B i) (e : i = j) (y) :
    u.cast e y = (u y).cast e := rfl

def compose (v : B.Map g C j) (u : A.Map f B i) : A.Map (f.comp g) C (i+j) where
  at_ z := (v z).compose (u (g z))
  good' h := v.good (u.good h)

def composeLeft (v : B.Map g C) (u : A.Map f B i) : A.Map (f.comp g) C i :=
  (v.compose u).cast (add_zero _)
def composeRight (v : B.Map g C i) (u : A.Map f B) : A.Map (f.comp g) C i :=
  (v.compose u).cast (zero_add _)
def comp (v : B.Map g C) (u : A.Map f B) : A.Map (f.comp g) C := v.compose u

@[simp] theorem compose_apply (v : B.Map g C j) (u : A.Map f B i) (z) :
    v.compose u z = (v z).compose (u (g z)) := rfl
@[simp] theorem composeLeft_apply (v : B.Map g C) (u : A.Map f B i) (z) :
    v.composeLeft u z = (v z).composeLeft (u (g z)) := rfl
@[simp] theorem composeRight_apply (v : B.Map g C i) (u : A.Map f B) (z) :
    v.composeRight u z = (v z).composeRight (u (g z)) := rfl
@[simp] theorem comp_apply (v : B.Map g C) (u : A.Map f B) (z) :
    v.comp u z = (v z).comp (u (g z)) := rfl

end Map

def id (A : Sheaf X) : A.Hom A where
  at_ x := (A.stalk x).id
  good' h := h

@[simp] theorem id_apply (A : Sheaf X) (x) : A.id x = (A.stalk x).id := rfl

def differential (A : Sheaf X) : A.Hom A 1 where
  at_ x := (A.stalk x).differential
  good' h := h.d

@[simp] theorem differential_apply (A : Sheaf X) (x) :
    A.differential x = (A.stalk x).differential := rfl

namespace Map

instance : Zero (A.Map f B i) := ⟨⟨fun _ => 0,fun _ => B.good_zero _⟩⟩
instance : Add (A.Map f B i) :=
  ⟨fun u v => ⟨fun x => u x + v x,fun h => (u.good h).add (v.good h)⟩⟩
instance : Neg (A.Map f B i) :=
  ⟨fun u => ⟨fun x => -u x,fun h => (u.good h).neg⟩⟩
instance : _root_.Sub (A.Map f B i) :=
  ⟨fun u v => ⟨fun x => u x - v x,fun h => (u.good h).sub (v.good h)⟩⟩
instance : SMul ℕ (A.Map f B i) :=
  ⟨fun n u => ⟨fun x => n • u x,fun h => (u.good h).nsmul n⟩⟩
instance [∀ y, Module R (B.stalk y)] [B.Linear R] : SMul R (A.Map f B i) :=
  ⟨fun r u => ⟨fun x => r • u x,fun h => (u.good h).smul r⟩⟩

instance : AddCommGroup (A.Map f B i) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [∀ y, Module R (B.stalk y)] [B.Linear R] : Module R (A.Map f B i) :=
  Function.Injective.module R
    (⟨⟨DFunLike.coe,rfl⟩, fun _ _ => rfl⟩ : A.Map f B i →+ (∀ x : Y, (A.stalk (f x)).Hom (B.stalk x) i))
    DFunLike.coe_injective (fun _ _ => rfl)

def eval (x : Y) : A.Map f B i →+ (A.stalk (f x)).Hom (B.stalk x) i where
  toFun u := u x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem zero_apply (x₀ : Y) : (0 : A.Map f B i) x₀ = 0 := rfl
@[simp] theorem add_apply (u v : A.Map f B i) (x : Y) : (u+v) x = u x + v x := rfl
@[simp] theorem neg_apply (u : A.Map f B i) (x : Y) : (-u) x = -u x := rfl
@[simp] theorem sub_apply (u v : A.Map f B i) (x : Y) : (u-v) x = u x - v x := rfl
@[simp] theorem nsmul_apply (n : ℕ) (u : A.Map f B i) (x : Y) : (n • u) x = n • u x := rfl
@[simp] theorem smul_apply [∀ y, Module R (B.stalk y)] [B.Linear R] (r : R) (u : A.Map f B i) (x : Y) :
    (r • u) x = r • u x := rfl
@[simp] theorem tw_apply (k) (u : A.Map f B i) (x : Y) : tw k u x = tw k (u x) :=
  map_tw (eval x) _ _
@[simp] theorem sum_apply {I : Type*} (s : Finset I) (u : I → A.Map f B i) (x : Y) :
    (∑ j ∈ s, u j) x = ∑ j ∈ s, u j x :=
  map_sum (eval x) _ _

def Semilinear (u : A.Map f B i) [∀ x, Module R (A.stalk x)] [∀ y, Module S (B.stalk y)]
    (σ : R →+* S) : Prop :=
  ∀ y, (u y).Semilinear σ

abbrev Linear (u : A.Map f B i) (R : Type) [CommRing R]
    [∀ x, Module R (A.stalk x)] [∀ y, Module R (B.stalk y)] : Prop :=
  u.Semilinear (.id R)

theorem linear_int (u : A.Map f B i) : u.Linear ℤ := fun y => (u y).linear_int

theorem Linear.map_smul [∀ x, Module R (A.stalk x)] [∀ y, Module R (B.stalk y)]
    {u : A.Map f B i} (h : u.Linear R) (y) (r : R) (a) :
    u y (r • a) = r • u y a := h y r a

namespace Semilinear

variable [∀ x, Module R (A.stalk x)] [∀ y, Module S (B.stalk y)]
  {σ : R →+* S} {u v : A.Map f B i}

theorem stalk (h : u.Semilinear σ) (y) : (u y).Semilinear σ := h y

theorem map_smul (h : u.Semilinear σ) (y r a) : u y (r • a) = σ r • u y a :=
  h y r a

theorem zero : (0 : A.Map f B i).Semilinear σ :=
  fun _ => DG.Hom.Semilinear.zero

theorem add (h : u.Semilinear σ) (k : v.Semilinear σ) : (u+v).Semilinear σ :=
  fun y => (h y).add (k y)

theorem neg (h : u.Semilinear σ) : (-u).Semilinear σ :=
  fun y => (h y).neg

theorem sub (h : u.Semilinear σ) (k : v.Semilinear σ) : (u-v).Semilinear σ :=
  fun y => (h y).sub (k y)

theorem smul [B.Linear S] (h : u.Semilinear σ) (r : S) : (r • u).Semilinear σ :=
  fun y => (h y).smul r

theorem cast (h : u.Semilinear σ) (e : i = j) : (u.cast e).Semilinear σ := h

variable [∀ z, Module T (C.stalk z)] {τ : S →+* T}

theorem compose {w : B.Map g C j} (k : w.Semilinear τ) (h : u.Semilinear σ) :
    (w.compose u).Semilinear (τ.comp σ) :=
  fun z => (k z).compose (h _)

theorem composeLeft {w : B.Map g C} (k : w.Semilinear τ) (h : u.Semilinear σ) :
    (w.composeLeft u).Semilinear (τ.comp σ) := k.compose h

theorem composeRight {w : B.Map g C j} {u : A.Map f B} (k : w.Semilinear τ)
    (h : u.Semilinear σ) :
    (w.composeRight u).Semilinear (τ.comp σ) := k.compose h

theorem comp {w : B.Map g C} {u : A.Map f B} (k : w.Semilinear τ) (h : u.Semilinear σ) :
    (w.comp u).Semilinear (τ.comp σ) := k.compose h

end Semilinear

/-- Stalkwise injective. -/
def Injective (u : A.Map f B i) : Prop := ∀ y, Function.Injective (u y)

/-- Stalkwise surjective. -/
def Surjective (u : A.Map f B i) : Prop := ∀ y, Function.Surjective (u y)

/-- Stalkwise bijective. -/
def Bijective (u : A.Map f B i) : Prop := ∀ y, Function.Bijective (u y)

theorem bijective_iff {u : A.Map f B i} : u.Bijective ↔ u.Injective ∧ u.Surjective :=
  forall_and

theorem Bijective.injective {u : A.Map f B i} (h : u.Bijective) : u.Injective :=
  (bijective_iff.mp h).1

theorem Bijective.surjective {u : A.Map f B i} (h : u.Bijective) : u.Surjective :=
  (bijective_iff.mp h).2

theorem realize_lift (u : A.Map f B i) {y} {t} (ht : B.Good y t) {a}
    (e : u y a = t y) :
    ∃ s, A.Good (f y) s ∧ s (f y) = a ∧ ∀ᶠ z in 𝓝 y, u z (s (f z)) = t z := by
  obtain ⟨s,hs,rfl⟩ := A.realize a
  exact ⟨_,hs,rfl,(u.good hs).eq ht e⟩

theorem good_iff (u : A.Hom D i) (h : u.Injective) {s} :
    D.Good x (fun z => u z (s z)) ↔ A.Good x s := by
  refine ⟨fun hs => ?_, fun hs => u.good hs⟩
  obtain ⟨t,ht,_,e⟩ := u.realize_lift hs rfl
  exact ht.congr (e.mono fun z hz => h z hz)

section
variable (u : A.Hom D i) (h : u.Bijective)

def inverse : D.Hom A (-i) where
  at_ x := (u x).inverse (h x)
  good' hs := (u.good_iff h.injective).mp (by simpa)

@[simp] theorem inverse_apply (z) : u.inverse h z = (u z).inverse (h z) := rfl

theorem bijective_inverse : (u.inverse h).Bijective :=
  fun z => (u z).bijective_inverse (h z)

end

abbrev inverse₀ (u : A.Hom D) (h : u.Bijective) : D.Hom A := u.inverse h

theorem Semilinear.inverse [∀ x, Module R (A.stalk x)] [∀ x, Module S (D.stalk x)]
    {u : A.Hom D i} {σ : R →+* S} {τ : S →+* R} (hu : u.Semilinear σ) (h : u.Bijective)
    (e : Function.RightInverse τ σ) :
    (u.inverse h).Semilinear τ :=
  fun z => (hu z).inverse (h z) e

theorem Linear.inverse [∀ x, Module R (A.stalk x)] [∀ x, Module R (D.stalk x)]
    {u : A.Hom D i} (hu : u.Linear R) (h : u.Bijective) :
    (u.inverse h).Linear R := Semilinear.inverse hu h fun _ => rfl

end Map

section Scale

variable (A R) [∀ x, Module R (A.stalk x)]

theorem id_linear : A.id.Linear R := fun _ _ _ => rfl

variable [A.Linear R]

theorem differential_linear : A.differential.Linear R :=
  fun x => (A.stalk x).differential_linear R

def scale (r : R) : A.Hom A where
  at_ x := (A.stalk x).scale R r
  good' h := h.smul r

@[simp] theorem scale_apply (r : R) (z) : A.scale R r z = (A.stalk z).scale R r := rfl

theorem scale_linear (r : R) : (A.scale R r).Linear R :=
  fun x => (A.stalk x).scale_linear R _

end Scale

section Transport
variable (A) {x' x'' : X}

/-- Transport along equality of points. -/
def move (e : x = x') : (A.stalk x).Hom (A.stalk x') := e ▸ (A.stalk x).id

@[simp] theorem move_rfl (x) : A.move (x:=x) rfl = (A.stalk x).id := rfl

@[simp] theorem move_move (e : x = x') (e' : x' = x'') (a) :
    A.move e' (A.move e a) = A.move (e.trans e') a := by subst x' x''; rfl

theorem move_bijective (e : x = x') : Function.Bijective (A.move e) := by
  subst x'
  exact Function.bijective_id

theorem move_linear (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] (e : x = x') :
    (A.move e).Linear R := by subst x'; exact fun _ _ => rfl

theorem move_apply (e : x = x') (s : ∀ x, A.stalk x) : A.move e (s x) = s x' := by
  subst x'; rfl

variable {A}

theorem Map.move (u : A.Map f B i) {y y'} (e : y = y') (a) :
    B.move e (u y a) = u y' (A.move (congrArg f e) a) := by subst y'; rfl

namespace Map
variable {f' : CMap Y X}

/-- Transport along equality of base maps. -/
def rebase (u : A.Map f B i) (e : f = f') : A.Map f' B i := e ▸ u

@[simp] theorem rebase_rfl (u : A.Map f B i) : u.rebase rfl = u := rfl

theorem rebase_apply (u : A.Map f B i) (e : f = f') (y a) :
    u.rebase e y a = u y (A.move (CMap.congr_point e.symm y) a) := by subst f'; rfl

theorem rebase_apply_family (u : A.Map f B i) (e : f = f') (y) (s : ∀ x, A.stalk x) :
    u.rebase e y (s (f' y)) = u y (s (f y)) := by subst f'; rfl

theorem ext_good {u v : A.Map f B i}
    (h : ∀ y s, A.Good (f y) s → u y (s (f y)) = v y (s (f y))) : u = v := by
  ext y a
  obtain ⟨s,hs,rfl⟩ := A.realize a
  exact h y s hs

theorem rebase_eq_iff (u : A.Map f B i) (v : A.Map f' B i) (e : f = f') :
    u.rebase e = v ↔ ∀ y (s : ∀ x, A.stalk x), u y (s (f y)) = v y (s (f' y)) := by
  subst f'
  rw [rebase_rfl]
  exact ⟨by rintro rfl; simp,fun h => ext_good fun y s _ => h y s⟩

end Map
end Transport

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
