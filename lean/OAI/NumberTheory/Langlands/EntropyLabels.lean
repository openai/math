module

public import Mathlib.Logic.Equiv.Prod

/-!
# Labels for entropy geometry

At a fixed scale, a kit of (nonempty) labels and allowed maps. A label
has a concrete set of values. In the finite interpretation these are
finite alphabets with arbitrary maps. In limit constructions the values
can be ultraproducts and the allowed maps internal functions. Rates are
not assumed here.

Allowed maps include constants; therefore morphisms are detected on points.
Label products have the ordinary product set as carrier, with the universal
property for allowed maps. Inverses of bijective allowed maps are allowed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/--
Structures for the labels on a given carrier `A`, and a cartesian calculus of
allowed maps. We use `Type` for carriers throughout. Structure data live in
`Type 1`, so can include families of finite approximating types.
-/
structure LabelKit where
  Str : Type → Type 1
  rawUnit : Str Unit
  rawProd : {A B : Type} → Str A → Str B → Str (A × B)
  test : {A B : Type} → Str A → Str B → (A → B) → Prop
  nonempty : {A : Type} → Str A → Nonempty A
  test_id : {A : Type} → (a : Str A) → test a a id
  test_comp :
    {A B C : Type} → {a : Str A} → {b : Str B} → {c : Str C} →
      {g : B → C} → {f : A → B} → test b c g → test a b f → test a c (g ∘ f)
  test_const :
    {A B : Type} → (a : Str A) → (b : Str B) → (y : B) → test a b (fun _ => y)
  test_fst :
    {A B : Type} → (a : Str A) → (b : Str B) → test (rawProd a b) a Prod.fst
  test_snd :
    {A B : Type} → (a : Str A) → (b : Str B) → test (rawProd a b) b Prod.snd
  test_pair :
    {A B C : Type} → {a : Str A} → {b : Str B} → {c : Str C} →
      {f : A → B} → {g : A → C} →
      test a b f → test a c g → test a (rawProd b c) (fun x => (f x, g x))
  test_symm :
    {A B : Type} → {a : Str A} → {b : Str B} →
      (e : A ≃ B) → test a b e → test b a e.symm

/-- A label is a carrier and a label structure on that carrier. -/
structure Lab (K : LabelKit) where
  carrier : Type
  str : K.Str carrier

variable {K : LabelKit}

instance : CoeSort (Lab K) Type := ⟨Lab.carrier⟩
attribute [coe] Lab.carrier

instance (A : Lab K) : Nonempty A := K.nonempty A.str

/-- Singleton label. -/
abbrev LabelKit.unit (K : LabelKit) : Lab K := ⟨Unit, K.rawUnit⟩

namespace Lab

/-- Pair label, with the ordinary pair carrier. -/
@[instance_reducible] def prod (A B : Lab K) : Lab K := ⟨A × B, K.rawProd A.str B.str⟩

/-- Allowed functions. -/
def IsMap (A B : Lab K) (f : A → B) : Prop := K.test A.str B.str f

/-- Allowed map with specified source and target. -/
structure Map (A B : Lab K) where
  toFun : A → B
  isMap' : A.IsMap B toFun

/-- Allowed bijection. Inverses are then allowed as well. -/
structure Gate (A B : Lab K) where
  toEquiv : A ≃ B
  isMap' : A.IsMap B toEquiv

variable {A B C D E : Lab K}

namespace IsMap

lemma id (A : Lab K) : IsMap A A id := K.test_id ..

lemma comp {g : B → C} {f : A → B} (hg : IsMap B C g) (hf : IsMap A B f) :
    IsMap A C (fun x => g (f x)) := K.test_comp hg hf

lemma const (A B : Lab K) (y : B) : IsMap A B (fun _ => y) := K.test_const ..

lemma fst (A B : Lab K) : IsMap (A.prod B) A Prod.fst := K.test_fst ..

lemma snd (A B : Lab K) : IsMap (A.prod B) B Prod.snd := K.test_snd ..

lemma pair {f : A → B} {g : A → C} (hf : IsMap A B f) (hg : IsMap A C g) :
    IsMap A (B.prod C) (fun x => (f x, g x)) := K.test_pair hf hg

lemma fst_comp {f : A → B.prod C} (hf : IsMap A (B.prod C) f) :
    IsMap A B (fun x => (f x).1) := (fst B C).comp hf

lemma snd_comp {f : A → B.prod C} (hf : IsMap A (B.prod C) f) :
    IsMap A C (fun x => (f x).2) := (snd B C).comp hf

lemma prod {f : A → C} {g : B → D} (hf : IsMap A C f) (hg : IsMap B D g) :
    IsMap (A.prod B) (C.prod D) (fun x => (f x.1, g x.2)) :=
  (hf.comp (fst A B)).pair (hg.comp (snd A B))

lemma symm {e : A ≃ B} (he : IsMap A B e) : IsMap B A e.symm := K.test_symm e he

end IsMap

namespace Map

instance : CoeFun (Map A B) (fun _ => A → B) := ⟨Map.toFun⟩
attribute [coe] Map.toFun

lemma isMap (f : Map A B) : IsMap A B f := f.isMap'

@[ext]
lemma ext {f g : Map A B} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g
  congr
  exact funext h

/-- Identity. -/
def id (A : Lab K) : Map A A := ⟨_, .id A⟩

/-- Composition. -/
def comp (g : Map B C) (f : Map A B) : Map A C := ⟨_, g.isMap.comp f.isMap⟩

/-- Constant. -/
def const (A B : Lab K) (y : B) : Map A B := ⟨_, .const A B y⟩

/-- Left projection. -/
def fst (A B : Lab K) : Map (A.prod B) A := ⟨_, .fst A B⟩

/-- Right projection. -/
def snd (A B : Lab K) : Map (A.prod B) B := ⟨_, .snd A B⟩

/-- Pairing with common input. -/
def pair (f : Map A B) (g : Map A C) : Map A (B.prod C) := ⟨_, f.isMap.pair g.isMap⟩

/-- Product, acting on each coordinate separately. -/
def prod (f : Map A C) (g : Map B D) : Map (A.prod B) (C.prod D) := ⟨_, f.isMap.prod g.isMap⟩

@[simp] lemma mk_apply (f : A → B) (h : IsMap A B f) (x : A) : (mk f h) x = f x := rfl

@[simp] lemma id_apply (A : Lab K) (x : A) : id A x = x := rfl

@[simp] lemma comp_apply (g : Map B C) (f : Map A B) (x : A) :
    g.comp f x = g (f x) := rfl

@[simp] lemma const_apply (A B : Lab K) (y : B) (x : A) : const A B y x = y := rfl

@[simp] lemma fst_apply (A B : Lab K) (x : A.prod B) : fst A B x = x.1 := rfl

@[simp] lemma snd_apply (A B : Lab K) (x : A.prod B) : snd A B x = x.2 := rfl

@[simp] lemma pair_apply (f : Map A B) (g : Map A C) (x : A) :
    f.pair g x = (f x, g x) := rfl

@[simp] lemma prod_apply (f : Map A C) (g : Map B D) (x : A.prod B) :
    f.prod g x = (f x.1, g x.2) := rfl

end Map

namespace Gate

-- Define the coercion with a named projection-like function.
def toFun (g : Gate A B) : A → B := g.toEquiv

instance : CoeFun (Gate A B) (fun _ => A → B) := ⟨Gate.toFun⟩
attribute [coe] Gate.toFun

lemma isMap (g : Gate A B) : IsMap A B g := g.isMap'

/-- Underlying map. -/
def toMap (g : Gate A B) : Map A B := ⟨g, g.isMap⟩

lemma injective (g : Gate A B) : Function.Injective g := g.toEquiv.injective
lemma surjective (g : Gate A B) : Function.Surjective g := g.toEquiv.surjective

@[ext]
lemma ext {f g : Gate A B} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g
  congr
  exact Equiv.ext h

/-- Identity gate. -/
def refl (A : Lab K) : Gate A A := ⟨Equiv.refl A, .id A⟩

/-- Inverse gate. -/
def symm (g : Gate A B) : Gate B A := ⟨g.toEquiv.symm, g.isMap'.symm⟩

/-- Composite of two gates in diagrammatic order. -/
def trans (f : Gate A B) (g : Gate B C) : Gate A C :=
  ⟨f.toEquiv.trans g.toEquiv, g.isMap.comp f.isMap⟩

/-- Product of gates. -/
def prod (f : Gate A C) (g : Gate B D) : Gate (A.prod B) (C.prod D) :=
  ⟨Equiv.prodCongr f.toEquiv g.toEquiv, f.isMap.prod g.isMap⟩

@[simp]
lemma mk_apply (e : A ≃ B) (h : IsMap A B e) (x : A) : mk e h x = e x := rfl

@[simp] lemma toEquiv_apply (g : Gate A B) (x : A) : g.toEquiv x = g x := rfl

@[simp] lemma toMap_apply (g : Gate A B) (x : A) : g.toMap x = g x := rfl

@[simp] lemma refl_apply (A : Lab K) (x : A) : refl A x = x := rfl

@[simp] lemma trans_apply (f : Gate A B) (g : Gate B C) (x : A) :
    f.trans g x = g (f x) := rfl

@[simp] lemma symm_apply_apply (g : Gate A B) (x : A) :
    g.symm (g x) = x := g.toEquiv.symm_apply_apply x

@[simp] lemma apply_symm_apply (g : Gate A B) (y : B) :
    g (g.symm y) = y := g.toEquiv.apply_symm_apply y

@[simp] lemma symm_symm (g : Gate A B) : g.symm.symm = g := rfl
@[simp] lemma refl_symm (A : Lab K) : (refl A).symm = refl A := rfl

@[simp] lemma trans_symm (f : Gate A B) (g : Gate B C) :
    (f.trans g).symm = g.symm.trans f.symm := rfl

@[simp] lemma prod_apply (f : Gate A C) (g : Gate B D) (x : A.prod B) :
    f.prod g x = (f x.1, g x.2) := rfl

@[simp] lemma prod_symm (f : Gate A C) (g : Gate B D) :
    (f.prod g).symm = f.symm.prod g.symm := rfl

/-- Swap the pair coordinates. -/
def swap (A B : Lab K) : Gate (A.prod B) (B.prod A) :=
  ⟨Equiv.prodComm A B, (IsMap.snd A B).pair (.fst A B)⟩

/-- Rebracket coordinates. -/
def assoc (A B C : Lab K) : Gate ((A.prod B).prod C) (A.prod (B.prod C)) :=
  ⟨Equiv.prodAssoc A B C, (IsMap.fst (A.prod B) C).fst_comp.pair
    ((IsMap.fst (A.prod B) C).snd_comp.pair (.snd ..))⟩

/-- Drop right unit. -/
def prodUnit (A : Lab K) : Gate (A.prod K.unit) A :=
  ⟨Equiv.prodPUnit A, .fst ..⟩

/-- Drop left unit. -/
def unitProd (A : Lab K) : Gate (K.unit.prod A) A :=
  (swap ..).trans (prodUnit A)

@[simp] lemma swap_apply (A B : Lab K) (x : A.prod B) :
    swap A B x = (x.2, x.1) := rfl

@[simp] lemma swap_symm (A B : Lab K) : (swap A B).symm = swap B A := rfl

@[simp] lemma assoc_apply (A B C : Lab K) (x : (A.prod B).prod C) :
    assoc A B C x = (x.1.1, x.1.2, x.2) := rfl

@[simp] lemma assoc_symm_apply (A B C : Lab K) (x : A.prod (B.prod C)) :
    (assoc A B C).symm x = ((x.1, x.2.1), x.2.2) := rfl

@[simp] lemma prodUnit_apply (A : Lab K) (x : A.prod K.unit) : prodUnit A x = x.1 := rfl

@[simp] lemma prodUnit_symm_apply (A : Lab K) (x : A) :
    (prodUnit A).symm x = (x, ()) := rfl

@[simp] lemma unitProd_apply (A : Lab K) (x : K.unit.prod A) : unitProd A x = x.2 := rfl

@[simp] lemma unitProd_symm_apply (A : Lab K) (x : A) :
    (unitProd A).symm x = ((), x) := rfl

end Gate

end Lab

/-- Essential smallness, in the form of a small family hitting all labels up to gates. -/
def LabelKit.HasReps (K : LabelKit) : Prop :=
  ∃ (ι : Type) (l : ι → Lab K), ∀ A : Lab K, ∃ i, Nonempty (A.Gate (l i))

end OAI.NumberTheory.Langlands
