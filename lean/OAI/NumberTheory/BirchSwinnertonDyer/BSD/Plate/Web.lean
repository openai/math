module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.HomTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.System
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Webs: transport and Galois on sets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Plate

/-- Web: system of sets over the complex points of an affine base;
transport satisfies path laws. Galois action has no axioms here.
Using paths (not classes) as primitive gives strictly associative base change. -/
structure Web (R : Type) [CommRing R] where
  F : (R →+* ℂ) → Type
  tr {b b'} : Path b b' → F b ≃ F b'
  tr_refl {b} (x : F b) : tr (.refl b) x = x
  tr_trans {b b' b''} (p : Path b b') (q : Path b' b'') (x) :
    tr (p.trans q) x = tr q (tr p x)
  tr_homotopic {b b'} {p q : Path b b'} (h : p.Homotopic q) (x) :
    tr p x = tr q x
  gal : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ : Ω →+* ℂ),
    F (σ.comp r) ≃ F (τ.comp r)

namespace Web

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Web R} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
variable {b b' : R →+* ℂ}

attribute [simp] tr_refl

def sys (X : Web R) : PathSys X.F :=
  PathSys.ofPath (fun p => X.tr p) X.tr_refl X.tr_trans (fun _ _ => X.tr_homotopic)

lemma sys_mk (X : Web R) (p : Path b b') (x) :
    X.sys.along (.mk p) x = X.tr p x := rfl

lemma tr_symm (X : Web R) (p : Path b b') :
    X.tr p.symm = (X.tr p).symm :=
  Equiv.ext fun x => (X.tr p).injective <| (X.sys.along_along_symm (.mk p) x).trans
    ((X.tr p).apply_symm_apply _).symm

section
variable {F : (R →+* ℂ) → Type} (t : PathSys F)
  (g : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ : Ω →+* ℂ),
    F (σ.comp r) ≃ F (τ.comp r))

def ofSys : Web R where
  F := F
  tr p := t.equiv (.mk p)
  tr_refl := t.along_refl
  tr_trans p q := t.along_trans (.mk p) (.mk q)
  tr_homotopic h _ := by rw [Path.Homotopic.Quotient.eq.mpr h]
  gal := g

lemma sys_ofSys : (ofSys t g).sys = t := by
  apply PathSys.ext; intro b b' p x
  induction p using Path.Homotopic.Quotient.ind; rfl
end

structure Hom (X Y : Web R) where
  app (b : _) : X.F b → Y.F b
  tr {b b' : _} (p : Path b b') (x : X.F b) :
    app _ (X.tr p x) = Y.tr p (app _ x)
  gal {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ : Ω →+* ℂ) (x : X.F (σ.comp r)) :
    app _ (X.gal r σ τ x) = Y.gal r σ τ (app _ x)

instance : Category (Web R) where
  Hom := Hom
  id _ := ⟨fun _ x => x, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  comp f g :=
    { app := fun b x => g.app b (f.app b x)
      tr := by intros; rw [f.tr,g.tr]
      gal := by intros; rw [f.gal,g.gal] }

@[ext] lemma hom_ext {f g : X ⟶ Y} (h : ∀ b x, f.app b x = g.app b x) : f = g := by
  cases f; cases g; congr; exact funext fun b => funext (h b)

@[simp] lemma id_app (X : Web R) (b : R →+* ℂ) (x) : (𝟙 X : X ⟶ X).app b x = x := rfl
@[simp] lemma comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (b : R →+* ℂ) (x) :
    (f ≫ g).app b x = g.app b (f.app b x) := rfl

lemma Hom.maps (f : X ⟶ Y) : X.sys.Maps Y.sys f.app := by
  intro _ _ p
  induction p using Path.Homotopic.Quotient.ind; exact f.tr _

lemma hom_inv_app (e : X ≅ Y) (b : R →+* ℂ) (x) :
    e.inv.app b (e.hom.app b x) = x := by rw [← comp_app,e.hom_inv_id,id_app]

def isoApp (e : X ≅ Y) (b : R →+* ℂ) : X.F b ≃ Y.F b :=
  ⟨e.hom.app b, e.inv.app b, hom_inv_app e b, hom_inv_app e.symm b⟩

lemma iso_bijective (e : X ≅ Y) (b : R →+* ℂ) : Bijective (e.hom.app b) :=
  (isoApp e b).bijective

/-- Lift through a fiberwise-injective map given a pointwise lift. -/
def lift (f : Y ⟶ Z) (hf : ∀ b, Injective (f.app b)) (g : X ⟶ Z)
    (a : ∀ b, X.F b → Y.F b) (h : ∀ b x, f.app b (a b x) = g.app b x) :
    X ⟶ Y where
  app := a
  tr := by intros; apply hf; rw [h,f.tr,h,g.tr]
  gal := by intros; apply hf; rw [h,f.gal,h,g.gal]

lemma exists_lift (f : Y ⟶ Z) (hf : ∀ b, Injective (f.app b)) (g : X ⟶ Z)
    (h : ∀ b x, g.app b x ∈ Set.range (f.app b)) :
    ∃ u : X ⟶ Y, u ≫ f = g := by
  choose a ha using h
  exact ⟨lift f hf g a ha, hom_ext ha⟩

lemma Hom.isIso_iff (f : X ⟶ Y) : IsIso f ↔ ∀ b, Bijective (f.app b) := by
  constructor
  · intro; exact iso_bijective (asIso f)
  · intro h
    obtain ⟨u,hu⟩ := exists_lift f (fun b => (h b).1) (𝟙 Y)
      (fun b x => (h b).2 x)
    refine ⟨u, hom_ext (fun b x => (h b).1 ?_), hu⟩
    rw [← comp_app, ← comp_app, Category.assoc, hu, Category.comp_id, Category.id_comp]

def Hom.iso (f : X ⟶ Y) (hf : ∀ b, Bijective (f.app b)) : X ≅ Y :=
  have := f.isIso_iff.mpr hf
  asIso f

/-! ### Point equalities -/

def cast (X : Web R) (h : b = b') : X.F b ≃ X.F b' := Equiv.cast (congrArg X.F h)

@[simp] lemma cast_refl (X : Web R) (x : X.F b) : X.cast rfl x = x := rfl

@[simp] lemma cast_cast (X : Web R) {c : R →+* ℂ} (h : b = b') (h' : b' = c)
    (x : X.F b) : X.cast h' (X.cast h x) = X.cast (h.trans h') x := by subst_vars; rfl

lemma cast_eq_iff (X : Web R) (h : b = b') (x : X.F b) (y : X.F b') :
    X.cast h x = y ↔ x = X.cast h.symm y := by subst_vars; rfl

lemma tr_cast (X : Web R) (p : Path b b') {c c' : R →+* ℂ}
    (h : c = b) (h' : c' = b') (x : X.F c) :
    X.tr (p.cast h h') x = X.cast h'.symm (X.tr p (X.cast h x)) := by subst_vars; rfl

lemma Hom.cast (f : X ⟶ Y) (h : b = b') (x : X.F b) :
    f.app _ (X.cast h x) = Y.cast h (f.app _ x) := by subst_vars; rfl

/-! ### Base change -/

@[instance_reducible] def bcPath (i : R →+* S) {c c' : S →+* ℂ} (p : Path c c') :
    Path (c.comp i) (c'.comp i) where
  toFun t := (p t).comp i
  continuous_toFun := (webMap i).continuous.comp p.continuous
  source' := congrArg (webMap i) p.source
  target' := congrArg (webMap i) p.target

lemma bcPath_trans (i : R →+* S) {c c' c'' : S →+* ℂ} (p : Path c c') (q : Path c' c'') :
    bcPath i (p.trans q) = (bcPath i p).trans (bcPath i q) :=
  p.map_trans q (webMap i).continuous

@[instance_reducible] def bc (X : Web R) (i : R →+* S) : Web S where
  F b := X.F (b.comp i)
  tr p := X.tr (bcPath i p)
  tr_refl := X.tr_refl
  tr_trans p q x := by rw [bcPath_trans,X.tr_trans]
  tr_homotopic h := X.tr_homotopic (h.map (webMap i))
  gal r σ τ := X.gal (r.comp i) σ τ

lemma bc_id (X : Web R) : X.bc (.id R) = X := rfl

lemma bc_bc (X : Web R) (i : R →+* S) (j : S →+* T) :
    (X.bc i).bc j = X.bc (j.comp i) := rfl

lemma bc_cast (X : Web R) (i : R →+* S) {c c' : S →+* ℂ} (h : c = c') (x) :
    (X.bc i).cast h x = X.cast (congrArg (·.comp i) h) x := by subst c'; rfl

def Hom.bc (f : X ⟶ Y) (i : R →+* S) : X.bc i ⟶ Y.bc i where
  app b := f.app (b.comp i)
  tr _ := f.tr _
  gal r σ τ := f.gal (r.comp i) σ τ

def bcFunctor (i : R →+* S) : Web R ⥤ Web S where
  obj X := X.bc i
  map f := f.bc i

def bcIso (e : X ≅ Y) (i : R →+* S) : X.bc i ≅ Y.bc i := (bcFunctor i).mapIso e

def castBC (X : Web R) {i i' : R →+* S} (h : i = i') : X.bc i ⟶ X.bc i' where
  app c := X.cast (congrArg c.comp h)
  tr := by subst i'; intros; rfl
  gal := by subst i'; intros; rfl

lemma bc_tr (X : Web R) (i : R →+* S) {c c' : S →+* ℂ} (p : Path c c') :
    (X.bc i).tr p = X.tr (bcPath i p) := rfl

lemma bc_gal (X : Web R) (i : R →+* S) (r : S →+* Ω) (σ τ : Ω →+* ℂ) :
    (X.bc i).gal r σ τ = X.gal (r.comp i) σ τ := rfl

/-! ### Constants and sections -/

@[instance_reducible] def const (R : Type) [CommRing R] (A : Type) : Web R where
  F _ := A
  tr _ := .refl _
  tr_refl _ := rfl
  tr_trans _ _ _ := rfl
  tr_homotopic _ _ := rfl
  gal _ _ _ := .refl _

def constMap (R : Type) [CommRing R] {A B : Type} (f : A → B) :
    const R A ⟶ const R B :=
  ⟨fun _ => f, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

@[ext] structure Section (X : Web R) where
  app (b : _) : X.F b
  tr {b b' : _} (p : Path b b') : X.tr p (app _) = app _
  gal {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ : Ω →+* ℂ) :
    X.gal r σ τ (app _) = app _

lemma Section.cast (s : X.Section) (h : b = b') :
    X.cast h (s.app b) = s.app b' := by subst_vars; rfl

def Section.map (s : X.Section) (f : X ⟶ Y) : Y.Section where
  app b := f.app b (s.app b)
  tr := by intros; rw [← f.tr,s.tr]
  gal := by intros; rw [← f.gal,s.gal]

def Section.bc (s : X.Section) (i : R →+* S) : (X.bc i).Section :=
  ⟨fun c => s.app (c.comp i), fun p => s.tr (bcPath i p), fun r => s.gal (r.comp i)⟩

def Hom.sec {A : Type} (f : const R A ⟶ X) (a : A) : X.Section :=
  ⟨fun b => f.app b a, fun p => (f.tr p a).symm, fun r σ τ => (f.gal r σ τ a).symm⟩

def constDesc {A : Type} (f : A → X.Section) : const R A ⟶ X where
  app b a := (f a).app b
  tr p a := ((f a).tr p).symm
  gal r σ τ a := ((f a).gal r σ τ).symm

/-- Value of a section over a base change. -/
def Section.value {i : R →+* S} (s : (X.bc i).Section) (c : S →+* ℂ) (h : c.comp i = b) :
    X.F b := X.cast h (s.app c)

/-- Section over a further base change. -/
def Section.pull {i : R →+* S} {j : R →+* T} (s : (X.bc i).Section)
    (k : S →+* T) (hk : k.comp i = j) : (X.bc j).Section :=
  (s.bc k).map (X.castBC hk)

lemma Section.value_congr {i : R →+* S} (s : (X.bc i).Section)
    {c c' : S →+* ℂ} (hc : c.comp i = b) (hc' : c'.comp i = b) (h : c = c') :
    s.value c hc = s.value c' hc' := by subst c'; rfl

lemma Section.pull_value {i : R →+* S} {j : R →+* T} (s : (X.bc i).Section)
    (k : S →+* T) (hk : k.comp i = j)
    (d : T →+* ℂ) (h : d.comp j = b) :
    (s.pull k hk).value d h = s.value (d.comp k) ((congrArg d.comp hk).trans h) := by
  subst j; rfl

lemma Section.map_value {i : R →+* S} (s : (X.bc i).Section) (f : X ⟶ Y)
    (c : S →+* ℂ) (h : c.comp i = b) :
    (s.map (f.bc i)).value c h = f.app _ (s.value c h) := by subst b; rfl

/-! ### Products -/

@[instance_reducible] def prod (X Y : Web R) : Web R where
  F b := X.F b × Y.F b
  tr p := .prodCongr (X.tr p) (Y.tr p)
  tr_refl _ := Prod.ext (X.tr_refl _) (Y.tr_refl _)
  tr_trans p q _ := Prod.ext (X.tr_trans p q _) (Y.tr_trans p q _)
  tr_homotopic h _ := Prod.ext (X.tr_homotopic h _) (Y.tr_homotopic h _)
  gal r σ τ := .prodCongr (X.gal r σ τ) (Y.gal r σ τ)

def fst (X Y : Web R) : prod X Y ⟶ X :=
  ⟨fun _ x => x.1, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

def snd (X Y : Web R) : prod X Y ⟶ Y :=
  ⟨fun _ x => x.2, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

def prodLift (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ prod X Y where
  app b z := (f.app b z,g.app b z)
  tr p z := Prod.ext (f.tr p z) (g.tr p z)
  gal r σ τ z := Prod.ext (f.gal r σ τ z) (g.gal r σ τ z)

variable {I : Type}

@[instance_reducible] def pi (W : I → Web R) : Web R where
  F b := ∀ i, (W i).F b
  tr p := .piCongrRight fun i => (W i).tr p
  tr_refl x := funext fun i => (W i).tr_refl (x i)
  tr_trans p q x := funext fun i => (W i).tr_trans p q (x i)
  tr_homotopic h x := funext fun i => (W i).tr_homotopic h (x i)
  gal r σ τ := .piCongrRight fun i => (W i).gal r σ τ

def piπ (W : I → Web R) (i : I) : pi W ⟶ W i :=
  ⟨fun _ x => x i, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

def piLift {W : I → Web R} (f : ∀ i, X ⟶ W i) : X ⟶ pi W where
  app b x i := (f i).app b x
  tr p x := funext fun i => (f i).tr p x
  gal r σ τ x := funext fun i => (f i).gal r σ τ x

/-! ### Subwebs -/

structure Stable (X : Web R) (P : ∀ b, X.F b → Prop) : Prop where
  tr {b b' : _} (p : Path b b') (x : X.F b) : P _ x ↔ P _ (X.tr p x)
  gal {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ : Ω →+* ℂ) (x : X.F (σ.comp r)) :
    P _ x ↔ P _ (X.gal r σ τ x)

variable {P : ∀ b, X.F b → Prop}

@[instance_reducible] def sub (h : X.Stable P) : Web R where
  F b := {x : X.F b // P b x}
  tr p := (X.tr p).subtypeEquiv (h.tr p)
  tr_refl x := Subtype.ext (X.tr_refl x.1)
  tr_trans p q x := Subtype.ext (X.tr_trans p q x.1)
  tr_homotopic hp x := Subtype.ext (X.tr_homotopic hp x.1)
  gal r σ τ := (X.gal r σ τ).subtypeEquiv (h.gal r σ τ)

def subι (h : X.Stable P) : sub h ⟶ X :=
  ⟨fun _ x => x.1, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

def subLift (h : X.Stable P) (f : Y ⟶ X) (hf : ∀ b y, P b (f.app b y)) :
    Y ⟶ sub h where
  app b y := ⟨f.app b y,hf b y⟩
  tr p y := Subtype.ext (f.tr p y)
  gal r σ τ y := Subtype.ext (f.gal r σ τ y)

private lemma mem_range_iff {A B A' B' : Type} {f : A → B} {g : A' → B'}
    (i : A ≃ A') (j : B ≃ B') (h : ∀ x, g (i x) = j (f x)) (y : B) :
    y ∈ Set.range f ↔ j y ∈ Set.range g := by
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨_,h x⟩
  · rintro ⟨x',hx⟩
    obtain ⟨x,rfl⟩ := i.surjective x'
    exact ⟨x,j.injective ((h x).symm.trans hx)⟩

lemma Hom.stable_range (f : X ⟶ Y) :
    Y.Stable fun b y => y ∈ Set.range (f.app b) where
  tr p := mem_range_iff (X.tr p) (Y.tr p) (f.tr p)
  gal r σ τ := mem_range_iff (X.gal r σ τ) (Y.gal r σ τ) (f.gal r σ τ)

lemma Stable.comap (h : X.Stable P) (f : Y ⟶ X) :
    Y.Stable fun b y => P b (f.app b y) where
  tr p y := by rw [f.tr]; exact h.tr p _
  gal r σ τ y := by rw [f.gal]; exact h.gal r σ τ _

end Web
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
