module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ObjectProperty.SES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Decor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Simultaneous actions in an abelian category

Given a family of pairs of exact functors, the category of
objects with actions (an arrow for each pair).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

universe u v k l s

structure Spectator (C : Type u) [Category.{v} C] [Abelian C] where
  D : Type k
  [cat : Category.{l} D]
  [ab : Abelian D]
  L : C ⥤ D
  R : C ⥤ D
  [La : L.Additive]
  [Ra : R.Additive]
  [Ll : PreservesFiniteLimits L]
  [Rl : PreservesFiniteLimits R]
  [Lc : PreservesFiniteColimits L]
  [Rc : PreservesFiniteColimits R]

namespace Spectator
attribute [instance] cat ab La Ra Ll Rl Lc Rc
end Spectator

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type s}
  (T : ι → Spectator.{u,v,k,l} C)

structure Actor where
  val : C
  act (i : ι) : (T i).L.obj val ⟶ (T i).R.obj val

namespace Actor

variable {T}

def good (X Y : Actor T) : AddSubgroup (X.val ⟶ Y.val) where
  carrier := {f | ∀ i, (T i).L.map f ≫ Y.act i = X.act i ≫ (T i).R.map f}
  zero_mem' := fun _ => by simp
  add_mem' hf hg i := by rw [Functor.map_add, Preadditive.add_comp, hf, hg,
    Functor.map_add, Preadditive.comp_add]
  neg_mem' hf i := by simp [hf i]


instance : Category.{v} (Actor T) where
  Hom X Y := (good X Y)
  id _ := ⟨𝟙 _,fun _ => by simp⟩
  comp f g := ⟨f.val ≫ g.val, fun i => by
    rw [Functor.map_comp, Functor.map_comp, assoc, g.property i, ← assoc,
      f.property i, assoc]⟩
  id_comp _ := Subtype.ext (id_comp _)
  comp_id _ := Subtype.ext (comp_id _)
  assoc _ _ _ := Subtype.ext (assoc ..)

instance : Preadditive (Actor T) where
  homGroup X Y := inferInstanceAs (AddCommGroup (good X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

variable (T) in
abbrev drop : Actor T ⥤ C where
  obj := val
  map f := f.val

instance : (drop T).Faithful where map_injective e := Subtype.ext e
instance : (drop T).Additive where map_add := rfl

variable {X Y : Actor T}

@[reassoc]
lemma square (f : X ⟶ Y) (i) :
    (T i).L.map ((drop T).map f) ≫ Y.act i =
      X.act i ≫ (T i).R.map ((drop T).map f) :=
  f.prop i

def of (f : X.val ⟶ Y.val)
    (h : ∀ i, (T i).L.map f ≫ Y.act i = X.act i ≫ (T i).R.map f) :
    X ⟶ Y := ⟨f,h⟩


set_option backward.isDefEq.respectTransparency false
instance : (drop T).ReflectsIsomorphisms where
  reflects {X Y} f h := by
    refine ⟨of (inv ((drop T).map f)) (fun i => ?_), Subtype.ext (IsIso.hom_inv_id ((drop T).map f)),
      Subtype.ext (IsIso.inv_hom_id _)⟩
    rw [← cancel_epi ((T i).L.map ((drop T).map f)), square_assoc f i,
      Functor.map_inv, Functor.map_inv, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, comp_id]

variable (T) in
def observation (i) : drop T ⋙ (T i).L ⟶ drop T ⋙ (T i).R where
  app X := X.act i
  naturality _ _ f := square f i

section
variable {J : Type} [SmallCategory J] [FinCategory J] {F : J ⥤ Actor T}

def limitBack {s : Cone F} (h : IsLimit ((drop T).mapCone s)) : IsLimit s := by
  refine IsLimit.ofFaithful (drop T) h
    (fun r => of (h.lift ((drop T).mapCone r)) (fun i => ?_)) (fun _ => rfl)
  apply (isLimitOfPreserves (T i).R h).hom_ext
  intro j
  simp only [Functor.mapCone_π_app, assoc]
  erw [← Functor.map_comp, ← square (s.π.app j), ← Functor.map_comp_assoc, h.fac ((drop T).mapCone r) j]
  exact square (r.π.app j) i

instance : CreatesLimit F (drop T) := by
  refine createsLimitOfReflectsIso fun c h => ?_
  let x : Actor T :=
    { val := c.pt
      act i := (isLimitOfPreserves (T i).R h).map ((T i).L.mapCone c)
        (Functor.whiskerLeft F (observation T i)) }
  let y : Cone F :=
    { pt := x
      π :=
        { app j := of (c.π.app j) (fun i => (IsLimit.map_π ((T i).L.mapCone c)
            (isLimitOfPreserves (T i).R h) (Functor.whiskerLeft F (observation T i)) j).symm)
          naturality _ _ f := Subtype.ext (c.π.naturality f) } }
  exact ⟨⟨y,Iso.refl _⟩,limitBack h⟩

def colimitBack {s : Cocone F} (h : IsColimit ((drop T).mapCocone s)) : IsColimit s := by
  refine IsColimit.ofFaithful (drop T) h
    (fun r => of (h.desc ((drop T).mapCocone r)) (fun i => ?_)) (fun _ => rfl)
  apply (isColimitOfPreserves (T i).L h).hom_ext
  intro j
  simp only [Functor.mapCocone_ι_app]
  erw [square_assoc (s.ι.app j), ← Functor.map_comp, ← Functor.map_comp_assoc,
    h.fac ((drop T).mapCocone r) j]
  exact square (r.ι.app j) i

instance : CreatesColimit F (drop T) := by
  refine createsColimitOfReflectsIso fun c h => ?_
  let x : Actor T :=
    { val := c.pt
      act i := (isColimitOfPreserves (T i).L h).map ((T i).R.mapCocone c)
        (Functor.whiskerLeft F (observation T i)) }
  let y : Cocone F :=
    { pt := x
      ι :=
        { app j := of (c.ι.app j) (fun i => (isColimitOfPreserves (T i).L h).ι_map
            _ (Functor.whiskerLeft F (observation T i)) j)
          naturality _ _ f := Subtype.ext (c.ι.naturality f) } }
  exact ⟨⟨y,Iso.refl _⟩,colimitBack h⟩

end

instance : HasFiniteLimits (Actor T) :=
  ⟨fun _ _ _ => ⟨fun F => hasLimit_of_created F (drop T)⟩⟩

instance : HasFiniteColimits (Actor T) :=
  ⟨fun _ _ _ => ⟨fun F => hasColimit_of_created F (drop T)⟩⟩

instance : PreservesFiniteLimits (drop T) := ⟨fun _ _ _ => ⟨by intros; infer_instance⟩⟩
instance : PreservesFiniteColimits (drop T) := ⟨fun _ _ _ => ⟨by intros; infer_instance⟩⟩

lemma reflectComparison (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := by
  suffices IsIso ((drop T).map (Abelian.coimageImageComparison f)) from isIso_of_reflects_iso _ (drop T)
  rw [Arrow.isIso_iff_isIso_of_isIso
    (Abelian.PreservesCoimageImageComparison.iso (drop T) f).hom]
  infer_instance

instance : Abelian (Actor T) :=
  have := @reflectComparison _ _ _ _ T
  Abelian.ofCoimageImageComparisonIsIso

end Actor

namespace Spectator

variable (t : Spectator C)

abbrev Label (x : C) := t.L.obj x ⟶ t.R.obj x

variable {x y z : C}

def Keeps (x' : t.Label x) (y' : t.Label y) (f : x ⟶ y) : Prop :=
  t.L.map f ≫ y' = x' ≫ t.R.map f

lemma keeps_id (x' : t.Label x) : t.Keeps x' x' (𝟙 x) := by simp [Keeps]

lemma keeps_zero (x' : t.Label x) (y' : t.Label y) : t.Keeps x' y' 0 := by simp [Keeps]

variable {t} {x' : t.Label x} {y' : t.Label y} {z' : t.Label z}

@[reassoc]
lemma Keeps.eq {f} (h : t.Keeps x' y' f) :
    t.L.map f ≫ y' = x' ≫ t.R.map f := h

lemma Keeps.comp {f g} (h : t.Keeps x' y' f) (k : t.Keeps y' z' g) :
    t.Keeps x' z' (f ≫ g) := by
  rw [Keeps, t.L.map_comp, t.R.map_comp, assoc, k.eq, h.eq_assoc]

lemma Keeps.inv {f : x ≅ y} (h : t.Keeps x' y' f.hom) :
    t.Keeps y' x' f.inv := by
  rw [Keeps, ← cancel_epi (t.L.map f.hom), h.eq_assoc,
    ← t.L.map_comp_assoc, ← t.R.map_comp, Iso.hom_inv_id]
  simp


lemma Keeps.epi {f : x ⟶ y} [Epi f] (h : t.Keeps x' y' f) {g : y ⟶ z}
    (k : t.Keeps x' z' (f ≫ g)) : t.Keeps y' z' g := by
  rw [Keeps, ← cancel_epi (t.L.map f), h.eq_assoc, ← t.L.map_comp_assoc, k.eq,
    t.R.map_comp]

lemma Keeps.unique {u : t.Label y} {f : x ⟶ y} [Epi f] (h : t.Keeps x' y' f)
    (k : t.Keeps x' u f) : y' = u :=
  (cancel_epi _).mp (h.eq.trans k.eq.symm)

variable (t)

def transfer (y' : t.Label y) (e : x ≅ y) : t.Label x :=
  t.L.map e.hom ≫ y' ≫ t.R.map e.inv

lemma keeps_transfer (y' : t.Label y) (e : x ≅ y) :
    t.Keeps (t.transfer y' e) y' e.hom := by simp [Keeps,transfer]

variable {A : Type*} [Category* A] {p : A ⥤ C}
  (σ : p ⋙ t.L ⟶ p ⋙ t.R)

lemma keeps_σ {a b : A} (f : a ⟶ b) :
    t.Keeps (σ.app a) (σ.app b) (p.map f) :=
  σ.naturality f

def read (a : Decor p x) := t.transfer (σ.app a.on) a.view

lemma keeps_read (a : Decor p x) : t.Keeps (t.read σ a) (σ.app a.on) a.view.hom :=
  t.keeps_transfer ..


lemma read_fits {a : Decor p x} {b : Decor p y} {f : x ⟶ y} (h : a.Fits b f) :
    t.Keeps (t.read σ a) (t.read σ b) f := by
  obtain ⟨g,e⟩ := h
  rw [show f = (a.view.hom ≫ p.map g) ≫ b.view.inv by simp [← e]]
  exact ((t.keeps_read σ _).comp (t.keeps_σ σ g)).comp (t.keeps_read σ _).inv

open _root_.HomologicalComplex HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

abbrev ch : Spectator (CochainComplex C ℤ) where
  D := CochainComplex t.D ℤ
  L := cc t.L
  R := cc t.R

variable {X Y : CochainComplex C ℤ}

def H (a : t.ch.Label X) (n : ℤ) : t.Label (X.homology n) :=
  (X.mapHomologyIso t.L n).inv ≫ homologyMap a n ≫ (X.mapHomologyIso t.R n).hom

@[reassoc]
lemma H_inv (a : t.ch.Label X) (n : ℤ) :
    t.H a n ≫ (X.mapHomologyIso t.R n).inv =
      (X.mapHomologyIso t.L n).inv ≫ homologyMap a n := by simp [H]

set_option backward.isDefEq.respectTransparency false

variable {t} in
lemma Keeps.H {a : t.ch.Label X} {b : t.ch.Label Y} {f : X ⟶ Y}
    (h : t.ch.Keeps a b f) (n : ℤ) :
    t.Keeps (t.H a n) (t.H b n) (homologyMap f n) := by
  simp only [Keeps,Spectator.H,assoc,mapHomologyIso_inv_naturality_assoc,
    ← mapHomologyIso_hom_naturality,← homologyMap_comp_assoc]
  rw [h.eq]


lemma keeps_class {a : t.ch.Label X} {n : ℤ} (f : x ⟶ X.cycles n)
    (v : t.Label x) (h : t.Keeps v (a.f n) (f ≫ X.iCycles n)) :
    t.Keeps v (t.H a n) (f ≫ X.homologyπ n) := by
  rw [Keeps, ← cancel_mono (X.mapHomologyIso t.R n).inv]
  simp only [Functor.map_comp,assoc,H_inv,mapHomologyIso_inv_π,
    mapHomologyIso_inv_π_assoc,homologyπ_naturality]
  simp only [← assoc]
  congr 1
  rw [← cancel_mono (((cc t.R).obj X).iCycles n)]
  simpa only [assoc,cyclesMap_i,mapCyclesIso_inv_iCycles_assoc,mapCyclesIso_inv_iCycles,
    ← Functor.map_comp_assoc,← Functor.map_comp] using h.eq

variable [Abelian A] [p.Additive] [PreservesFiniteLimits p] [PreservesFiniteColimits p]

abbrev follow : cc p ⋙ t.ch.L ⟶ cc p ⋙ t.ch.R :=
  σ.mapHomologicalComplex _

lemma follow_H (L : CochainComplex A ℤ) (n : ℤ) :
    t.Keeps (σ.app (L.homology n)) (t.H ((t.follow σ).app L) n)
      (L.mapHomologyIso p n).inv := by
  refine (t.keeps_σ σ (L.homologyπ n)).epi ?_
  rw [mapHomologyIso_inv_π]
  refine t.keeps_class _ _ ?_
  rw [mapCyclesIso_inv_iCycles]
  exact t.keeps_σ σ _


lemma H_read (a : Decor (cc p) X) (n) :
    t.read σ (a.homology n) =
      t.H (t.ch.read (t.follow σ) a) n := by
  refine (t.keeps_read σ (a.homology n)).inv.unique ?_
  have k := (t.ch.keeps_read (t.follow σ) a).inv
  exact (t.follow_H σ _ _).comp (k.H _)

end Spectator

namespace Actor
variable {T}

open _root_.HomologicalComplex HomologicalComplex

variable {X Y : CochainComplex C ℤ}

def enact (a : ∀ i, (T i).ch.Label X) : CochainComplex (Actor T) ℤ where
  X n := ⟨X.X n, fun i => (a i).f n⟩
  d n m := of (X.d n m) (fun i => ((a i).comm n m).symm)
  shape n m h := Subtype.ext (X.shape n m h)
  d_comp_d' _ _ _ _ _ := Subtype.ext (X.d_comp_d ..)

variable (T) in
abbrev spot (i) := (T i).follow (observation T i)

variable {a : ∀ i, (T i).ch.Label X}

lemma spot_enact (i) :
    ((spot T i).app (enact a) : (T i).ch.Label X) = a i := rfl

def lift {Z Z' : CochainComplex (Actor T) ℤ}
    (f : (cc (drop T)).obj Z ⟶ (cc (drop T)).obj Z')
    (h : ∀ i, (T i).ch.Keeps ((spot T i).app Z) ((spot T i).app Z') f) :
    Z ⟶ Z' where
  f n := of (f.f n) (fun i => congr_hom (h i).eq n)
  comm' n m _ := Subtype.ext (f.comm n m)

end Actor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
