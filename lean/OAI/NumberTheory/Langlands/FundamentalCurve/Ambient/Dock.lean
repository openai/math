module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.SceneCart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens.LensRoof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesView

/-!
Bridge for site-wise calculations between two (or more) ambient realizations.
Consider the union of tests from all banks as tests over the common field.
Allow all ambient arrows. The projection to affines comes from
the universal arrows of the realizations into affines.
Via cartesian realization and re-tagging, each inclusion is a dense view.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]

/-- A presentation with its affine embedding aligned to F. -/
structure Bank (F : Aff l ⥤ C) where
  k : Type
  [field : Field k]
  D : Display k
  [site : IsSite D]
  S : Scene D C
  e : Retag k l
  iso : S.aff ≅ e.functor ⋙ F

attribute [instance] Bank.field Bank.site

variable {F : Aff l ⥤ C}

structure Seal (F : Aff l ⥤ C) (P : Aff l) where
  obj : C
  go : obj ⟶ F.obj P
  bij {Q} : Bijective (fun f : P ⟶ Q => go ≫ F.map f)

namespace Seal

variable {P Q R : Aff l} {A : Seal F P} {B : Seal F Q} {D : Seal F R}

def read (f : A.obj ⟶ B.obj) : P ⟶ Q :=
  (A.bij.2 (f ≫ B.go)).choose

lemma natural (f : A.obj ⟶ B.obj) : f ≫ B.go = A.go ≫ F.map (read f) :=
  (A.bij.2 _).choose_spec.symm

lemma eq {f : A.obj ⟶ B.obj} {p : P ⟶ Q} (h : f ≫ B.go = A.go ≫ F.map p) :
    read f = p :=
  A.bij.1 ((natural f).symm.trans h)

lemma id (A : Seal F P) : read (𝟙 A.obj) = 𝟙 _ := eq (by simp)

lemma comp (f : A.obj ⟶ B.obj) (g : B.obj ⟶ D.obj) : read (f ≫ g) = read f ≫ read g :=
  eq (by rw [Category.assoc,natural g,← Category.assoc,natural f,F.map_comp,Category.assoc])

end Seal

namespace Bank

variable (b : Bank F) {P Q : Aff b.k} {X Y : b.D.Test}

/-- The affine comparison as a family. -/
def a (P) : b.S.aff.obj P ≅ F.obj (b.e.obj P) :=
  b.iso.app P

lemma nat (f : P ⟶ Q) :
    b.S.aff.map f ≫ (b.a Q).hom = (b.a P).hom ≫ F.map (b.e.map f) :=
  b.iso.hom.naturality f

lemma push (f : X.base ⟶ Q) :
    (b.S.port X ≫ (b.a X.base).hom) ≫ F.map (b.e.map f) = b.S.emit f ≫ (b.a Q).hom := by
  rw [Category.assoc,← b.nat,← Category.assoc,b.S.port_emit]

abbrev stamp (X : b.D.Test) : Seal F (b.e.obj X.base) where
  obj := b.S.obj X
  go := b.S.port X ≫ (b.a X.base).hom
  bij {Q} := by
    obtain ⟨Q,rfl⟩ := b.e.obj_bijective.2 Q
    apply (Bijective.of_comp_iff _ b.e.map_bijective).mp
    change Bijective fun f : X.base ⟶ Q => _ ≫ F.map (b.e.map f)
    simp only [b.push]
    exact (b.a Q).homToEquiv.bijective.comp b.S.bij

lemma read_map (f : X ⟶ Y) :
    Seal.read (A := b.stamp X) (B := b.stamp Y) (b.S.map f) = b.e.map (baseMap f) :=
  Seal.eq (by
    dsimp only [stamp]
    rw [b.push, ← Category.assoc, b.S.port_nat,b.S.port_emit])

lemma cart_sq {f : X ⟶ Y} (h : Cartesian f) :
    IsPullback (b.S.map f) (b.stamp X).go (b.stamp Y).go (F.map (b.e.map (baseMap f))) :=
  (b.S.cart h).paste_vert (.of_vert_isIso ⟨b.nat _⟩)

end Bank

/-- A family of banks. -/
structure Dock (F : Aff l ⥤ C) where
  I : Type
  b : I → Bank F

namespace Dock

variable (N : Dock F)

/-- All tests of all banks, labeled by base. -/
inductive Slot : Aff l → Type 1 where
  | mk (i : N.I) (X : (N.b i).D.Test) : Slot ((N.b i).e.obj X.base)

def tag {P} : N.Slot P → Seal F P
  | .mk i X => (N.b i).stamp X

/-- Union with all ambient arrows. -/
def site : Display l where
  Obj := N.Slot
  Arr x y := ((N.tag x).obj ⟶ (N.tag y).obj)
  id _ := 𝟙 _
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc
  proj := Seal.read
  proj_id _ := Seal.id _
  proj_comp := Seal.comp

abbrev mark (X : N.site.Test) := N.tag X.data

/-- Realization of a dock test. -/
abbrev obj (X : N.site.Test) := (N.mark X).obj

/-- Inclusion of one bank. -/
abbrev add (i : N.I) : View (N.b i).e (N.b i).D N.site where
  data X := .mk i X
  map' := (N.b i).S.map
  id' := (N.b i).S.map_id
  comp' := (N.b i).S.map_comp
  base' := (N.b i).read_map

lemma cases {P : N.site.Test → Prop}
    (h : ∀ (i : N.I) X, P ((N.add i).obj X)) : ∀ X, P X := by
  rintro ⟨_,⟨i,X⟩⟩; exact h i X

/-- An arrow, seen explicitly as an ambient arrow. -/
def arr {X Y : N.site.Test} (f : X ⟶ Y) : N.obj X ⟶ N.obj Y := f

lemma over {X Y : N.site.Test} (f : X ⟶ Y) :
    N.arr f ≫ (N.mark Y).go = (N.mark X).go ≫ F.map (baseMap f) :=
  Seal.natural (N.arr f)

lemma cart_of_sq {X Y : N.site.Test} {f : X ⟶ Y}
    (s : IsPullback (N.arr f) (N.mark X).go (N.mark Y).go (F.map (baseMap f))) :
    Cartesian f := by
  intro Z g p e
  obtain ⟨u,h,k⟩ := s.exists_lift (N.arr g) ((N.mark Z).go ≫ F.map p)
    (by rw [N.over,e,F.map_comp,Category.assoc])
  refine ⟨u,⟨h,Seal.eq k⟩,?_⟩
  rintro v ⟨h',k'⟩
  change N.arr v = u
  exact s.hom_ext (h'.trans h.symm) (by rw [N.over,k',k])

lemma cart (i : N.I) {X Y : (N.b i).D.Test} {f : X ⟶ Y} (h : Cartesian f) :
    Cartesian ((N.add i).map f) := by
  apply N.cart_of_sq
  rw [(N.add i).base_map]
  exact (N.b i).cart_sq h

instance : IsSite N.site where
  hasLift := by
    refine N.cases ?_
    intro i X P
    obtain ⟨P,rfl⟩ := (N.b i).e.obj_bijective.2 P
    intro p hp
    obtain ⟨y,f,hf,e⟩ := IsSite.hasLift X ((N.b i).e.pull p) hp
    exact ⟨_, (N.add i).map f,N.cart i hf,by rw [(N.add i).base_map,e,(N.b i).e.map_pull]⟩

instance (i : N.I) : IsSiteView (N.add i) where
  vflat h := ⟨N.cart i h.cartesian,by rw [(N.add i).base_map]; exact h.flat⟩

instance (i : N.I) : IsDenseView (N.add i) where
  cover := by
    refine N.cases ?_
    intro j Y
    refine (N.add j).mapLocally ((N.b j).S.lift_roof ((N.b i).S.probes _) (𝟙 _)) ?_
    rintro _ f ⟨⟨X,p⟩,h,e⟩ Z g
    refine ⟨X,N.arr g ≫ h,p,?_⟩
    change (N.arr g ≫ h) ≫ p = N.arr g ≫ (N.b j).S.map f
    erw [Category.assoc]
    exact congrArg _ (e.trans (Category.comp_id _))
  full f := (N.b i).S.full f
  faithful _ _ h := (N.b i).S.faithful h

end Dock
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
