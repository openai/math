module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine

/-!
# Affine density and equivalence to ordinary schemes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace AffineDensity

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}}

/-- Affines test equality of morphisms. -/
lemma ext {f g : X ⟶ Y}
    (h : ∀ {R : CommRingCat} (x : Spec R ⟶ X), x ≫ f = x ≫ g) : f = g :=
  X.affineCover.hom_ext _ _ (fun i => h (X.affineCover.f i))

lemma exists_hom (q : ∀ {R : CommRingCat}, (Spec R ⟶ X) → (Spec R ⟶ Y))
    (nat : ∀ {R S : CommRingCat} (u : Spec R ⟶ Spec S) (x : Spec S ⟶ X),
      u ≫ q x = q (u ≫ x)) :
    ∃ f : X ⟶ Y, ∀ {R : CommRingCat} (x : Spec R ⟶ X), x ≫ f = q x := by
  have overlap {R S : CommRingCat} (x : Spec R ⟶ X) (y : Spec S ⟶ X) :
      pullback.fst x y ≫ q x = pullback.snd x y ≫ q y := by
    apply ext
    intro _ z
    rw [← Category.assoc, nat, ← Category.assoc z, nat,
      Category.assoc, Category.assoc, pullback.condition]
  let 𝒰 := X.affineCover
  let f := 𝒰.glueMorphisms (fun i => q (𝒰.f i)) (fun i j => overlap _ _)
  refine ⟨f, ?_⟩
  intro R x
  apply Scheme.Cover.hom_ext (𝒰.pullback₁ x)
  intro i
  change pullback.fst x (𝒰.f i) ≫ x ≫ f = pullback.fst x (𝒰.f i) ≫ q x

  have glue : 𝒰.f i ≫ f = q (𝒰.f i) := 𝒰.ι_glueMorphisms _ _ _
  rw [← Category.assoc, pullback.condition, Category.assoc, glue]
  exact (overlap x (𝒰.f i)).symm

end AffineDensity

namespace Sch

section
set_option backward.isDefEq.respectTransparency false

@[instance_reducible]
def fromOver (R : Type) [CommRing R] : Over (Spec (.of R)) ⥤ Sch R where
  obj := ofOver
  map u :=
    { app := fun _ x => x ≫ u
      naturality := fun _ _ _ => Category.assoc _ _ _ }
  map_id _ := hom_ext (fun _ x => Category.comp_id x)
  map_comp u v := hom_ext (fun _ x => (Category.assoc x u v).symm)

variable {X Y : Over (Spec (.of R))}

lemma test_ext {u v : X ⟶ Y}
    (h : ∀ {S} [CommRing S] (a : R →+* S) (x : spOver a ⟶ X), x ≫ u = x ≫ v) :
    u = v := by
  ext1
  apply AffineDensity.ext
  intro S x
  exact congrArg (·.left)
    (h (spPreimage (x ≫ X.hom)) (Over.homMk x (spMap_spPreimage _).symm))

instance : (fromOver R).Faithful where
  map_injective h := test_ext (fun a x => congr($(h).app a x))

private lemma has_mark {S : CommRingCat} (x : Spec S ⟶ X.left) :
    ∃ (a : R →+* S) (t : spOver a ⟶ X), t.left = x :=
  ⟨spPreimage (x ≫ X.hom), Over.homMk x (spMap_spPreimage _).symm, rfl⟩

private lemma full_aux (u : ofOver X ⟶ ofOver Y)
    (q : ∀ {S : CommRingCat}, (Spec S ⟶ X.left) → (Spec S ⟶ Y.left))
    (val : ∀ {S} [CommRing S] (a : R →+* S) (x : spOver a ⟶ X), q x.left = (u.app a x).left) :
    ∃ w, (fromOver R).map w = u := by
    have nat {S T : CommRingCat} (v : Spec S ⟶ Spec T) (x : Spec T ⟶ X.left) :
        v ≫ q x = q (v ≫ x) := by
      obtain ⟨i,rfl⟩ : ∃ i, spMap i = v := ⟨_, spMap_spPreimage v⟩
      obtain ⟨a,t,rfl⟩ := has_mark x
      let b := i.comp a
      change spMap i ≫ q t.left = q (spOverMap (g := b) i rfl ≫ t).left
      rw [val, val]
      exact congrArg (·.left) (u.naturality (g := b) i rfl t).symm

    obtain ⟨w,hw⟩ := AffineDensity.exists_hom q nat
    have over : w ≫ Y.hom = X.hom := by
      apply AffineDensity.ext
      intro S x
      rw [← Category.assoc, hw]
      obtain ⟨a,t,rfl⟩ := has_mark x
      rw [val, Over.w, Over.w]
    refine ⟨Over.homMk w over, hom_ext (fun a x => ?_)⟩
    change x ≫ Over.homMk w over = _
    ext1
    exact (hw x.left).trans (val a x)

instance : (fromOver R).Full where
  map_surjective {X Y} u := by
    change ofOver X ⟶ ofOver Y at u
    have point {S : CommRingCat} (x : Spec S ⟶ X.left) :
        ∃ y : Spec S ⟶ Y.left, ∀ (a : R →+* S) (t : spOver a ⟶ X), t.left = x →
          y = (u.app a t).left := by
      obtain ⟨b,z,rfl⟩ := has_mark x
      refine ⟨(u.app b z).left, ?_⟩
      intro a t h
      have : a = b := spMap_injective ((Over.w t).symm.trans
        ((congrArg (· ≫ X.hom) h).trans (Over.w z)))
      subst b
      have : t = z := by ext1; exact h
      rw [this]
    exact full_aux u (fun x => (point x).choose) (fun a x => (point x.left).choose_spec a x rfl)

end

variable {X Y Z : Sch R}

/-- Compare to a model on functors of points. -/
def modelIso (m : X.Model) : X ≅ (fromOver R).obj m.obj :=
  isoOfBijective
    { app := fun f => m.equiv f
      naturality := fun _ _ _ => m.naturality _ _ _ }
    (fun f => (m.equiv f).bijective)

/-- Induced morphism between any two models. -/
def modelHom (m : X.Model) (n : Y.Model) (u : X ⟶ Y) : m.obj ⟶ n.obj :=
  (fromOver R).preimage ((modelIso m).inv ≫ u ≫ (modelIso n).hom)

lemma modelHom_app (m : X.Model) (n : Y.Model) (u : X ⟶ Y)
    (f : R →+* S) (x : X.pt f) :
    m.equiv f x ≫ modelHom m n u = n.equiv f (u.app f x) := by
  have h : (modelIso m).hom ≫ (fromOver R).map (modelHom m n u) =
      u ≫ (modelIso n).hom := by simp [modelHom]
  exact congr($(h).app f x)

lemma modelHom_ext (m : X.Model) {W : Over (Spec (.of R))} {u v : m.obj ⟶ W}
    (h : ∀ {S} [CommRing S] (f : R →+* S) (x : X.pt f),
      m.equiv f x ≫ u = m.equiv f x ≫ v) : u = v :=
  test_ext (fun f t => by obtain ⟨x,rfl⟩ := (m.equiv f).surjective t; exact h f x)

@[simp] lemma modelHom_id (m : X.Model) : modelHom m m (𝟙 X) = 𝟙 _ := by
  apply modelHom_ext m
  simp [modelHom_app]

lemma modelHom_comp (m : X.Model) (n : Y.Model) (p : Z.Model)
    (u : X ⟶ Y) (v : Y ⟶ Z) :
    modelHom m p (u ≫ v) = modelHom m n u ≫ modelHom n p v := by
  apply modelHom_ext m
  intros
  rw [modelHom_app, comp_app, ← Category.assoc, modelHom_app, modelHom_app]

/-- Compare models via an isomorphism. -/
def modelMapIso (m : X.Model) (n : Y.Model) (e : X ≅ Y) : m.obj ≅ n.obj where
  hom := modelHom m n e.hom
  inv := modelHom n m e.inv
  hom_inv_id := by rw [← modelHom_comp]; simp
  inv_hom_id := by rw [← modelHom_comp]; simp

def compareModel (m n : X.Model) : m.obj ≅ n.obj :=
  modelMapIso m n (.refl X)

def NatHom.scheme (u : X ⟶ Y) : X.scheme ⟶ Y.scheme :=
  modelHom X.model Y.model u

@[simp] lemma scheme_id (X : Sch R) : (𝟙 X : X ⟶ X).scheme = 𝟙 _ := modelHom_id _
@[simp] lemma scheme_comp (u : X ⟶ Y) (v : Y ⟶ Z) :
    (u ≫ v).scheme = u.scheme ≫ v.scheme := modelHom_comp _ _ _ _ _

lemma scheme_app (u : X ⟶ Y) (f : R →+* S) (x : X.pt f) :
    X.model.equiv f x ≫ u.scheme = Y.model.equiv f (u.app f x) :=
  modelHom_app _ _ _ _ _

@[instance_reducible]
def toOver (R : Type) [CommRing R] : Sch R ⥤ Over (Spec (.of R)) where
  obj X := X.scheme
  map u := u.scheme
  map_id := scheme_id
  map_comp := scheme_comp

instance : (fromOver R).IsEquivalence where
  essSurj := ⟨fun X => ⟨X.scheme, ⟨(modelIso X.model).symm⟩⟩⟩

def unitIso (R : Type) [CommRing R] : 𝟭 (Sch R) ≅ toOver R ⋙ fromOver R :=
  NatIso.ofComponents (fun X => modelIso X.model)
    (fun u => hom_ext (fun f x => (scheme_app u f x).symm))

instance : (toOver R).IsEquivalence := by
  have := Functor.isEquivalence_of_iso (unitIso R)
  exact Functor.isEquivalence_of_comp_right _ (fromOver R)

instance : Small.{0} (X ⟶ Y) := small_of_injective (toOver R).map_injective

end Sch

namespace GS

variable {G H D : GS R}

abbrev NatHom.scheme (u : G ⟶ H) : G.scheme ⟶ H.scheme := u.space.scheme

@[simp] lemma scheme_id (G : GS R) : (𝟙 G : G ⟶ G).scheme = 𝟙 _ := Sch.scheme_id _

@[simp] lemma scheme_comp (u : G ⟶ H) (v : H ⟶ D) :
    (u ≫ v).scheme = u.scheme ≫ v.scheme := Sch.scheme_comp u.space v.space

lemma scheme_app (u : G ⟶ H) (f : R →+* S) (x : G.pt f) :
    G.model.equiv f x ≫ u.scheme = H.model.equiv f (u.app f x) :=
  Sch.scheme_app u.space f x

instance : Small.{0} (G ⟶ H) := small_of_injective (forgetSpace R).map_injective

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
