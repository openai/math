module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-! # Bundles as families on local points

On a locally noetherian scheme, sections can be tested by compatibility
on local points. Thus it's convenient to give vector bundles by families,
equipped with local frames natural on points. This is the functor-of-points
approach **on local rings**; maps between local rings needn't be local.
 -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {X Y : Scheme.{0}}

structure Bundle (X : Scheme.{0}) where
  fiber {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R) : Type
  [acg : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R), AddCommGroup (fiber x)]
  [mod : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R), Module R (fiber x)]
  map {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    {x : X.pt R} {y : X.pt S} (φ : R →+* S) (h : x.map φ = y) : fiber x →ₛₗ[φ] fiber y
  map_id {R : Type} [CommRing R] [IsLocalRing R] {x : X.pt R} (m : fiber x) :
    map (.id R) x.map_id m = m
  map_map {R S T : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [CommRing T] [IsLocalRing T] {x : X.pt R} {y : X.pt S} {z : X.pt T}
    (φ : R →+* S) (h : x.map φ = y) (ψ : S →+* T) (g : y.map ψ = z) (m : fiber x) :
    map ψ g (map φ h m) = map (ψ.comp φ) (by rw [← x.map_map, h, g]) m

namespace Bundle

attribute [instance] acg mod

variable {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  {F G H : Bundle X}

structure Hom (F G : Bundle X) where
  app {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R) : F.fiber x →ₗ[R] G.fiber x
  natural {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    {x : X.pt R} {y : X.pt S} (φ : R →+* S) (h : x.map φ = y) (m : F.fiber x) :
    app y (F.map φ h m) = G.map φ h (app x m)

lemma Hom.ext {f g : Hom F G}
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R) (m : F.fiber x),
      f.app x m = g.app x m) : f = g := by
  rcases f with ⟨a, ha⟩
  rcases g with ⟨b, hb⟩
  have e : @a = @b := by funext R _ _ x; exact LinearMap.ext (h x)
  cases e
  rfl

def id (F : Bundle X) : F.Hom F where
  app _ := LinearMap.id
  natural _ _ _ := rfl

def Hom.comp (g : G.Hom H) (f : F.Hom G) : F.Hom H where
  app x := (g.app x).comp (f.app x)
  natural _ _ _ := by dsimp; rw [f.natural, g.natural]

instance : Zero (F.Hom G) := ⟨⟨fun _ => 0, by intros; simp⟩⟩

instance : Add (F.Hom G) where
  add f g := ⟨fun x => f.app x + g.app x, by intros; simp [Hom.natural]⟩

instance : Neg (F.Hom G) where
  neg f := ⟨fun x => -f.app x, by intros; simp [Hom.natural]⟩

@[simp] lemma id_app (F : Bundle X) (x : X.pt R) : F.id.app x = LinearMap.id := rfl

@[simp] lemma Hom.comp_app_apply (g : G.Hom H) (f : F.Hom G)
    (x : X.pt R) (m : F.fiber x) : (g.comp f).app x m = g.app x (f.app x m) := rfl

@[simp] lemma Hom.zero_app (x : X.pt R) : (0 : F.Hom G).app x = 0 := rfl

@[simp] lemma Hom.add_app (f g : F.Hom G) (x : X.pt R) :
    (f + g).app x = f.app x + g.app x := rfl

@[simp] lemma Hom.neg_app (f : F.Hom G) (x : X.pt R) :
    (-f).app x = -f.app x := rfl

def Hom.IsIso (f : F.Hom G) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R), Bijective (f.app x)

def Hom.IsIso.inv {f : F.Hom G} (h : f.IsIso) : G.Hom F where
  app x := (LinearEquiv.ofBijective _ (h x)).symm
  natural := by
    intros R S _ _ _ _ x y φ e m
    apply (h y).1
    rw [f.natural]
    exact (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (h y)) _).trans
      (congrArg (G.map φ e) ((LinearEquiv.ofBijective _ (h x)).apply_symm_apply m).symm)

@[simp] lemma Hom.IsIso.app_inv {f : F.Hom G} (h : f.IsIso) (x : X.pt R)
    (m : G.fiber x) : f.app x (h.inv.app x m) = m :=
  (LinearEquiv.ofBijective _ (h x)).apply_symm_apply _

@[simp] lemma Hom.IsIso.inv_app {f : F.Hom G} (h : f.IsIso) (x : X.pt R)
    (m : F.fiber x) : h.inv.app x (f.app x m) = m :=
  (LinearEquiv.ofBijective _ (h x)).symm_apply_apply _

def pull (F : Bundle X) (f : Y ⟶ X) : Bundle Y where
  fiber x := F.fiber (f.pt x)
  map φ e := F.map φ (by rw [← Scheme.pt.pt_map, e])
  map_id := F.map_id
  map_map := by intros; rw [F.map_map]

def Hom.pull (u : F.Hom G) (f : Y ⟶ X) : (F.pull f).Hom (G.pull f) where
  app x := u.app (f.pt x)
  natural _ _ _ := u.natural _ _ _

/-- Finite free local frames. -/
structure Frame (F : Bundle X) (U : Set X) (I : Type) where
  coord {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R) (_ : x.support ∈ U) :
    F.fiber x →ₗ[R] (I → R)
  bij {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R) (hx : x.support ∈ U) :
    Bijective (coord x hx)

  natural {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    {x : X.pt R} {y : X.pt S} (hx : x.support ∈ U) (hy : y.support ∈ U)
    (φ : R →+* S) (e : x.map φ = y) (m : F.fiber x) (i : I) :
    coord y hy (F.map φ e m) i = φ (coord x hx m i)

class Framed (F : Bundle X) : Prop where
  frames (x : X) : ∃ U : X.Opens, x ∈ U ∧ ∃ (I : Type), Finite I ∧ Nonempty (F.Frame U I)

def Frame.pull {U : Set X} {I : Type} (t : F.Frame U I) (f : Y ⟶ X) :
    (F.pull f).Frame (f ⁻¹' U) I where
  coord x h := t.coord (f.pt x) (by rw [Scheme.pt.support_pt]; exact h)
  bij _ _ := t.bij _ _
  natural _ _ _ _ _ _ := t.natural _ _ _ _ _ _

instance (F : Bundle X) [Framed F] (f : Y ⟶ X) : Framed (F.pull f) where
  frames y := by
    obtain ⟨U, hy, I, hI, ⟨t⟩⟩ := Framed.frames (F := F) (f y)
    exact ⟨f ⁻¹ᵁ U, hy, I, hI, ⟨t.pull f⟩⟩

def unit (X : Scheme.{0}) : Bundle X where
  fiber {R} _ _ _ := R
  acg _ := inferInstance
  mod _ := inferInstance
  map φ _ := φ.toSemilinearMap
  map_id _ := rfl
  map_map _ _ _ _ _ := rfl

instance : Framed (unit X) where
  frames _ := ⟨⊤, trivial, Unit, inferInstance, ⟨{
    coord {R} _ _ _ _ := (LinearEquiv.funUnique Unit R R).symm.toLinearMap
    bij {R} _ _ _ _ := (LinearEquiv.funUnique Unit R R).symm.bijective
    natural _ _ _ _ _ _ := rfl
  }⟩⟩

def free (X : Scheme.{0}) (I : Type) : Bundle X where
  fiber {R} _ _ _ := I → R
  acg _ := inferInstance
  mod _ := inferInstance
  map φ _ := {
    toFun := fun a i => φ (a i)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp
  }
  map_id _ := rfl
  map_map _ _ _ _ _ := rfl

instance (I : Type) [Finite I] : Framed (free X I) where
  frames _ := ⟨⊤, trivial, I, inferInstance, ⟨{
    coord _ _ := LinearMap.id
    bij _ _ := bijective_id
    natural _ _ _ _ _ _ := rfl
  }⟩⟩

def proj {I : Type} (i : I) : (free X I).Hom (unit X) where
  app _ := LinearMap.proj i
  natural _ _ _ := rfl

end Bundle

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
