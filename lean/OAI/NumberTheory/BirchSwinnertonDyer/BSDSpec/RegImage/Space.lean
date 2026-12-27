module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler

/-!
# Spaces by their points on affines
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

set_option autoImplicit false


abbrev Qbar := AlgebraicClosure ℚ
abbrev G := Gal(Qbar/ℚ)

/-- Point data of a scheme. -/
structure Space (R : Type) [CommRing R] where
  pt {S : Type} [CommRing S] : (R →+* S) → Type
  map {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T} :
    (i : S →+* T) → i.comp f = g → pt f → pt g

namespace Space

variable {R S : Type} [CommRing R] [CommRing S]

abbrev pts (X : Space R) (S : Type) [CommRing S] [Algebra R S] :=
  X.pt (algebraMap R S)

@[instance_reducible]
def ofPoints (A : Abelian.Points R) : Space R where
  pt := A.pt
  map i h := A.map i h

open AlgebraicGeometry CategoryTheory in
/-- Representation by a scheme, as for `Abelian.Points`. -/
structure Model (X : Space R) where
  obj : Over (Spec (.of R))
  equiv {S : Type} [CommRing S] (f : R →+* S) : X.pt f ≃ (Abelian.Points.affine f ⟶ obj)
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
    (i : S →+* T) (h : i.comp f = g) (x : X.pt f) :
    (equiv g (X.map i h x)).left = Spec.map (CommRingCat.ofHom i) ≫ (equiv f x).left

/-- A morphism (by full faithfulness). -/
structure Hom (X Y : Space R) where
  app {S : Type} [CommRing S] (f : R →+* S) : X.pt f → Y.pt f
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
    (i : S →+* T) (h : i.comp f = g) (x : X.pt f) :
    app g (X.map i h x) = Y.map i h (app f x)

variable {X Y Z : Space R}

def Hom.id (X : Space R) : X.Hom X where
  app _ x := x
  naturality _ _ _ := rfl

def Hom.comp (v : Y.Hom Z) (u : X.Hom Y) : X.Hom Z where
  app f x := v.app f (u.app f x)
  naturality _ _ _ := by rw [u.naturality, v.naturality]

@[instance_reducible]
def bc (X : Space R) (f : R →+* S) : Space S where
  pt g := X.pt (g.comp f)
  map i h := X.map i (by rw [← h]; rfl)

def Hom.bc (u : X.Hom Y) (f : R →+* S) : Hom (X.bc f) (Y.bc f) where
  app g := u.app (g.comp f)
  naturality _ _ _ := u.naturality _ _ _

@[instance_reducible]
def point (R : Type) [CommRing R] : Space R where
  pt _ := Unit
  map _ _ _ := ()

/-! ### Projective space -/

/-- Invertible quotient with generators indexed by ι, identified by its kernel. -/
structure LinePoint (ι S : Type) [CommRing S] where
  ker : Submodule S (ι →₀ S)
  inv : Module.Invertible S ((ι →₀ S) ⧸ ker)

namespace LinePoint
variable {ι T : Type} [CommRing T]

abbrev line (x : LinePoint ι S) := (ι →₀ S) ⧸ x.ker

def coord (x : LinePoint ι S) (a : ι) : x.line := x.ker.mkQ (Finsupp.single a 1)

def Maps (x : LinePoint ι S) (i : S →+* T) (y : LinePoint ι T) : Prop :=
  ∃ u : x.line →ₛₗ[i] y.line, ∀ a, u (x.coord a) = y.coord a

def Coords (x : LinePoint ι S) (v : ι → S) : Prop :=
  ∃ e : x.line ≃ₗ[S] S, ∀ a, e (x.coord a) = v a

end LinePoint

/-- Projective space: representing the functor of invertible quotients. -/
structure PS (P : Space R) (ι : Type) where
  equiv {S : Type} [CommRing S] (f : R →+* S) : P.pt f ≃ LinePoint ι S
  nat {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
    (i : S →+* T) (h : i.comp f = g) (x : P.pt f) :
    (equiv f x).Maps i (equiv g (P.map i h x))

open AlgebraicGeometry CategoryTheory in
/-- Smooth quasi-projective. -/
def OnSite (X : Space R) : Prop :=
  ∃ m : X.Model, Smooth m.obj.hom ∧ QuasiCompact m.obj.hom ∧
    ∃ (ι : Type) (_ : Finite ι) (P : Space R) (_ : P.PS ι) (p : P.Model)
      (i : m.obj ⟶ p.obj), IsImmersion i.left

def Nice (X : Space ℚ) : Prop :=
  X.OnSite ∧ (X.bc (algebraMap ℚ Qbar)).OnSite

end Space

/-! ### Diagrams -/

/-- Finite formal diagram: the arrows (with coefficients c) describe a differential
lowering degree by one. This type itself doesn't impose any checks on the differential. -/
structure Grid (R : Type) [CommRing R] where
  I : Type
  [fin : Fintype I]
  deg : I → ℤ
  X : I → Space R
  E : I → Type
  [edges (i : I) : Fintype (E i)]
  dst (i : I) : E i → I
  c (i : I) : E i → ℤ
  arrow (i : I) (e : E i) : (X i).Hom (X (dst i e))

attribute [instance] Grid.fin Grid.edges

@[instance_reducible]
def Grid.bc {R S : Type} [CommRing R] [CommRing S] (D : Grid R) (f : R →+* S) :
    Grid S where
  I := D.I
  deg := D.deg
  X i := (D.X i).bc f
  E := D.E
  dst := D.dst
  c := D.c
  arrow i e := (D.arrow i e).bc f

structure Diagram extends Grid ℚ where
  nice (i : I) : (X i).Nice

structure Test extends Grid Qbar where
  onSite (i : I) : (X i).OnSite

@[instance_reducible]
def Diagram.geo (D : Diagram) : Test where
  toGrid := D.bc (algebraMap ℚ Qbar)
  onSite i := (D.nice i).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
