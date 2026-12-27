module
public import Mathlib.RingTheory.PicardGroup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Poles
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.PowerSeries.Order

/-!
# The input curves for joint realization

A pencil: a smooth geometrically integral proper curve over a number
field, with a nonconstant map to projective one-space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open AlgebraicGeometry CategoryTheory

structure Curve where
  K : Type
  [field : Field K]
  [finite : NumberField K]
  j : K →+* Qbar
  X : Over (Spec (.of K))
  smooth : SmoothOfRelativeDimension 1 X.hom
  proper : IsProper X.hom
  geom : GeometricallyIntegral X.hom

attribute [instance] Curve.field Curve.finite

variable {S T : Type} [CommRing S] [CommRing T]

namespace Curve

variable (X : Curve)

/-- S-valued points, for an algebra given by f. -/
abbrev Pt (f : X.K →+* S) := (Over.mk (Spec.map (CommRingCat.ofHom f)) ⟶ X.X)


def map {f : X.K →+* S} {g : X.K →+* T}
    (i : S →+* T) (h : i.comp f = g) (x : X.Pt f) : X.Pt g :=
  let t : Over.mk (Spec.map (CommRingCat.ofHom g)) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom f)) :=
    Over.homMk (Spec.map (CommRingCat.ofHom i))
      (by subst g; exact (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom i)).symm)
  t ≫ x

abbrev Point := X.Pt X.j

end Curve

/-- P¹-points, as invertible quotients of a free module with
two generators. -/
structure ProjectivePoint (S : Type) [CommRing S] where
  kernel : Submodule S (Fin 2 →₀ S)
  invertible : Module.Invertible S ((Fin 2 →₀ S) ⧸ kernel)

namespace ProjectivePoint

abbrev Line (p : ProjectivePoint S) := (Fin 2 →₀ S) ⧸ p.kernel

def coord (p : ProjectivePoint S) (k : Fin 2) : p.Line :=
  p.kernel.mkQ (Finsupp.single k 1)

def Maps (p : ProjectivePoint S) (i : S →+* T) (q : ProjectivePoint T) : Prop :=
  ∃ e : p.Line →ₛₗ[i] q.Line, ∀ k, e (p.coord k) = q.coord k

end ProjectivePoint

/-- A map to P¹ is given as a natural transformation on points.
In `natural`, `Maps` says precisely that the second quotient is the
base change of the first (a map preserving the generators induces a
surjection, hence isomorphism, between the lines after base change).
Nonconstant on geometric points — so these are the finite maps. -/
structure Pencil extends Curve where
  pi {S : Type} [CommRing S] {f : K →+* S} : toCurve.Pt f → ProjectivePoint S
  natural {S T : Type} [CommRing S] [CommRing T] {f : K →+* S} {g : K →+* T}
    (i : S →+* T) (h : i.comp f = g) (x : toCurve.Pt f) :
    (pi x).Maps i (pi (toCurve.map i h x))
  nonconstant : ∃ x y : toCurve.Point, (pi x).kernel ≠ (pi y).kernel

namespace Pencil

variable (P : Pencil)

/-- Frame: point with a trivialization, so we get coordinates X,Y. -/
structure Frame (f : P.K →+* S) where
  x : P.Pt f
  e : (P.pi x).Line ≃ₗ[S] S

def Frame.coord {P : Pencil} {f : P.K →+* S} (u : P.Frame f) (k : Fin 2) :=
  u.e ((P.pi u.x).coord k)

/-- Conditions on values taken on frames over Qbar-algebras:
naturality with scaling of coordinates. To express that the section
is defined over a field E containing the pencil field, test all
morphisms i over E. -/
def Homogeneous (d : ℕ) (E : Set Qbar)
    (val : ∀ {S : Type} [CommRing S] (f : Qbar →+* S), P.Frame (f.comp P.j) → S) : Prop :=
  ∀ {S T : Type} [CommRing S] [CommRing T] (f : Qbar →+* S) (g : Qbar →+* T)
    (i : S →+* T), (∀ x ∈ E, i (f x) = g x) →
    ∀ (h : i.comp (f.comp P.j) = g.comp P.j) (u : P.Frame (f.comp P.j))
      (v : P.Frame (g.comp P.j)), P.map i h u.x = v.x →
      ∀ a : Tˣ, (∀ k, v.coord k = a * i (u.coord k)) →
      val g v = (a : T) ^ d * i (val f u)

/-- Sections of L^d over Qbar, for L the pullback of O(1). -/
structure Section (d : ℕ) where
  val {S : Type} [CommRing S] (f : Qbar →+* S) : P.Frame (f.comp P.j) → S
  homogeneous : P.Homogeneous d Set.univ val

open scoped PowerSeries ENat

def arcs := (PowerSeries.C : Qbar →+* Qbar⟦X⟧).comp P.j

def center (u : P.Frame P.arcs) : P.Point :=
  P.map PowerSeries.constantCoeff (by ext; simp [arcs]) u.x

/-- Degree of the pencil. Zeros of the first coordinate on the curve,
with multiplicity (order via formal arcs through a point). -/
def zeros : ℕ∞ :=
  ⨆ s : Finset P.Point, ∑ x ∈ s, ⨅ u, ⨅ (_ : P.center u = x), (u.coord 0).order

def deg : ℕ := P.zeros.toNat

structure Generators where
  Gen : Type
  [finite : Finite Gen]
  start : Gen → ℕ
  sectionOf (g : Gen) : P.Section (start g)

attribute [instance] Generators.finite

structure Monomial (Gen : Type) where
  gen : Gen
  x : ℕ
  y : ℕ

variable {P}

abbrev Generators.Mon (G : P.Generators) (d : ℕ) :=
  {m : Monomial G.Gen // G.start m.gen + m.x + m.y = d}

/-- Section value from a vector of coefficients in the monomial basis. -/
def evaluate (G : P.Generators) {d : ℕ} (f : Qbar →+* S) (u : P.Frame (f.comp P.j))
    (a : G.Mon d → S) : S :=
  ∑ᶠ m, a m * (G.sectionOf m.val.gen).val f u * u.coord 0 ^ m.val.x * u.coord 1 ^ m.val.y

variable (P)

/-- Splitting basis: homogeneous generators giving the section ring
as a free graded module over the polynomial ring in X and Y. -/
structure Splitting extends P.Generators where
  basis (d : ℕ) (s : P.Section d) :
    ∃! a : toGenerators.Mon d → Qbar, ∀ {S : Type} [CommRing S]
      (f : Qbar →+* S) (u : P.Frame (f.comp P.j)),
      s.val f u = evaluate toGenerators f u (f ∘ a)

def Splitting.Over {P : Pencil} (G : P.Splitting) (E : Set Qbar) : Prop :=
  ∀ g, P.Homogeneous (G.start g) E (G.sectionOf g).val

/-- Vanishing to a given order at x. -/
def Vanishes (G : P.Splitting) (x : P.Point) (r : ℕ) {d : ℕ}
    (a : G.Mon d → Qbar) : Prop :=
  ∀ u, P.center u = x →
    ↑r ≤ (evaluate G.toGenerators PowerSeries.C u (PowerSeries.C ∘ a)).order

/-- Pencil isomorphism respecting the base marked by its embedding. -/
def Isomorphic (P' : Pencil) : Prop :=
  ∃ (i : Spec (.of P.K) ≅ Spec (.of P'.K))
    (e : P.X.left ≅ P'.X.left),
    P.X.hom ≫ i.hom = e.hom ≫ P'.X.hom ∧
    Spec.map (CommRingCat.ofHom P.j) ≫ i.hom =
      Spec.map (CommRingCat.ofHom P'.j) ∧
    ∀ {S : Type} [CommRing S] {f : P.K →+* S} {g : P'.K →+* S}
      (x : P.Pt f) (y : P'.Pt g), x.left ≫ e.hom = y.left →
      (P.pi x).kernel = (P'.pi y).kernel

end Pencil

/-- An entry of the pencil list (including repetition index). -/
structure Slot where
  P : Pencil
  a : ℚ
  pos : 0 < a
  index : ℕ

def Slot.Same (s t : Slot) : Prop :=
  s.index = t.index ∧ s.a = t.a ∧ s.P.Isomorphic t.P

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
