module
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiLine

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

/-!
# Reduction test on bounded lifts

Data to test generation in the reduction of a Bloch extension. Over ℚ;
integral structure at **each** prime. We allow using certain models
even without specifying that they are Néron; this is convenient when
writing down the data explicitly for an elliptic curve.
-/

open CategoryTheory AlgebraicGeometry

namespace LiftChart

variable {R : Type} [CommRing R] {G : Points R}

/-- Points with lifts for a biextension on G×G. Mark i is the point yᵢ;
to lift it, give frames hᵢⱼ over (yᵢ,yⱼ) for all j. -/
structure Marks (L : BiLine G G) (r : ℕ) where
  y : Fin r → G.pt (.id R)
  h : Fin r → Fin r → L.E (.id R)
  pt (i j) : L.pt (h i j) = (y i, y j)

/-- Test over S: in the group of points of the Bloch extension,
the lifted marks generate modulo n.
We spell this out in frames.

Here a Bloch element (x,e) is a point x and frames eⱼ over
(x, yⱼ over S). Addition adds points and uses the horizontal
biextension law on frames. -/
def Marks.Generates {L : BiLine G G} {r : ℕ} (D : Marks L r)
    {S : Type} [CommRing S] (f : R →+* S) (n : ℕ) : Prop :=
  let y i : G.pt f := G.map f rfl (D.y i)
  let h i j : L.E f := L.map f rfl (D.h i j)
  let s := L.h f
  let valid (x : G.pt f) (e : Fin r → L.E f) := ∀ j, L.pt (e j) = (x, y j)
  ∀ x e, valid x e →
    ∃ x' e', valid x' e' ∧ ∃ z : Fin r → ℤ,
      x = n • x' + ∑ i, z i • y i ∧
      ∀ j, e j = s.add (s.mul n (e' j)) (s.sum (y j) fun i => s.mul (z i) (h i j))

abbrev baseRing (p : Nat.Primes) : Type := integers ℚ_[p]
abbrev adic (p : Nat.Primes) := algebraMap ℚ ℚ_[p]
abbrev frac (p : Nat.Primes) := algebraMap (baseRing p) ℚ_[p]
abbrev reduction (p : Nat.Primes) := IsLocalRing.residue (baseRing p)

/-- G is a Néron model (for A over ℚₚ). -/
def IsNeron (A : Points ℚ) {p : Nat.Primes} (G : Points (baseRing p)) : Prop :=
  ∃ N : Neron (baseRing p) (A.over ℚ_[p]), N.G = G

/-- Integral model of the biextension.
Require G to be a Néron model or to have geometrically connected special fibre. -/
structure Sheet {A : Points ℚ} (M : BiLine A A) (p : Nat.Primes) where
  G : Points (baseRing p)
  scheme : ∃ X : G.Model, Smooth X.obj.hom ∧ IsSeparated X.obj.hom ∧ QuasiCompact X.obj.hom
  usable : IsNeron A G ∨
    ∃ X : (G.bc (reduction p)).Model, GeometricallyConnected X.obj.hom
  generic : G.bc (frac p) ⟶ A.over ℚ_[p]
  iso : IsIso generic
  L : BiLine G G
  matchLine : (L.bc (frac p)).Morphism (M.bc (adic p)) generic generic

end LiftChart

open LiftChart

/-- Integral symmetric lifts. We give both rational and integral frames;
the compatibility also ensures the points match (take j = i).
The chart retains all the data for reducing the lifts. -/
structure LiftChart (A : Points ℚ) (r : ℕ) where
  M : BiLine A A
  swap : M.Morphism M.flip (𝟙 A) (𝟙 A)
  marks : Marks M r
  symmetric (i j) : swap.app (.id ℚ) (marks.h i j) = marks.h j i
  sheet (p) : Sheet M p
  integral (p) : Marks (sheet p).L r
  compatibility (p i j) :
    (sheet p).matchLine.app (.id _)
      ((sheet p).L.map (frac p) rfl ((integral p).h i j)) =
      M.map (adic p) rfl (marks.h i j)

namespace LiftChart

variable {A : Points ℚ} {r : ℕ} (C : LiftChart A r)

/-- These are the marks; M(x,z) ≃ P(x,mz). -/
def Covers (P : BiLine A A) (y : Fin r → A.rational) (m : ℤ) : Prop :=
  C.marks.y = y ∧ Nonempty (C.M.Morphism P (𝟙 A) (m • 𝟙 A))

def Neron : Prop := ∀ p, IsNeron A (C.sheet p).G

/-- Proper with abelian special fibre at q. -/
def Good (q : Nat.Primes) : Prop :=
  (∃ X : (C.sheet q).G.Model, IsProper X.obj.hom) ∧
  ((C.sheet q).G.bc (reduction q)).IsAV

/-- The lifted marks generate modulo n at q (over the residue field). -/
def Pass (q : Nat.Primes) (n : ℕ) : Prop :=
  (C.integral q).Generates (reduction q) n

end LiftChart

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
