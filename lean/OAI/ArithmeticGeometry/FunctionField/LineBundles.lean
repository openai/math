module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Projectivity and line bundles
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
namespace OAI.ArithmeticGeometry.FunctionField

variable {X Y : Scheme.{0}}

attribute [local instance] MvPolynomial.gradedAlgebra

-- Same as OAI.NumberTheory.Transcendence.Geo.Proj.Defs
/-- Closed immersion in projective space (used with field base). -/
def Projective (f : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι)
    (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift f g)

/-!
We use line bundles defined by Zariski transition functions. For convenience
use one chart per point, containing that point.
-/

def germ {U : X.Opens} (s : Γ(X, U)ˣ) (x : X) (h : x ∈ U) :
    (X.presheaf.stalk x)ˣ :=
  Units.map (X.presheaf.germ U x h).hom.toMonoidHom s

structure Atlas (X : Scheme.{0}) where
  U (i : X) : X.Opens
  mem (i : X) : i ∈ U i
  /-- Frame j divided by frame i. -/
  g (i j : X) : Γ(X, U i ⊓ U j)ˣ

structure Line (X : Scheme.{0}) extends Atlas X where
  cocycle (i j k x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    germ (g i j) x ⟨hi,hj⟩ * germ (g j k) x ⟨hj,hk⟩ = germ (g i k) x ⟨hi,hk⟩

def Coboundary (a : Atlas X) : Prop :=
  ∃ u : ∀ i, Γ(X, a.U i)ˣ,
    ∀ i j x (hi : x ∈ a.U i) (hj : x ∈ a.U j),
      germ (a.g i j) x ⟨hi,hj⟩ = germ (u j) x hj / germ (u i) x hi

def restrictUnit {V U : X.Opens} (s : Γ(X, U)ˣ) (h : V ≤ U) : Γ(X, V)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom s

/-- Tensor quotient on the common cover. -/
def ratio (L M : Line X) : Atlas X where
  U i := L.U i ⊓ M.U i
  mem i := ⟨L.mem i, M.mem i⟩
  g i j := restrictUnit (L.g i j) (inf_le_inf inf_le_left inf_le_left) /
    restrictUnit (M.g i j) (inf_le_inf inf_le_right inf_le_right)

def inverseImage (f : X ⟶ Y) (L : Line Y) : Atlas X where
  U i := f ⁻¹ᵁ L.U (f i)
  mem i := L.mem (f i)
  g i j := Units.map (f.app _).hom.toMonoidHom (L.g (f i) (f j))

/-- Picard group: specify the quotient by isomorphism, group law and pullback. -/
structure Picard where
  Pic (X : Scheme.{0}) : Type
  [group : ∀ X, AddCommGroup (Pic X)]
  pull {X Y : Scheme} (f : X ⟶ Y) : Pic Y →+ Pic X
  cl {X : Scheme} (L : Line X) : Pic X
  surj {X : Scheme} : Function.Surjective (@cl X)
  iso {X : Scheme} (L M : Line X) : cl L = cl M ↔ Coboundary (ratio L M)
  sub {X : Scheme} (L M : Line X) :
    ∃ N : Line X, N.toAtlas = ratio L M ∧ cl N = cl L - cl M
  pull_cl {X Y : Scheme} (f : X ⟶ Y) (L : Line Y) :
    ∃ M : Line X, M.toAtlas = inverseImage f L ∧ pull f (cl L) = cl M

attribute [instance] Picard.group

end OAI.ArithmeticGeometry.FunctionField
