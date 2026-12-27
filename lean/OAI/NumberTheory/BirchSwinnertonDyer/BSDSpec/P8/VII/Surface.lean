module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII

set_option autoImplicit false

open BSDSpec.Abelian Polynomial

def quintic (R : Type) [CommRing R] : R[X] :=
  X ^ 5 + X ^ 3 + X ^ 2 + X + 1

/-- Points on the affine curve. -/
structure Cpt (R : Type) [CommRing R] where
  x : R
  y : R
  eqn : y ^ 2 = (quintic R).eval x

variable {R S : Type} [CommRing R] [CommRing S]

def Cpt.map (i : R →+* S) (p : Cpt R) : Cpt S where
  x := i p.x
  y := i p.y
  eqn := by simpa [quintic] using congrArg i p.eqn

def Cpt.flip (p : Cpt R) : Cpt R :=
  ⟨p.x, -p.y, by simpa using p.eqn⟩

def Cpt.seed (R : Type) [CommRing R] : Cpt R :=
  ⟨0, 1, by simp [quintic]⟩

/-- Reduced Mumford representations (monic degree ≤ 2). -/
structure Mum (K : Type) [Field K] where
  u : K[X]
  v : K[X]
  monic : u.Monic
  udeg : u.natDegree ≤ 2
  vdeg : v.degree < u.degree
  dvd : u ∣ quintic K - v ^ 2

/-- A morphism from the affine curve into an abelian variety etc.
(when `A` is such). -/
structure Abel (A : Points R) where
  app {S : Type} [CommRing S] (f : R →+* S) : Cpt S → A.pt f
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (h : i.comp f = g) (p : Cpt S) :
    app g (p.map i) = A.map i h (app f p)

variable {A : Points R}

open Classical in
/-- The point represented by `u,v`. Intended when `K` is algebraically closed
and `u ∣ quintic K - v ^ 2`, so every root of `u` indeed contributes. -/
def Abel.mum (e : Abel A) {K : Type} [Field K] (f : R →+* K) (u v : K[X]) : A.pt f :=
  (u.roots.map fun x =>
    if h : v.eval x ^ 2 = (quintic K).eval x then e.app f ⟨x, v.eval x, h⟩ else 0).sum

/-- Characterization for use over ℚ with `A` an abelian variety: this is the
Jacobian and the Abel–Jacobi map (base point at infinity).
It asks for two families of principal-divisor relations (on verticals and on
polynomial graphs) and the Mumford representation property. -/
structure Abel.IsJac (e : Abel A) : Prop where
  vertical {K : Type} [Field K] [IsAlgClosed K] (f : R →+* K) (p : Cpt K) :
    e.app f p.flip = -e.app f p
  graph {K : Type} [Field K] [IsAlgClosed K] (f : R →+* K) (v : K[X]) :
    e.mum f (quintic K - v ^ 2) v = 0
  canonical {K : Type} [Field K] [IsAlgClosed K] (f : R →+* K) :
    Function.Bijective (fun d : Mum K => e.mum f d.u d.v)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII
