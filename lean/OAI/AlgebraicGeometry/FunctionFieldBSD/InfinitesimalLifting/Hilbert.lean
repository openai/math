module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Step
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-! # Embedded lifting criterion -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {R S : Type} [CommRing R] [CommRing S]

/-- Henselian-surjection property as used below. -/
structure Hensel (p : R →+* S) : Prop where
  surj : Function.Surjective p
  jac : RingHom.ker p ≤ Ideal.jacobson ⊥
  lift {P : Type} [CommRing P] (f : R →+* P) (sm : f.Smooth)
    (g : P →+* S) (e : g.comp f = p) :
    ∃ x : P →+* R, x.comp f = .id R ∧ p.comp x = g

def Unobstructed (p : R →+* S) {X : SchFT S} {Y : SchFT R} (i : X.X ⟶ Y.X) : Prop :=
  ∀ {B A k : Type} [CommRing B] [CommRing A] [Field k] [IsArtinianRing B] [IsLocalRing B]
    [IsArtinianRing A] [IsLocalRing A] (s : Step B A k)
    (b : R →+* B) (a : S →+* k) (_ : s.ρ.comp b = a.comp p)
    {Y' : SchFT B} (g : SFT.Cart (Sp.map b) Y' Y)
    {U : SchFT A} [Flat U.π] (j : U.X ⟶ Y'.X) [IsClosedImmersion j]
      (_ : j ≫ Y'.π = U.π ≫ Sp.map s.q)
    {Z : SchFT k} (z : SFT.Cart (Sp.map s.r) Z U) (f : SFT.Cart (Sp.map a) Z X)
      (_ : z.hom ≫ j ≫ g.hom = f.hom ≫ i),
    Liftable s.q j

class Hilbert : Prop where
  liftable {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing R]
    [IsDomain S] [IsPrincipalIdealRing S]
    {p : R →+* S} (hp : Hensel p)
    {X : SchFT S} [Flat X.π] {Y : SchFT R} [Flat Y.π] [IsProjective Y.π]
    {i : X.X ⟶ Y.X} [IsClosedImmersion i]
    (sq : i ≫ Y.π = X.π ≫ Sp.map p) (h : Unobstructed p i) : Liftable p i

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
