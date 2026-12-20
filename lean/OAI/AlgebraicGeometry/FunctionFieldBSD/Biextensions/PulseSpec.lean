module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Bend
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Pic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.PC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanBasis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Restricted
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.ADer
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Frobenius pulse on a biextension

For compact-support duality. A pulse gives a logarithmic derivative in
the line coordinate: with an element in the universal extension over the
first point and a differential motion of the second point, differentiate
the frame along that motion in a way fixed by the universal extension. Here
we require this when the first point lifts via Frobenius.

The tangent basis records the vector-kernel evaluation against the second
Lie algebra. In that basis, the Cartier defect on pulse is governed by the
p-curvature (the obstruction to further lifting via Verschiebung).

`PulseTheory` gives existence under fiberwise duality and PID base.
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp
open OAI.AlgebraicGeometry.FunctionFieldBSD (ADer)

variable {k : Type} [CommRing k]
  {X Y : AGp (Sp k)}

section

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {h : (p : R) = 0} {s t : k →+* R}

/-- Ordinary log derivative in the ink group. -/
def Ink.dlog (D : ADer R) (a : Ink R) : R :=
  (-a).val * D a.val

lemma pulse_fixed (f : (fro p h).comp s = t) (D : ADer R) :
    D.Fixed (Sp.pt t) := by
  subst t
  apply (Derivation.fixed_sp _).mpr
  intro x
  rw [RingHom.comp_apply, fro_apply, D.leibniz_pow]
  simp [h]

end

/-- Structure realizing evaluation in frame coordinates. -/
structure Pulse (p : ℕ) [Fact p.Prime] (B : Biext X Y) (U : X.UVE) where
  basis : Y.TanBasis (Fin U.n)
  /-- Evaluate along D. Frame given at `(Fr (U.p e), y)`. -/
  pulse {R : Type} [CommRing R] [IsLocalRing R]
    (h : (p : R) = 0) {s t : k →+* R} (f : (fro p h).comp s = t)
    (D : ADer R) (e : U.E.atPt s) (y : Y.atPt t) (a : Ink R) : R
  move {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (h : (p : R) = 0) {s t : k →+* R} (f : (fro p h).comp s = t)
    (h' : (p : S) = 0) {s' t' : k →+* S} (f' : (fro p h').comp s' = t')
    {D : ADer R} {D' : ADer S}
    (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t')
    (eqn : ∀ x, D' (φ x) = φ (D x)) (e : U.E.atPt s) (y : Y.atPt t) (a : Ink R) :
    pulse h' f' D' (U.E.mapPt φ hs e) (Y.mapPt φ ht y)
      (gap B.L φ (X.mapPt _ f (U.p.pt _ e)) y + Ink.map φ a) = φ (pulse h f D e y a)
  left {R : Type} [CommRing R] [IsLocalRing R]
    (h : (p : R) = 0) {s t : k →+* R} (f : (fro p h).comp s = t) (D : ADer R)
    (e e' : U.E.atPt s) (y : Y.atPt t) (a a' : Ink R) :
    pulse h f D (e + e') y
      (B.l (X.mapPt _ f (U.p.pt _ e)) (X.mapPt _ f (U.p.pt _ e')) y + a + a') =
      pulse h f D e y a + pulse h f D e' y a'
  right {R : Type} [CommRing R] [IsLocalRing R]
    (h : (p : R) = 0) {s t : k →+* R} (f : (fro p h).comp s = t) (D : ADer R)
    (e : U.E.atPt s) (y y' : Y.atPt t) (a a' : Ink R) :
    pulse h f D e (y + y') (B.r (X.mapPt _ f (U.p.pt _ e)) y y' + a + a') =
      pulse h f D e y a + pulse h f D e y' a'
  ink {R : Type} [CommRing R] [IsLocalRing R]
    (h : (p : R) = 0) {s t : k →+* R} (f : (fro p h).comp s = t) (D : ADer R)
    (e : U.E.atPt s) (y : Y.atPt t) (a : Ink R) (b : Ink R) :
    pulse h f D e y (a + b) = pulse h f D e y a + Ink.dlog D b
  zero_fro {R : Type} [CommRing R] [IsLocalRing R]
    (h : (p : R) = 0) {s t : k →+* R} (f : (fro p h).comp s = t) (D : ADer R)
    (e : U.E.atPt s) (y : Y.atPt s) (a : Ink R) :
    pulse h f D e (Y.mapPt _ f y) (Ink.map (fro p h) a) = 0
  vec {R : Type} [CommRing R] [IsLocalRing R]
    (h : (p : R) = 0) {s t : k →+* R} (f : (fro p h).comp s = t) (D : ADer R)
    (w : Fin U.n → R) (y : Y.atPt t) (a : Ink R) :
    pulse h f D (U.i _ w) y a = Ink.dlog D a -
      dotProduct ((fro p h) ∘ w)
        (basis.coord t (Y.dlogD _ D (pulse_fixed f D) y))
  zero_vtil {X' Y' : AGp (Sp k)} {q : (p : Γ(Sp k, ⊤)) = 0}
    (c : Cart ((Sp k).iterateFrobenius p q 1) X' X)
    (d : Cart ((Sp k).iterateFrobenius p q 1) Y' Y)
    (σ : SBend (B.base c d) B c.versch d.fr)
    {R : Type} [CommRing R] [IsLocalRing R]
    (h : (p : R) = 0) {s t : k →+* R} (f : (fro p h).comp s = t) (D : ADer R)
    (g : ((Sp k).iterateFrobenius p q 1).pt (Sp.pt s) = Sp.pt t)
    (x : X'.atPt s) (y : Y.atPt t) (a : Ink R) :
    pulse h f D (U.vtil p h f (c.pt g x)) y
      (σ.val (X'.mapPt _ f x) y + Ink.map (fro p h) a) = 0
  cartier {R : Type} [CommRing R] [IsLocalRing R]
    (h : (p : R) = 0) {s t : k →+* R} (f : (fro p h).comp s = t) (D : ADer R)
    (dp : ∀ x, D^[p] x = D x)
    (e : U.E.atPt s) (y : Y.atPt t) (a : Ink R) :
    pulse h f D e y a - D^[p-1] (pulse h f D e y a) - (pulse h f D e y a) ^ p =
      dotProduct (U.pc p h s e)
        (basis.coord t (Y.dlogD _ D (pulse_fixed f D) y)) ^ p
  pc_vec {R : Type} [CommRing R]
    (h : (p : R) = 0) {s t : k →+* R} (f : (fro p h).comp s = t)
    (w : Fin U.n → R) (v : Y.TanAt t) :
    dotProduct (U.pc p h s (U.i _ w)) (basis.coord t v) =
      dotProduct ((fro p h) ∘ w) (basis.coord t v) -
      dotProduct w (basis.coord s ((HomOver.versch Y p h f).tanPt v))
  rpower {R : Type} [CommRing R]
    (h : (p : R) = 0) {s t : k →+* R} (f : (fro p h).comp s = t)
    (v : Y.TanAt s) :
    Y.rpower p h _ v = (HomOver.versch Y p h f).tanPt (Y.tanMapPt _ f v)

class PulseTheory : Prop where
  exists_pulse
    {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]
    {X Y : AGp (Sp k)} (B : Biext X Y) (U : X.UVE)
    (dual : DualPair X Y B.pic)
    (p : ℕ) [Fact p.Prime] (hk : (p : k) = 0) :
    Nonempty (Pulse p B U)

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
