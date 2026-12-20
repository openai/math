module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBLog
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Restricted
public import OAI.NumberTheory.Transcendence.Deep.Et.Hensel

/-!
# Cartier exactness (specification)

Over a ring R with single unit p-basis element we consider

    0 → A(s) → A(s') → Lie(s') → Lie(s) → 0

where s' is the Frobenius translate of s, on points we use Frobenius
(functoriality in the coefficient ring), and the other maps are
logarithmic derivative and π−J in Lie coordinates. Assuming that the
restricted operation on Lie(s') is the Frobenius of J and lie rank
is finite, this is a complex, exact at both terms of points; if the
ring is strictly henselian and A smooth, the whole sequence is exact.

We also formulate the special case for units directly on scalars.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace PB

variable {p : ℕ} [Fact p.Prime] {k R : Type} [CommRing k] [CommRing R]
    {A : AGp (Sp k)} {s s' : k →+* R}
    {t : R} (h : PB p t)
    (e : (fro p h.char).comp s = s')

def Cross (J : A.TanAt s' →ₗ[R] A.TanAt s) : Prop :=
  ∀ v, A.rpower p h.char _ v = A.tanMapPt _ e (J v)

end PB

class Cartier : Prop where
  injective
    {p : ℕ} [Fact p.Prime] {k R : Type} [CommRing k] [CommRing R]
    {A : AGp (Sp k)} {s s' : k →+* R}
    {t : R} (h : PB p t) (e : (fro p h.char).comp s = s') :
    Injective (A.mapPt _ e)
  exact_dlog
    {p : ℕ} [Fact p.Prime] {k R : Type} [CommRing k] [CommRing R]
    {A : AGp (Sp k)} {s s' : k →+* R}
    {ι : Type} [Finite ι] {t : R} (h : PB p t) (b : A.TanBasis ι)
    (e : (fro p h.char).comp s = s') :
    Exact (A.mapPt _ e) (h.dlog b e)
  C_dlog
    {p : ℕ} [Fact p.Prime] {k R : Type} [CommRing k] [CommRing R]
    {A : AGp (Sp k)} {s s' : k →+* R}
    {ι : Type} [Finite ι] {t : R} (h : PB p t) (b : A.TanBasis ι)
    (e : (fro p h.char).comp s = s')
    (J : A.TanAt s' →ₗ[R] A.TanAt s)
    (cross : h.Cross e J) (a : A.atPt s') :
    h.C b J (h.dlog b e a) = 0
  exact_C
    {p : ℕ} [Fact p.Prime] {k R : Type} [CommRing k] [CommRing R]
    {A : AGp (Sp k)} {s s' : k →+* R}
    {ι : Type} [Finite ι] {t : R} (h : PB p t) (b : A.TanBasis ι)
    (e : (fro p h.char).comp s = s')
    (J : A.TanAt s' →ₗ[R] A.TanAt s)
    (cross : h.Cross e J)
    [StrictHenselian R] [Smooth A.alg.π] :
    Exact (h.dlog b e) (h.C b J)
  surjective
    {p : ℕ} [Fact p.Prime] {k R : Type} [CommRing k] [CommRing R]
    {A : AGp (Sp k)} {s s' : k →+* R}
    {ι : Type} [Finite ι] {t : R} (h : PB p t) (b : A.TanBasis ι)
    (J : A.TanAt s' →ₗ[R] A.TanAt s)
    [StrictHenselian R] :
    Surjective (h.C b J)
  injective₁ {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {t : R} (h : PB p t) :
    Injective (fun a : Additive (Rˣ) => p • a)
  exact_dlog₁ {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {t : R} (h : PB p t) :
    Exact (fun a => p • a) h.dlog₁
  C₁_dlog₁ {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {t : R} (h : PB p t) (a : Additive (Rˣ)) :
    h.C₁ (h.dlog₁ a) = 0
  exact_C₁ {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {t : R} (h : PB p t) [StrictHenselian R] :
    Exact h.dlog₁ h.C₁
  surjective₁ {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {t : R} (h : PB p t) [StrictHenselian R] :
    Surjective h.C₁

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
