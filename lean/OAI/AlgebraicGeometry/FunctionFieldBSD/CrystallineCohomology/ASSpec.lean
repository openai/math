module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.PC
public import OAI.NumberTheory.Transcendence.Deep.Et.Hensel
/-!
# The Artin–Schreier sequence of a UVE
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

class AS : Prop where
  vtil_injective
    {k R : Type} [CommRing k] [CommRing R] {A : AGp (Sp k)} (U : A.UVE)
    (p : ℕ) [Fact p.Prime] (h : (p : R) = 0)
    {s t : k →+* R} (e : (fro p h).comp s = t) :
    Injective (U.vtil p h e)
  exact_pc
    {k R : Type} [CommRing k] [CommRing R] {A : AGp (Sp k)} (U : A.UVE)
    (p : ℕ) [Fact p.Prime] (h : (p : R) = 0)
    {s t : k →+* R} (e : (fro p h).comp s = t) :
    Exact (U.vtil p h e) (U.pc p h s)
  pc_surjective
    {k R : Type} [CommRing k] [CommRing R] [StrictHenselian R]
    {A : AGp (Sp k)} (U : A.UVE)
    (p : ℕ) [Fact p.Prime] (h : (p : R) = 0) (s : k →+* R) :
    Surjective (U.pc p h s)
  totality
    {k R : Type} [CommRing k] [CommRing R]
    {A : AGp (Sp k)} (U : A.UVE)
    (p : ℕ) [Fact p.Prime] (h : (p : R) = 0) (s : k →+* R)
    (v : Fin U.n → R)
    (hv : ∀ {S : Type} [CommRing S] [IsLocalRing S]
      (φ : R →+* S) (w : Fin U.n → S),
      U.pc p (fro_char φ h) (φ.comp s) (U.i _ w) = 0 →
      dotProduct w (φ ∘ v) = 0) :
    v = 0

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
