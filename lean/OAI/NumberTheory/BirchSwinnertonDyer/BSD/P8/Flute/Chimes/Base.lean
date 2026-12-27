module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic

/-!
# Hecke input for the Frobenius relation

Suppose an abelian variety has a point over the level function field.

* Require the Hecke formula on that point (up to constants).
* Require Galois invariance (again, even up to constants will do).
* Require its sums to fill the abelian variety (up to constants).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes

open Modular Common Modular.GF Modular.Auto
open Nat (Primes)

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]

abbrev via (R : Type) [CommRing R] [Algebra ℂ R] : ℚ →+* R :=
  (algebraMap ℂ R).comp (algebraMap ℚ ℂ)

variable {A : GS ℚ}

def remap (i : R →+* S) : A.pt (via R) →+ A.pt (via S) :=
  A.map i (Subsingleton.elim ..)

def konst (S : Type) [CommRing S] [Algebra ℂ S] :
    A.pt (via ℂ) →+ A.pt (via S) :=
  remap (algebraMap ℂ S)

lemma remap_remap (i : R →+* S) (j : S →+* T) (x : A.pt (via R)) :
    remap j (remap i x) = remap (j.comp i) x :=
  A.map_map ..

lemma remap_konst (i : R →ₐ[ℂ] S) (x : A.pt (via ℂ)) :
    remap i.toRingHom (konst R x) = konst S x := by
  have h : i.toRingHom.comp (algebraMap ℂ R) = _ := i.comp_algebraMap
  rw [konst, remap_remap, h, konst]

lemma konst_self (x : A.pt (via ℂ)) : konst ℂ x = x :=
  A.map_id ..

/-- Equality modulo constant points. -/
def Same (x y : A.pt (via R)) : Prop :=
  ∃ b, x = y + konst R b

/-- The point fills A by sums, after finite extension, modulo constants. -/
def Fills (x : A.pt (via R)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] (b : A.pt (via L)),
    ∃ (M : Type) (_ : Field M) (_ : Algebra ℂ M) (i : L →ₐ[ℂ] M),
      i.Finite ∧ ∃ (n : ℕ) (j : Fin n → R →ₐ[ℂ] M),
        Same (remap i.toRingHom b) (∑ k, remap (j k).toRingHom x)

variable (N : ℕ) (q : Primes)

def low (u : Fin q.val) : GQ :=
  GQ.diag 1 q.val (by simpa using q.prop.pos) * GQ.upper (N * (u.val : ℚ))

def high : GQ :=
  GQ.diag q.val 1 (by simpa using q.prop.pos)

variable {N} (B : AV ℚ)

/-- Extend to full level. -/
def widen : A.pt (via (F.levelField N)) →+ A.pt (via F) :=
  remap (F.levelField N).val.toRingHom

structure Bells (x : B.pt (via (F.levelField N))) (T D : Primes → B.Hom B) : Prop where
  fills : Fills x
  stable (σ : ℂ ≃+* ℂ) : Same (remap (F.gal σ).toRingHom (widen x)) (widen x)
  hecke (q : Primes) (h : ¬ q.val ∣ N) :
    Same ((T q).app _ (widen x))
      ((∑ u, remap (F.slash (low N q u)).toRingHom (widen x)) +
        remap (F.slash (high q)).toRingHom ((D q).app _ (widen x)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes
