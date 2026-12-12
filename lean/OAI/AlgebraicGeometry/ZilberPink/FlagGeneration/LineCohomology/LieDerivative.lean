module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FiberConnection

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Wind

Logarithmic coordinate motions; relative Lie derivative including
the factor for writing forms in dz/g.
Also exists_legendre operators:

* Qx (weightedSectionDerivative) represents δ(Px) as note.
* Δx (weightedFormDerivative) represents gδ(note x) as note.
* MD x represents g∂z(note x) as note.
* g Lie x = Δx + MD(kx).
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
section
variable {R : Type} [CommRing R]

lemma dz_toLaurent (p : R[X]) : dz p.toLaurent = (derivative p).toLaurent := by
  apply cf_ext; intro k; rw [cf_dz]
  by_cases h : k < 0
  · rw [cf_toLaurent_neg h]
    by_cases e : k+1 < 0
    · rw [cf_toLaurent_neg e,mul_zero]
    · rw [show k+1 = 0 by omega,Int.cast_zero,zero_mul]
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
    rw [← Nat.cast_add_one,cf_toLaurent,cf_toLaurent,coeff_derivative]
    push_cast; ring

end

open Matrix
section
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
  {n : Type} [Fintype n] [DecidableEq n]

def LaurentComplex.MD (U : LaurentComplex R d n) : Col n R →ₗ[R] Col n R :=
  U.D - dz U.g • LinearMap.id

lemma LaurentComplex.MD_eq (U : LaurentComplex R d n) (x) :
    U.MD x = U.D x - dz U.g • x := rfl

lemma LaurentComplex.map_MD (U : LaurentComplex R d n) (φ : R →+* S) (x) :
    carry (lmap φ) (U.MD x) = (U.map φ).MD (carry (lmap φ) x) := by
  rw [MD_eq,MD_eq,map_sub,carry_smul,lmap_dz,carry_D]; rfl

end
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
open Geometry

def drift (B : BoundaryPair E ι) (i : Option ι) : LP B.A →+ LP B.A where
  toFun := AddMonoidAlgebra.map ((fac B i • (B.partialD i)).toLinearMap.toAddMonoidHom)
  map_zero' := by simp
  map_add' := AddMonoidAlgebra.map_add _

def driftCol (B : BoundaryPair E ι) (i : Option ι) : Col n B.A →+ Col n B.A where
  toFun x := drift B i ∘ x
  map_zero' := funext fun _ => map_zero (drift _ _)
  map_add' _ _ := funext fun _ => map_add (drift _ _) _ _

variable (i : Option ι)

section
omit [Fintype ι]
lemma cf_drift (a) (f : LP B.A) :
    cf a (drift B i f) = fac B i * B.partialD i (cf a f) := rfl

lemma drift_term (x) (j) :
    drift B i (C x * T j) = C (fac B i * B.partialD i x) * T j := by
  apply cf_ext; intro
  rw [cf_drift,cf_mul_T,cf_mul_T,cf_C,cf_C]
  split
  · rfl
  · rw [map_zero,mul_zero]

lemma drift_bound {d f k} (h : Bound d f k) : Bound d (drift B i f) k := by
  intro a e; rw [cf_drift,h a e,map_zero,mul_zero]

omit [Fintype n] in
lemma drift_peg (j : n) (k) : driftCol B i (peg k j) = 0 := by
  funext a; apply cf_ext; intro b
  change cf _ (drift B i (peg k j a)) = cf _ 0
  simp only [peg_apply,cf_drift,map_zero]
  split
  · rw [cf_T]; split <;> simp
  · simp
end

abbrev puff (G : Geometry B) (i : Option ι) := (G.k i).toLaurent

def logDirection : Matrix n n (LP B.A) :=
  C (fac B i) • (L.K.num (some i)).map toLaurent

def weightedSectionDerivative : Col n B.A →+ Col n B.A where
  toFun x := L.laurentComplex.g • driftCol B i x + L.logDirection i *ᵥ x
  map_zero' := by simp
  map_add' _ _ := by rw [map_add,smul_add,mulVec_add,add_add_add_comm]

def weightedFormDerivative (x) := L.weightedSectionDerivative i x - drift B i L.laurentComplex.g • x

def verticalCorrection : Matrix n n (LP B.A) := .of fun a b =>
  ((Polynomial.C (fac B i) * L.K.num (some i) a b + G.k i * L.K.num none a b)
    /ₘ G.poly).toLaurent

def fold (G : Geometry B) (i : Option ι) : LP B.A :=
  ((LaurentPolynomial.trunc (drift B i G.poly.toLaurent) + G.k i * derivative G.poly)
    /ₘ G.poly).toLaurent

def wind (x : Col n B.A) : Col n B.A :=
  driftCol B i x + dzCol (puff G i • x) + L.verticalCorrection i *ᵥ x - fold G i • x

lemma weightedSectionDerivative_eq (x) :
    L.weightedSectionDerivative i x = L.laurentComplex.g • driftCol B i x + L.logDirection i *ᵥ x := rfl

lemma wind_plus {x} (hx : Plus x) : Plus (L.wind i x) :=
  (((show Plus (driftCol B i x) from fun j => drift_bound i (hx j)).add
    (hx.scale (Bound.toLaurent _)).dz_plus).add
      (hx.mulVec_plus fun _ _ => Bound.toLaurent _)).sub (hx.scale (Bound.toLaurent _))

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

lemma divide {x} (d : G.poly ∣ x) :
    L.laurentComplex.g * (x /ₘ G.poly).toLaurent = x.toLaurent := by
  rw [show L.laurentComplex.g = G.poly.toLaurent from rfl, ← map_mul]
  congr 1
  have e := modByMonic_add_div x G.poly
  rwa [(modByMonic_eq_zero_iff_dvd h.geom.monic).mpr d,zero_add] at e

lemma fold_eq :
    L.laurentComplex.g * fold G i = drift B i L.laurentComplex.g + puff G i * dz L.laurentComplex.g := by
  obtain ⟨x,c,d⟩ := h.geom.lift i
  have e : LaurentPolynomial.trunc (drift B i G.poly.toLaurent) = x :=
    Polynomial.ext fun j => by rw [coeff_truncLP,cf_drift,cf_toLaurent,c]
  rw [fold,e,h.divide d,map_add,map_mul,← dz_toLaurent,← e,
    (drift_bound i (Bound.toLaurent _)).from_trunc]; rfl

lemma verticalCorrection_eq :
    L.laurentComplex.g • L.verticalCorrection i = L.logDirection i + puff G i • L.laurentComplex.N := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.smul_apply,verticalCorrection,of_apply,smul_eq_mul,
    h.divide (h.lift i a b),map_add,map_mul,map_mul,toLaurent_C]; rfl

lemma wind_eq (x) :
    L.laurentComplex.g • L.wind i x = L.weightedFormDerivative i x + L.laurentComplex.MD (puff G i • x) := by
  rw [wind, smul_sub,smul_add,smul_add, ← smul_mulVec,h.verticalCorrection_eq,add_mulVec,smul_mulVec,
    smul_smul,h.fold_eq,weightedFormDerivative,weightedSectionDerivative_eq,LaurentComplex.MD_eq,LaurentComplex.D_eq,mulVec_smul,
    smul_smul,mul_comm (puff G i), add_smul]
  abel
