module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Frobenius and Euler differentiation

On series, `σ`: act on coefficients and expand. On an end `v`, differentiation
means Euler differentiation with sign given by the change of variable.

Credit: the proof of `Lσ_frobenius` and auxiliary lemma are adapted (modified)
from OAI.NumberTheory.Transcendence.MumfordTate.F.Align; the local Euler calculation from
OAI.NumberTheory.Transcendence.Curves.Cover.Different.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
open LaurentSeries

section Frobenius

variable (p : ℕ)

def Gσ (f : R →+* S) : LaurentPolynomial R →+* LaurentPolynomial S :=
  (AddMonoidAlgebra.mapDomainRingHom S (AddMonoidHom.mulLeft (p:ℤ))).comp (Gmap f)

lemma Gσ_single (f : R →+* S) (i : ℤ) (x : R) :
    Gσ p f (AddMonoidAlgebra.single i x) =
    AddMonoidAlgebra.single (p * i) (f x) := by
  rw [Gσ, RingHom.comp_apply, Gmap_single]
  exact AddMonoidAlgebra.mapDomain_single

variable [NeZero p]

def Lσ (f : R →+* S) : LaurentSeries R →+* LaurentSeries S :=
  (expand ⟨p, Nat.pos_of_neZero p⟩).toRingHom.comp (Lmap f)

lemma coeff_Lσ (f : R →+* S) (x : LaurentSeries R) (i : ℤ) :
    (Lσ p f x).coeff i = if (p:ℤ) ∣ i then f (x.coeff (i/p)) else 0 :=
  coeff_expand _ (Lmap f x) i

lemma coeff_Lσ_mul (f : R →+* S) (x : LaurentSeries R) (i : ℤ) :
    (Lσ p f x).coeff (p*i) = f (x.coeff i) :=
  coeff_expand_mul _ (Lmap f x) i

lemma Lσ_single (f : R →+* S) (i : ℤ) (x : R) :
    Lσ p f (HahnSeries.single i x) = HahnSeries.single (p*i) (f x) := by
  rw [Lσ, RingHom.comp_apply, Lmap_single]
  exact expand_single ..

lemma Lσ_order (f : R →+* S) {x : LaurentSeries R} {j : ℤ} (h : HasOrder x j) :
    HasOrder (Lσ p f x) (p * j) := by
  rw [Lσ, Lmap_eq]; exact (h.mapHom f).expand _

lemma ι_Gσ (f : R →+* S) (v : Bool) (x : LaurentPolynomial R) :
    ι v (Gσ p f x) = Lσ p f (ι v x) := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | C_mul_T =>
    rw [← LaurentPolynomial.single_eq_C_mul_T,
      Gσ_single, ι_single, ι_single, Lσ_single, mul_left_comm]

lemma coeff_Gσ (f : R →+* S) (x : LaurentPolynomial R) (i : ℤ) :
    (Gσ p f x).coeff i = if (p:ℤ) ∣ i then f (x.coeff (i/p)) else 0 := by
  simpa only [coeff_ι, coeff_Lσ, sgn, one_mul] using
    congrArg (fun z => z.coeff i) (ι_Gσ p f false x)

lemma coeff_Gσ_mul (f : R →+* S) (x : LaurentPolynomial R) (i : ℤ) :
    (Gσ p f x).coeff (p*i) = f (x.coeff i) := by
  simpa only [coeff_ι, coeff_Lσ_mul, sgn, one_mul] using
    congrArg (fun z => z.coeff (p*i)) (ι_Gσ p f false x)

variable {U : Type*} [CommRing U]

lemma Lmap_σ {f : R →+* S} {g : T →+* U} {r : R →+* T} {s : S →+* U}
    (h : ∀ a, s (f a) = g (r a)) (x : LaurentSeries R) :
    Lmap s (Lσ p f x) = Lσ p g (Lmap r x) := by
  ext i; rw [coeff_Lmap, coeff_Lσ, coeff_Lσ]; split
  · rw [h, coeff_Lmap]
  · rw [map_zero]

lemma Gmap_σ {f : R →+* S} {g : T →+* U} {r : R →+* T} {s : S →+* U}
    (h : ∀ a, s (f a) = g (r a)) (x : LaurentPolynomial R) :
    Gmap s (Gσ p f x) = Gσ p g (Gmap r x) := by
  ext i; rw [coeff_Gmap, coeff_Gσ, coeff_Gσ]; split
  · rw [h, coeff_Gmap]
  · rw [map_zero]

end Frobenius

open HahnSeries
lemma approx_single (x : R⸨X⸩) (n : ℤ) :
    HasOrder (x - ∑ i ∈ Finset.Ico x.order n, single i (x.coeff i)) n := by
  rw [hasOrder_iff]
  intro j hj
  rw [coeff_sub, coeff_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [Ne.symm h]
  · intro h
    have : j < x.order := lt_of_not_ge (fun h' => h (Finset.mem_Ico.mpr ⟨h', hj⟩))
    simp [coeff_eq_zero_of_lt_order this]

private lemma expand_frobenius (p : ℕ) [Fact p.Prime] [CharP R p] (x : R⸨X⸩) :
    expand ⟨p, (Fact.out : p.Prime).pos⟩ (mapHom (frobenius R p) x) = x ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let q : ℕ+ := ⟨p, hp⟩
  let F := (expand q).toRingHom.comp (mapHom (frobenius R p))
  let G := frobenius R⸨X⸩ p
  change F x = G x
  refine sub_eq_zero.mp (eq_zero_of_forall_hasOrder (fun n => ?_))
  let m := max n 0
  let t := ∑ i ∈ Finset.Ico x.order m, single i (x.coeff i)
  have he : F t = G t := by
    dsimp only [t]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change expand q (mapHom _ _) = _ ^ p
    rw [mapHom_single, expand_single, single_pow, nsmul_eq_mul]
    rfl
  have h₁ : HasOrder (x-t) m := approx_single x m
  have hF : HasOrder (F (x-t)) ((p:ℤ)*m) := (h₁.mapHom _).expand _
  have hG : HasOrder (G (x-t)) ((p:ℤ)*m) := h₁.pow p
  have := hF.sub hG
  rw [map_sub, map_sub, he, sub_sub_sub_cancel_right] at this
  exact this.mono ((le_max_left n 0).trans (le_mul_of_one_le_left
    (le_max_right ..) (by omega)))


lemma Lσ_frobenius (p : ℕ) [Fact p.Prime] [CharP R p] (x : LaurentSeries R) :
    Lσ p (frobenius R p) x = x ^ p := by
  rw [Lσ, Lmap_eq]; exact expand_frobenius p x

lemma Gσ_frobenius (p : ℕ) [Fact p.Prime] [CharP R p] (x : LaurentPolynomial R) :
    Gσ p (frobenius R p) x = x ^ p := by
  apply ι_injective false; rw [ι_Gσ, Lσ_frobenius, map_pow]

def LδAux (v : Bool) : LaurentSeries R →+ LaurentSeries R where
  toFun x := mkOfBound (fun i => (↑(sgn v * i):R) * x.coeff i) x.order
    (fun _ hi => by rw [(hasOrder_order x).coeff_eq_zero hi, mul_zero])
  map_zero' := by ext; rw [coeff_mkOfBound, coeff_zero, mul_zero]
  map_add' x y := by
    ext; simp only [coeff_add, coeff_mkOfBound, mul_add]

lemma coeff_LδAux (v : Bool) (x : LaurentSeries R) (i : ℤ) :
    (LδAux v x).coeff i = (↑(sgn v * i):R) * x.coeff i := rfl

lemma LδAux_order (v : Bool) {x : LaurentSeries R} {j : ℤ} (h : HasOrder x j) :
    HasOrder (LδAux v x) j :=
  hasOrder_iff.mpr fun _ hi => by rw [coeff_LδAux, h.coeff_eq_zero hi, mul_zero]

def Lδ (v : Bool) : Derivation ℤ (LaurentSeries R) (LaurentSeries R) :=
  Derivation.mk' (LδAux v).toIntLinearMap (by
    intro x y
    change LδAux v (x*y) = x * LδAux v y + y * LδAux v x
    ext i
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    rw [coeff_LδAux, coeff_add, mul_comm y, hx.coeff_mul hy,
      hx.coeff_mul (LδAux_order v hy), (LδAux_order v hx).coeff_mul hy,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_LδAux, coeff_LδAux, mul_sub, Int.cast_sub]
    ring)

lemma coeff_Lδ (v : Bool) (x : LaurentSeries R) (i : ℤ) :
    (Lδ v x).coeff i = (↑(sgn v * i):R) * x.coeff i := rfl

lemma Lδ_order (v : Bool) {x : LaurentSeries R} {j : ℤ} (h : HasOrder x j) :
    HasOrder (Lδ v x) j := LδAux_order v h

def GδAux : LaurentPolynomial R →+ LaurentPolynomial R where
  toFun x := AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset x.coeff.support (fun i => i * x.coeff i) (fun i h =>
      Finsupp.mem_support_iff.mpr (fun e => h (by rw [e, mul_zero])))
  map_zero' := by ext i; exact mul_zero (i:R)
  map_add' x y := by ext i; exact mul_add (i:R) (x.coeff i) (y.coeff i)

lemma ι_GδAux (v : Bool) (x : LaurentPolynomial R) :
    ι v (GδAux x) = Lδ v (ι v x) := by
  ext; rw [coeff_ι, coeff_Lδ, coeff_ι]; rfl

def Gδ : Derivation ℤ (LaurentPolynomial R) (LaurentPolynomial R) :=
  Derivation.mk' GδAux.toIntLinearMap (by
    intro x y
    change GδAux (x*y) = x * GδAux y + y * GδAux x
    apply ι_injective false
    simp only [map_add, map_mul, ι_GδAux, Derivation.leibniz, smul_eq_mul])

lemma ι_Gδ (v : Bool) (x : LaurentPolynomial R) : ι v (Gδ x) = Lδ v (ι v x) := ι_GδAux ..

lemma coeff_Gδ (x : LaurentPolynomial R) (i : ℤ) :
    (Gδ x).coeff i = i * x.coeff i := rfl

lemma Lmap_δ (v : Bool) (f : R →+* S) (x : LaurentSeries R) :
    Lmap f (Lδ v x) = Lδ v (Lmap f x) := by
  ext; rw [coeff_Lmap, coeff_Lδ, coeff_Lδ, map_mul, map_intCast, coeff_Lmap]
lemma Gmap_δ (f : R →+* S) (x : LaurentPolynomial R) :
    Gmap f (Gδ x) = Gδ (Gmap f x) := by
  ext; rw [coeff_Gmap, coeff_Gδ, coeff_Gδ, map_mul, map_intCast, coeff_Gmap]

lemma coeff_natMul_L (n : ℕ) (x : LaurentSeries R) (i : ℤ) :
    (n * x).coeff i = n * x.coeff i := by
  simp only [← nsmul_eq_mul, coeff_smul]

lemma Lδ_σ (p : ℕ) [NeZero p] (v : Bool) (f : R →+* S) (x : LaurentSeries R) :
    Lδ v (Lσ p f x) = p * Lσ p f (Lδ v x) := by
  ext i
  rw [coeff_Lδ, coeff_natMul_L]
  by_cases h : (p:ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := h
    rw [coeff_Lσ_mul, coeff_Lσ_mul, coeff_Lδ, map_mul, map_intCast, mul_left_comm (sgn v),
      Int.cast_mul, Int.cast_natCast, mul_assoc]
  · simp [coeff_Lσ, h]

lemma Gδ_σ (p : ℕ) [NeZero p] (f : R →+* S) (x : LaurentPolynomial R) :
    Gδ (Gσ p f x) = p * Gσ p f (Gδ x) := by
  apply ι_injective false
  simp only [ι_Gδ, ι_Gσ, map_mul, map_natCast, Lδ_σ]

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
