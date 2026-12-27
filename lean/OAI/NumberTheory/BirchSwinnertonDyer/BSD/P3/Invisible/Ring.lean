module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Board
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Peeling one variable of a Laurent polynomial

Preliminaries including UFD and verticality of high primes.

Uses the localization/height API in the style of Mathlib's
`RingTheory.KrullDimension.Polynomial` and `RingTheory.Ideal.UFD`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Invisible.LP

variable {d : ℕ}

open Polynomial

/-- Include away from the first variable. -/
def skip : LP d →+* LP (d + 1) :=
  LP.eval (fun i => X i.succ) (fun _ _ => Commute.all ..)

lemma skip_X (i : Fin d) : skip (d := d) (X i) = X i.succ := LP.eval_X ..

def plug : Polynomial (LP d) →+* LP (d + 1) := eval₂RingHom skip (X 0).val

@[simp] lemma plug_C (r : LP d) : plug (C r) = skip r := by simp [plug]
@[simp] lemma plug_X : plug Polynomial.X = (X (0 : Fin (d + 1))).val := by simp [plug]

def down : LP (d + 1) →+* LaurentPolynomial (LP d) :=
  LP.eval (Fin.cons (LaurentPolynomial.isUnit_T 1).unit
    (fun i => Units.map LaurentPolynomial.C.toMonoidHom (X i)))
    (fun _ _ => Commute.all (_ : (LaurentPolynomial (LP d))ˣ) _)

private lemma down_skip (p : LP d) : down (skip p) = LaurentPolynomial.C p := by
  suffices down.comp skip = LaurentPolynomial.C by exact DFunLike.congr_fun this p
  exact LP.ext fun i => by simp [down, skip_X]

private lemma down_plug (p : Polynomial (LP d)) : down (plug p) = p.toLaurent := by
  suffices down.comp plug = toLaurent by exact DFunLike.congr_fun this p
  exact ringHom_ext (by simp [down_skip]) (by simp [down])

lemma plug_injective : Function.Injective (plug (d := d)) := fun _ _ h =>
  toLaurent_injective (by rw [← down_plug, ← down_plug, h])

private def up : LaurentPolynomial (LP d) →+* LP (d + 1) :=
  LaurentPolynomial.eval₂ skip (X 0)

private lemma up_down (x : LP (d + 1)) : up (down x) = x := by
  have both : (up (d := d)).comp down = RingHom.id _ := LP.ext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [down, up]
    · simp [down, up, skip_X]
  exact DFunLike.congr_fun both x

lemma clear (x : LP (d + 1)) :
    ∃ (n : ℕ) (f : Polynomial (LP d)), plug f = x * (X 0).val ^ n := by
  obtain ⟨n, p, he⟩ := LaurentPolynomial.exists_T_pow (down x)
  refine ⟨n, p, ?_⟩
  have h := congrArg up he
  rw [map_mul, up_down] at h
  simpa [up, plug] using h

local instance : Algebra (Polynomial (LP d)) (LP (d + 1)) := plug.toAlgebra

local instance : IsLocalization.Away (Polynomial.X : Polynomial (LP d)) (LP (d + 1)) where
  map_units := by
    rintro ⟨_, n, rfl⟩
    change IsUnit (plug (_ ^ n))
    simpa using (X (0 : Fin (d + 1))).isUnit.pow n
  surj x := by
    obtain ⟨n, p, e⟩ := clear x
    exact ⟨⟨p, ⟨_, n, rfl⟩⟩, by change x * plug (_ ^ n) = plug p; simp [e]⟩
  exists_of_eq := fun h => ⟨1, by rw [plug_injective h]⟩

def integral : ℤ ≃+* LP 0 :=
  RingEquiv.ofRingHom (Int.castRingHom _)
    (LP.eval Fin.elim0 (fun i => Fin.elim0 i)) (LP.ext fun i => Fin.elim0 i) (Subsingleton.elim ..)

scoped instance factorial : UniqueFactorizationMonoid (LP d) := by
  induction d with
  | zero => exact integral.toMulEquiv.uniqueFactorizationMonoid inferInstance
  | succ d _ =>
    exact UniqueFactorizationMonoid.of_isLocalization
      (Submonoid.powers (Polynomial.X : Polynomial (LP d))) _

scoped instance noeth : IsNoetherianRing (LP d) := by
  induction d with
  | zero => exact isNoetherianRing_of_ringEquiv _ integral
  | succ d _ =>
    exact IsLocalization.isNoetherianRing
      (Submonoid.powers (Polynomial.X : Polynomial (LP d))) _ inferInstance

lemma principal_zero (P : Ideal (LP 0)) : P.IsPrincipal := by
  have := IsPrincipalIdealRing.of_surjective integral.toRingHom integral.surjective
  exact IsPrincipalIdealRing.principal P

lemma principal_iff_small {R : Type*} [CommRing R] [IsNoetherianRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (P : Ideal R) [hp : P.IsPrime] :
    P.IsPrincipal ↔ P.height ≤ 1 := by
  constructor
  · intro _
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes P P
      ⟨⟨hp, le_rfl⟩, fun _ h _ => h.2⟩
  · by_cases h : P = ⊥
    · intro _; subst P; infer_instance
    · have : 1 ≤ P.height := by simpa [Order.one_le_iff_ne_zero]
      exact fun le => UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (le.antisymm this)

open scoped nonZeroDivisors

attribute [local instance] Polynomial.algebra in
private lemma horizontal {R : Type*} [CommRing R] [IsDomain R]
    (Q : Ideal R[X]) [hq : Q.IsPrime] (h : ∀ x, C x ∈ Q → x = 0) :
    Q.height ≤ 1 := by
  let S := R⁰.map C
  let B := (FractionRing R)[X]
  have hd : Disjoint (S : Set R[X]) Q := Set.disjoint_left.mpr (by
    rintro _ ⟨x, hx, rfl⟩ hm
    exact (nonZeroDivisors.ne_zero hx) (h x hm))
  have : IsLocalization S B := Polynomial.isLocalization R⁰ _
  have := IsLocalization.isPrime_of_isPrime_disjoint S B Q hq hd
  rw [← IsLocalization.height_map_of_disjoint (S := B) S Q hd, ← principal_iff_small]
  exact IsPrincipalIdealRing.principal _

/-- Nonprincipal primes meet the previous ring. -/
theorem vertical (P : Ideal (LP (d + 1))) [hp : P.IsPrime] (h : ¬ P.IsPrincipal) :
    P.comap skip ≠ (⊥ : Ideal (LP d)) := by
  intro e
  apply h
  rw [principal_iff_small, ← IsLocalization.height_under
    (Submonoid.powers (Polynomial.X : Polynomial (LP d)))]
  refine horizontal _ (fun x hx => ?_)
  change plug (C x) ∈ P at hx
  rw [plug_C] at hx
  exact e.le hx

end BSD.P3.Invisible.LP

namespace BSD.P3.Invisible.Desk

variable {d : ℕ} {R : Type*} [Ring R] (D : Desk R (d + 1))

def tail : Desk R d := D.slice (Fin.succEmb d)

lemma tail_commute {x} (hx : x ∈ (D.col 0).lane) (p : LP d) :
    Commute (D.tail.eval p) x :=
  D.slice_commute _ (fun i => Fin.succ_ne_zero i) hx _

lemma eval_skip (p : LP d) : D.eval (LP.skip p) = D.tail.eval p := by
  suffices D.eval.comp LP.skip = D.tail.eval by exact DFunLike.congr_fun this p
  exact LP.ext fun i => by simp [LP.skip_X, tail]

end BSD.P3.Invisible.Desk

namespace BSD.P3.Invisible.LP

open AddMonoidAlgebra

variable {d : ℕ} {k : Type*} [CommRing k] (f : LP d →+* k)

def oneVar : LaurentPolynomial k ≃ₐ[k] LPBase k 1 :=
  domCongr k k (AddEquiv.funUnique _ _).symm

/-- Specialize the coefficient base under the peeled variable. -/
def specialize : LP (d + 1) →+* LPBase k 1 :=
  oneVar.toRingEquiv.toRingHom.comp ((mapRingHom _ f).comp down)

lemma specialize_head : specialize f (X (0 : Fin (d + 1))) = single (Pi.single 0 1) 1 := by
  change oneVar (mapRingHom _ f (down _)) = _
  rw [show down (d := d) (X (0 : Fin (d + 1))) = single 1 1 from by simp [down]]
  rw [mapRingHom_single, oneVar, domCongr_single, map_one f]
  congr 1
  ext i
  fin_cases i
  simp

lemma specialize_skip (r : LP d) : specialize f (skip r) = single 0 (f r) := by
  change oneVar (mapRingHom _ f (down _)) = _
  rw [down_skip]
  change oneVar (mapRingHom _ f (single 0 r)) = _
  rw [mapRingHom_single, oneVar, domCongr_single, map_zero]

lemma specialize_ne {I : Ideal (LP d)} (h : ∀ x, f x = 0 → x ∈ I)
    {p : LP (d+1)} (hp : p ∉ I.map skip) : specialize f p ≠ 0 := by
  intro z
  have hz : mapRingHom _ f (down p) = 0 := oneVar.injective (by rw [map_zero]; exact z)
  apply hp
  rw [← up_down p, ← sum_coeff_single (down p), Finsupp.sum, map_sum]
  refine Ideal.sum_mem _ (fun n _ => ?_)
  rw [LaurentPolynomial.single_eq_C_mul_T, map_mul, up, LaurentPolynomial.eval₂_C]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h _ ?_))
  simpa using congrArg (fun P => P.coeff n) hz

end BSD.P3.Invisible.LP

end OAI.NumberTheory.BirchSwinnertonDyer
