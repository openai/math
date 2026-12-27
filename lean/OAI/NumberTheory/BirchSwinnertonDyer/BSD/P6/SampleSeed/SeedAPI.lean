module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Signed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SignedImpl

/-!
# Support of a sample and its Euler data
-/

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common P4 CategoryTheory Filter
open scoped ComplexOrder

variable (Y : SampleSeed)

/-- Half-plane bound exponent. -/
@[expose] def exponent : ℝ :=
  match Y with
  | .tate => -1
  | .ell _ => -1/2
  | .rose => -1

lemma exponent_neg : Y.exponent < 0 := by cases Y <;> norm_num [exponent]

lemma compatible [h : Y.NotRose] : Y.gs.EulerCompatible Y.exponent := by
  cases Y
  · exact GS.eulerCompatible_Gm
  · exact AV.eulerCompatible _
  · exact (h.out rfl).elim

lemma good : Y.euler.Good Y.exponent := by
  cases Y with
  | tate => exact tate.compatible.good
  | ell E => exact (ell E).compatible.good
  | rose => exact Interpolation.gaussian_good

lemma real : Y.euler.IsReal := by
  cases Y with
  | tate => exact tate.compatible.isReal
  | ell E => exact (ell E).compatible.isReal
  | rose => exact Interpolation.gaussian_real

lemma map_eulerQ (p : Nat.Primes) :
    (Y.eulerQ p).map (algebraMap ℚ ℂ) = Y.euler p := by
  cases Y with
  | tate => exact tate.compatible.map_eulerQ p
  | ell E => exact (ell E).compatible.map_eulerQ p
  | rose =>
      simp only [eulerQ, euler, Interpolation.gaussian]
      split
      · simp
      · simp

open Polynomial in
lemma map_pFactor (p : Nat.Primes) (K : Type*) [Field K] [CharZero K] (n : ℤ) :
    (Y.pFactor p n : K) =
    ((Y.eulerQ p).map (algebraMap ℚ K)).reverse.eval ((p : K) ^ (-n)) := by
  -- As in GS.map_pFactor
  let j := algebraMap ℚ K
  rw [show (p : K) ^ (-n) = j ((p : ℚ)^(-n)) by rw [map_zpow₀, map_natCast]]
  have hm (P : Polynomial ℚ) : (P.map j).reverse = P.reverse.map j := by
    ext
    rw [coeff_reverse, coeff_map, coeff_map, coeff_reverse,
      natDegree_map_eq_of_injective j.injective]
  rw [hm, eval_map_apply]
  rfl

lemma cast_δ (n : ℕ) (p : Nat.Primes) : (Y.δ n p : ℂ) = Y.euler.D p n := by
  rw [δ, map_pFactor, map_eulerQ, Euler.D, ← Complex.cpow_intCast, Int.cast_neg,
    Int.cast_natCast]
  rfl

lemma δ_pos (n : ℕ) (p : Nat.Primes) : 0 < Y.δ n p := by
  have h := Y.good.D_pos Y.real (lt_of_lt_of_le Y.exponent_neg (Nat.cast_nonneg n)) p
  rw [Complex.ofReal_natCast, ← cast_δ] at h
  have hh := (Complex.pos_iff.mp h).1
  rw [Complex.ratCast_re] at hh
  exact_mod_cast hh

instance [h : Y.NotRose] : Y.gs.IsSemiAV := by
  cases Y with
  | tate => exact inferInstanceAs (GS.Gm ℚ).IsSemiAV
  | ell E => exact inferInstanceAs E.toGS.IsSemiAV
  | rose => exact (h.out rfl).elim

/-- Comparison including the Tate base. -/
@[expose] def cofIso [h : Y.NotRose] : Y.coeff ≅ Y.gs.cof := by
  cases Y
  · exact GS.Gm.cofIso
  · exact Iso.refl _
  · exact (h.out rfl).elim

lemma cofIso_tate : tate.cofIso = GS.Gm.cofIso := rfl
lemma cofIso_ell (E : EC ℚ) : (ell E).cofIso = Iso.refl _ := rfl

private def push (ℓ : Nat.Primes) : Coeff ⥤ CRep ℚ_[ℓ] (GalAbs ℚ) where
  obj V := (V.matRep ℓ).V
  map f := (f.isEquivariant.matRep ℓ).Vhom
  map_id V := CRep.hom_ext fun x => by
    change ((Coeff.Hom.matrix (𝟙 V)).castInt ℚ_[ℓ]).mulVec x = x
    rw [Coeff.id_matrix, Matrix.castInt_one, Matrix.one_mulVec]
  map_comp f g := CRep.hom_ext fun x => by
    change ((f ≫ g).matrix.castInt ℚ_[ℓ]).mulVec x =
      (g.matrix.castInt ℚ_[ℓ]).mulVec ((f.matrix.castInt ℚ_[ℓ]).mulVec x)
    rw [Matrix.mulVec_mulVec, Coeff.comp_matrix, Matrix.castInt_mul]

/-- Rational Galois comparison. -/
def realization [Y.NotRose] (ℓ : Nat.Primes) :
    (Y.coeff.matRep ℓ).V ≅ Y.gs.VpRep ℓ :=
  (push ℓ).mapIso Y.cofIso ≪≫ Y.gs.vpCofIso ℓ

lemma supports_iff (S : Finset Nat.Primes) :
    Y.Supports S ↔ ∀ q ∉ S, (Y.euler q).natDegree = Fintype.card Y.coeff.ι := by
  cases Y with
  | tate =>
    refine iff_of_true trivial fun q _ => ?_
    change ((GS.Gm ℚ).euler _).natDegree = Fintype.card Unit
    rw [GS.euler_Gm, Polynomial.natDegree_X_sub_C, Fintype.card_unit]
  | ell E =>
    change _ ↔ ∀ q ∉ S, E.degree q = Fintype.card E.cof.ι
    rw [E.card_cof]; rfl
  | rose =>
    refine forall_congr' fun q => forall_congr' fun _ => ?_
    change q.val ≠ 2 ↔ (Interpolation.gaussian q).natDegree = Fintype.card Unit
    by_cases h : q.val = 2 <;> simp [Interpolation.gaussian, h]

lemma signed_or_ell (p : Nat.Primes) :
    (∃ χ, Y.Signed p χ) ∨ ∃ E, Y = ell E := by
  exact signed_or_ell_impl p Y

variable {ℓ p : Nat.Primes}

lemma map_eulerQ_away (hℓ : ℓ ≠ p) :
    (Y.eulerQ p).map (algebraMap ℚ ℚ_[ℓ]) =
      frobPoly true (Y.coeff.matRep ℓ).V.ρ (ratPlace p) := by
  by_cases h : Y = rose
  · subst Y
    exact rose_map_eulerQ_impl p hℓ
  let : Y.NotRose := ⟨h⟩
  rw [Y.eulerQ_eq]
  exact Y.compatible.map_eulerQ_of_iso hℓ (Y.realization ℓ)

open Polynomial in
lemma euler_coeff_zero (p : Nat.Primes) : (Y.euler p).coeff 0 ≠ 0 := by
  rw [← Y.map_eulerQ, coeff_map, Ne, map_eq_zero]
  obtain ⟨ℓ,hℓ⟩ := exists_ne p
  rw [← map_eq_zero (algebraMap ℚ ℚ_[ℓ]), ← coeff_map, Y.map_eulerQ_away hℓ, frobPoly_local,
    coeff_zero_eq_eval_zero, LinearMap.eval_charpoly, map_zero, zero_sub]
  let ρ := Representation.toInvariants
    ((Y.coeff.matRep ℓ).V.ρ.comp (ratPlace p).loc.toMonoidHom)
    (localInertia (ratPlace p).Completion)
  exact isUnit_iff_ne_zero.mp ((LinearMap.isUnit_iff_isUnit_det _).mp
    (((Group.isUnit (localFrob (ratPlace p).Completion)⁻¹).map ρ).neg))

-- As in GS.EulerCompatible
lemma inertia_iff (hℓ : ℓ ≠ p) :
    (ratPlace p).inertia ≤ (Y.coeff.matRep ℓ).toCRep.ρ.ker ↔
      (Y.euler p).natDegree = Fintype.card Y.coeff.ι := by
  rw [MatRep.ker_toCRep, ← MatRep.ker_V, unram_iff_degree, ← Y.map_eulerQ_away hℓ,
    ← Y.map_eulerQ]
  rw [Polynomial.natDegree_map, Polynomial.natDegree_map]
  change _ = Module.finrank ℚ_[ℓ] (Y.coeff.ι → ℚ_[ℓ]) ↔ _
  rw [Module.finrank_fintype_fun_eq_card]

variable {Y} {S : Finset Nat.Primes} {q : Nat.Primes}

lemma Supports.inertia (h : Y.Supports S) (hq : q ∉ S) (hp : p ≠ q) :
    (ratPlace q).inertia ≤ (Y.coeff.matRep p).toCRep.ρ.ker :=
  (Y.inertia_iff hp).mpr ((Y.supports_iff S).mp h q hq)

lemma Supports.unram (h : Y.Supports S) (hq : q ∉ S) (hp : p ≠ q) (n : ℕ) :
    (ratPlace q).inertia ≤ ((Y.obj n).matRep p).toCRep.ρ.ker :=
  Y.coeff.inertia_shift n q p hp (h.inertia hq hp)

lemma Supports.det (h : Y.Supports S) (hq : q ∉ S) (hp : p ≠ q) (n : ℕ) :
    LinearMap.det (1 - ((Y.obj n).atPrime q p).V.ρ (localFrob ℚ_[q])⁻¹) =
    (Y.δ n q : ℚ_[p]) := by
  -- As in GS.EulerCompatible.det_shift
  have hu := h.inertia hq hp
  have hq' : (q : ℚ_[p]) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  rw [MatRep.ker_toCRep, ← MatRep.ker_V] at hu
  rw [δ, Y.map_pFactor, Y.map_eulerQ_away hp, frobPoly_unramified _ _ _ hu,
    eval_charpoly_reverse _ (zpow_ne_zero _ hq'), FPlace.frob_true, FPlace.arithFrob,
    ← map_inv, obj, Y.coeff.shift_geoFrob _ _ _ hp]
  rfl

lemma exists_supports (Y : SampleSeed) : ∃ S, Y.Supports S := by
  cases Y with
  | tate => exact ⟨∅, trivial⟩
  | ell E =>
    have hs : {q : Nat.Primes | E.GoodAt (ratPlace q)}ᶜ.Finite := E.eventually_goodAt
    refine ⟨hs.toFinset, fun q hq => ?_⟩
    have hg : E.GoodAt (ratPlace q) :=
      not_not.mp fun z => hq (hs.mem_toFinset.mpr z)
    obtain ⟨p,hp⟩ := exists_ne q
    let := padicComplex p
    rw [EC.degree, E.eulerCompatible.eq_map_frobPoly _ p hp, Polynomial.natDegree_map,
      (unram_iff_degree _ _).mp (E.unram_ρV _ hg p hp), GS.finrank_Vp, E.dim_eq_one, mul_one]
  | rose =>
    refine ⟨{⟨2, Nat.prime_two⟩}, fun q hq h => hq ?_⟩
    exact Finset.mem_singleton.mpr (Subtype.ext h)

lemma eventually_supports (Y : SampleSeed) : ∀ᶠ S in atTop, Y.Supports S := by
  obtain ⟨S,h⟩ := Y.exists_supports
  exact (eventually_ge_atTop S).mono fun _ => h.mono

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
