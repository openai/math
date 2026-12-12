/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.RingTheory.Polynomial.GaussLemma
Copyright (c) 2020 Aaron Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PuncturedLine
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Making a strip divisor étale

Uses related argument of OAI.NumberTheory.Transcendence.Geo.An.IntegralFunction on
passing to squarefree part.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Polynomial

variable {R S : Type} [CommRing R] [CommRing S]

lemma result_map [Nontrivial S] {p : R[X]} (hp : p.Monic) (φ : R →+* S) (q : R[X]) :
    (p.map φ).resultant (q.map φ) = φ (p.resultant q) := by
  rw [← resultant_map_map, ← hp.natDegree_map φ]

  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (p := q) (f := φ))
  rw [hk, resultant_add_right_deg _ _ _ _ _ le_rfl, (hp.map φ).coeff_natDegree, one_pow, one_mul]

def branch (p : R[X]) : R := p.resultant (derivative p)

lemma branch_unit {p : R[X]} (hp : p.Monic) : IsUnit (branch p) ↔ p.Separable :=
  isUnit_resultant_iff_isCoprime hp

lemma branch_map [Nontrivial S] {p : R[X]} (hp : p.Monic) (φ : R →+* S) :
    branch (p.map φ) = φ (branch p) := by
  rw [branch, derivative_map, result_map hp]; rfl

private lemma radical [IsDomain R] [IsIntegrallyClosed R] [Algebra ℚ R]
    {p : R[X]} (hp : p.Monic) :
    ∃ (q : R[X]) (n : ℕ), q.Monic ∧ branch q ≠ 0 ∧ q ∣ p ∧ p ∣ q^n := by
  classical
  let φ := algebraMap R (FractionRing R)
  have : CharZero (FractionRing R) :=
    charZero_of_injective_ringHom ((algebraMap R (FractionRing R)).comp (algebraMap ℚ R)).injective
  obtain ⟨r,n,s,h,H⟩ := exists_squarefree_dvd_pow_of_ne_zero (hp.map φ).ne_zero
  have m := monic_normalize (ne_zero_of_dvd_ne_zero (hp.map φ).ne_zero h)
  have sep : (normalize r).Separable :=
    PerfectField.separable_iff_squarefree.mpr
      (s.squarefree_of_dvd (associated_normalize r).symm.dvd)
  obtain ⟨q,e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd _ hp (normalize_dvd_iff.mpr h)
  rw [m.leadingCoeff,C_1,mul_one] at e
  have inj := IsFractionRing.injective R (FractionRing R)
  have mq : q.Monic := inj (by rw [map_one, ← leadingCoeff_map_of_injective inj, e, m.leadingCoeff])
  refine ⟨q,n,mq, ?_, hp.dvd_of_fraction_map_dvd_fraction_map mq
    (e.symm ▸ normalize_dvd_iff.mpr h), ?_⟩
  · intro z
    exact ((branch_unit m).mpr sep).ne_zero (by rw [← e,branch_map mq,z,map_zero])
  · refine (mq.pow n).dvd_of_fraction_map_dvd_fraction_map (K := FractionRing R) hp ?_
    rw [Polynomial.map_pow,e]
    exact H.trans (associated_normalize r).pow_pow.dvd

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {P : Plain E ι}

omit [FiniteDimensional ℚ E] [Finite ι] in
private theorem intClosed : IsIntegrallyClosed P.A :=
  isIntegrallyClosed_of_isLocalization _ _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero P.ne))

private lemma eval₀ {p q : R[X]} {n : ℕ} (h : q ∣ p) (hp : p ∣ q ^ n)
    (φ : R →+* ℂ) (z : ℂ) :
    (q.map φ).eval z ≠ 0 ↔ (p.map φ).eval z ≠ 0 := by
  let f := eval₂RingHom φ z
  rw [← eval₂_eq_eval_map, ← eval₂_eq_eval_map]
  change f q ≠ 0 ↔ f p ≠ 0
  exact ⟨fun hq => ne_zero_of_dvd_ne_zero (pow_ne_zero n hq) (by
    rw [← map_pow]; exact _root_.map_dvd f hp),
    fun hq => ne_zero_of_dvd_ne_zero hq (_root_.map_dvd f h)⟩

private theorem exists_monic (B : P.Strip) :
    ∃ (Q : Plain E ι) (a : Q.Shrinks P) (F : Q.Strip),
      F.poly.Monic ∧
        ∀ s z, F.Good s z ↔ B.Good (a.incl.pt s) z := by
  obtain ⟨Q,a,h⟩ := Plain.exists_unit (leadingCoeff_ne_zero.mpr B.ne)
  let p := B.poly.map a.incl.ψ * C h.unit⁻¹.val
  have m : p.Monic := by
    unfold p Monic
    rw [leadingCoeff_mul_C_of_isUnit (Units.isUnit _),
      leadingCoeff_map_of_injective a.incl_injective, h.mul_val_inv]
  refine ⟨Q,a,⟨_,m.ne_zero⟩,m,fun t z => ?_⟩
  change (p.map t.toRingHom).eval z ≠ 0 ↔ _
  unfold p
  rw [Polynomial.map_mul, eval_mul, mul_ne_zero_iff,map_C,eval_C,
    and_iff_left (((Units.isUnit _).map _).ne_zero),Polynomial.map_map]
  rfl

theorem exists_sep (B : P.Strip) :
    ∃ (Q : Plain E ι) (a : Q.Shrinks P) (F : Q.Strip),
      F.poly.Monic ∧ F.poly.Separable ∧
        ∀ s z, F.Good s z ↔ B.Good (a.incl.pt s) z := by
  obtain ⟨Q,a,T₀,m,w⟩ := exists_monic B
  have : IsIntegrallyClosed Q.A := intClosed
  obtain ⟨f,n,mf,s,d,g⟩ := radical m
  obtain ⟨T,b,u⟩ := Plain.exists_unit s
  have mm := mf.map b.incl.ψ
  have sep : (f.map b.incl.ψ).Separable := (branch_unit mm).mp (by rw [branch_map mf]; exact u)
  refine ⟨T,b.trans a,⟨_,mm.ne_zero⟩, mm,sep,fun t z => ?_⟩
  change ((f.map b.incl.ψ).map t.toRingHom).eval z ≠ 0 ↔ _
  rw [Polynomial.map_map,eval₀ d g]
  change T₀.Good (b.incl.pt t) z ↔ _
  simp only [b.incl_trans a, Hom.comp_pt,ContinuousMap.comp_apply]
  exact w ..
