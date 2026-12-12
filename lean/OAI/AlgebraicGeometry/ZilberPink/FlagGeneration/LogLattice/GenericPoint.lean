/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.FieldTheory.IsAlgClosed.Classification
Copyright (c) 2022 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Shrinking
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.Localization.Cardinality

/-!
# Function field and generic point compatible for all plain shrinks
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Plain.Generics
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Filter

variable (E : IntermediateField ℚ ℂ) (ι : Type)

abbrev K := FractionRing (MvPolynomial ι E)

-- After TorsorFibers (in turn after OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Collision.EvalCompare).
open Cardinal in
lemma embedding [FiniteDimensional ℚ E] [Finite ι] :
    Nonempty (K E ι →ₐ[E] ℂ) := by
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  have count : #(K E ι) ≤ ℵ₀ := by
    rw [K,mk_fractionRing]
    exact MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E (K E ι)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis E ℂ
  have h : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  apply Fields.algHom_trdeg
  rw [lift_id, lift_id, ← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 h]
  exact (mk_subtype_le _).trans (count.trans h.le)

def realization [FiniteDimensional ℚ E] [Finite ι] := (embedding E ι).some

variable {E ι} (P : Plain E ι)

lemma unit : IsUnit (algebraMap (MvPolynomial ι E) (K E ι) P.poly) :=
  isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr P.ne)

def toK : P.A →+* K E ι :=
  IsLocalization.Away.lift P.poly (unit P)

lemma toK_alg (x) : toK P (P.alg x) = algebraMap _ _ x :=
  IsLocalization.Away.lift_eq P.poly (unit P) _

lemma toK_injective : Function.Injective (toK P) := by
  unfold toK IsLocalization.Away.lift
  exact (IsLocalization.lift_injective_iff _).mpr fun _ _ =>
    P.injective_alg.eq_iff.trans (IsFractionRing.injective ..).eq_iff.symm

variable [FiniteDimensional ℚ E] [Finite ι]

def generic : P.H.Pt :=
  ⟨(realization E ι).toRingHom.comp (toK P), fun a => by
    change realization E ι (toK P _) = _
    rw [← P.alg.commutes, toK_alg, ← IsScalarTower.algebraMap_apply,AlgHom.commutes]⟩

lemma generic_injective : Function.Injective (generic P) :=
  (realization E ι).injective.comp (toK_injective _)

variable {P} {Q : Plain E ι}

lemma incl_toK (a : Q.Shrinks P) :
    (toK Q).comp a.incl.ψ = toK P := by
  refine IsLocalization.ringHom_ext (Submonoid.powers P.poly) (RingHom.ext fun x => ?_)
  change toK Q (a.incl.ψ (P.alg x)) = toK P (P.alg x)
  rw [a.incl_alg,toK_alg,toK_alg]

lemma incl_generic (a : Q.Shrinks P) : a.incl.pt (generic Q) = generic P :=
  Sol.ext fun x => congrArg (realization E ι) (DFunLike.congr_fun (incl_toK a) x)

variable (E ι)

def shrinking : Filter (Plain E ι) where
  sets := {s | ∃ P, ∀ Q, Q.Shrinks P → Q ∈ s}
  univ_sets := ⟨⟨1,one_ne_zero⟩,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨P,h⟩ k; exact ⟨P,fun Q a => k (h Q a)⟩
  inter_sets := by
    rintro _ _ ⟨P,h⟩ ⟨Q,k⟩
    obtain ⟨R,b,c⟩ := P.directed Q
    exact ⟨R,fun S a => ⟨h S (a.trans b),k S (a.trans c)⟩⟩

variable {E ι}

omit [FiniteDimensional ℚ E] [Finite ι] in
lemma shrink (P : Plain E ι) : ∀ᶠ Q in shrinking E ι, Q.Shrinks P :=
  ⟨P,fun _ => id⟩

lemma spread (x : K E ι) : ∀ᶠ P in shrinking E ι, ∃ y, toK P y = x := by
  obtain ⟨⟨u,v⟩,eq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial ι E)) x
  let Q : Plain E ι := ⟨v.val, nonZeroDivisors.ne_zero v.prop⟩
  have lift : toK Q (Q.alg u * Q.inv) = x := by
    apply mul_left_inj' ((unit Q).ne_zero) |>.mp
    change x * algebraMap _ _ Q.poly = _ at eq
    rw [eq, ← toK_alg Q, ← map_mul, mul_assoc, Q.inv_mul,mul_one,toK_alg]
  filter_upwards [shrink Q] with P a
  exact ⟨_,(DFunLike.congr_fun (incl_toK a) _).trans lift⟩
