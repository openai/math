module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Conventions for fields and places

After `[Field K] [NumberField K]` (for `K : Type`) add `[Places K]`.
This fixes concrete choices of types and algebra structures for the completions.

* `OAI.NumberTheory.BirchSwinnertonDyer.BSD.GalAbs K`: absolute Galois group, using `AlgebraicClosure K`.
* `OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace K`, `OAI.NumberTheory.BirchSwinnertonDyer.BSD.IPlace K`, `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place K`: finite places,
  infinite places and all places.
* `v.Completion`: completion. At a finite place the norm extends the one
  on `ℚ_[v.p]`. At complex places it's the complex modulus, not modulus-squared.
  **Remember multiplicities (local degrees) for the product formula.**
* Our instance on ℚ uses finite places `Nat.Primes`, infinite places `Unit`,
  completions `ℚ_[p]` and `ℝ` respectively. Do not use a generic variable
  `[Places ℚ]`—avoid diamonds with this instance and `DivisionRing.toRatAlgebra`.

See also `OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois` (prolongations, inertia and Frobenius),
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical` (existence of `Places K`).
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open IsDedekindDomain NumberField

namespace BSD

/-- Absolute Galois group with the Krull topology. We use
the expanded `AlgEquiv` presentation (rather than `Field.absoluteGaloisGroup`). -/
abbrev GalAbs (K : Type*) [Field K] := Gal(AlgebraicClosure K/K)

/-- For us a (nonarchimedean) local field has characteristic zero.
When we work over a fixed `ℚ_[p]` we can add `[NormedAlgebra ℚ_[p] F]`. -/
class LocalFld (F : Type*) [NontriviallyNormedField F] : Prop
    extends IsUltrametricDist F, ProperSpace F, CharZero F

instance (p : ℕ) [Fact p.Prime] : LocalFld ℚ_[p] where

/-- Model of a finite-place completion. -/
structure FiniteModel where
  F : Type
  [field : NontriviallyNormedField F]
  [isLocal : LocalFld F]
  p : Nat.Primes
  [normed : NormedAlgebra ℚ_[p] F]
  [finiteDimensional : FiniteDimensional ℚ_[p] F]

/-- Model of an infinite-place completion. -/
structure InfiniteModel where
  F : Type
  [field : RCLike F]

attribute [instance] FiniteModel.field FiniteModel.isLocal FiniteModel.normed
  FiniteModel.finiteDimensional
namespace InfiniteModel
variable (M : InfiniteModel)

instance : NontriviallyNormedField M.F := letI := M.field; inferInstance
instance : NormedAlgebra ℝ M.F := letI := M.field; inferInstance
instance : ProperSpace M.F := by let := M.field; infer_instance
instance : FiniteDimensional ℝ M.F := by let := M.field; infer_instance
instance : CharZero M.F := by let := M.field; infer_instance

end InfiniteModel

/-- Underlying field (both finite and infinite). Internal implementation:
selecting one algebra instance on *all* places makes the `Algebra ℚ` instance
definitional on a variable place of ℚ, not just an explicit constructor. -/
structure CompletionModel where
  F : Type
  [field : NontriviallyNormedField F]
  [proper : ProperSpace F]
  [charZero : CharZero F]

attribute [instance] CompletionModel.field CompletionModel.proper CompletionModel.charZero

abbrev models {A B : Type} (f : A → FiniteModel) (g : B → InfiniteModel) :
    A ⊕ B → CompletionModel
  | .inl i => { F := (f i).F }
  | .inr i => { F := (g i).F }

/-- Choices of place labels and models for completions. -/
class Places (K : Type) [Field K] [NumberField K] where
  fin : Type
  prime : fin ≃ HeightOneSpectrum (𝓞 K)
  finiteModel : fin → FiniteModel
  inf : Type
  arch : inf ≃ InfinitePlace K
  infiniteModel : inf → InfiniteModel
  q : fin → ℕ
  q_spec (i) : q i = Ideal.absNorm (prime i).asIdeal
  alg (w : fin ⊕ inf) : Algebra K (models finiteModel infiniteModel w).F
  dense (w : fin ⊕ inf) : DenseRange (alg w).algebraMap
  finite_spec (i : fin) (x : K) :
    ‖(alg (.inl i)).algebraMap x‖ ≤ 1 ↔ (prime i).valuation K x ≤ 1
  infinite_spec (i : inf) (x : K) :
    ‖(alg (.inr i)).algebraMap x‖ = arch i x

/-- Finite places. -/
abbrev FPlace (K : Type) [Field K] [NumberField K] [Places K] := Places.fin K

/-- Infinite places. -/
abbrev IPlace (K : Type) [Field K] [NumberField K] [Places K] := Places.inf K

namespace FPlace
variable {K : Type} [Field K] [NumberField K] [Places K]

def equivPrime : FPlace K ≃ HeightOneSpectrum (𝓞 K) := Places.prime

def toPrime (v : FPlace K) : HeightOneSpectrum (𝓞 K) := equivPrime v

abbrev asIdeal (v : FPlace K) : Ideal (𝓞 K) := v.toPrime.asIdeal

abbrev Completion (v : FPlace K) := (Places.finiteModel v).F

instance (v : FPlace K) : Algebra K v.Completion :=
  Places.alg (.inl v)

lemma dense (v : FPlace K) : DenseRange (algebraMap K v.Completion) :=
  Places.dense (.inl v)

lemma norm_le_one_iff (v : FPlace K) (x : K) :
    ‖algebraMap K v.Completion x‖ ≤ 1 ↔ v.toPrime.valuation K x ≤ 1 :=
  Places.finite_spec v x

/-- Residue characteristic. -/
abbrev p (v : FPlace K) : Nat.Primes := (Places.finiteModel v).p

/-- Residue field cardinality. -/
abbrev q (v : FPlace K) : ℕ := Places.q v

lemma q_eq (v : FPlace K) : v.q = Ideal.absNorm v.asIdeal := Places.q_spec v

lemma one_lt_q (v : FPlace K) : 1 < v.q :=
  v.q_eq.symm ▸ NumberField.HeightOneSpectrum.one_lt_absNorm v.toPrime

lemma q_pos (v : FPlace K) : 0 < v.q := Nat.zero_lt_one.trans v.one_lt_q

instance (v : FPlace K) : NeZero v.q := ⟨v.q_pos.ne'⟩

def localDegree (v : FPlace K) : ℕ := Module.finrank ℚ_[v.p] v.Completion

/-- Restriction to a subfield. -/
def below (E : Type) [Field E] [NumberField E] [Places E] [Algebra E K]
    (v : FPlace K) : FPlace E :=
  equivPrime.symm (v.toPrime.under (𝓞 E))

end FPlace

namespace IPlace
variable {K : Type} [Field K] [NumberField K] [Places K]

def equivInfinite : IPlace K ≃ InfinitePlace K := Places.arch

def toInfinite (v : IPlace K) : InfinitePlace K := equivInfinite v

abbrev Completion (v : IPlace K) := (Places.infiniteModel v).F

/-- Use as `letI := v.rclike` (the semiOutParam prevents
registering a global instance). -/
@[instance_reducible]
def rclike (v : IPlace K) : RCLike v.Completion := (Places.infiniteModel v).field

instance (v : IPlace K) : Algebra K v.Completion :=
  Places.alg (.inr v)

lemma dense (v : IPlace K) : DenseRange (algebraMap K v.Completion) :=
  Places.dense (.inr v)

lemma norm_eq (v : IPlace K) (x : K) :
    ‖algebraMap K v.Completion x‖ = v.toInfinite x :=
  Places.infinite_spec v x

def localDegree (v : IPlace K) : ℕ := Module.finrank ℝ v.Completion

instance : Finite (IPlace K) := Finite.of_equiv _ equivInfinite.symm

/-- Restriction to a subfield. -/
def below (E : Type) [Field E] [NumberField E] [Places E] [Algebra E K]
    (v : IPlace K) : IPlace E :=
  equivInfinite.symm (v.toInfinite.comap (algebraMap E K))

end IPlace

/-- A place. -/
inductive Place (K : Type) [Field K] [NumberField K] [Places K] where
| finite : FPlace K → Place K
| infinite : IPlace K → Place K

namespace Place
variable {K : Type} [Field K] [NumberField K] [Places K]

abbrev toSum : Place K → FPlace K ⊕ IPlace K
  | .finite v => .inl v
  | .infinite v => .inr v

abbrev Completion (v : Place K) :=
  (models Places.finiteModel Places.infiniteModel v.toSum).F

instance (v : Place K) : Algebra K v.Completion := Places.alg v.toSum

lemma dense (v : Place K) : DenseRange (algebraMap K v.Completion) :=
  Places.dense v.toSum

def localDegree : Place K → ℕ
  | .finite v => v.localDegree
  | .infinite v => v.localDegree

/-- Normalized modulus. -/
def modulus (v : Place K) (x : v.Completion) : ℝ := ‖x‖ ^ v.localDegree

/-- Restriction to a subfield. -/
def below (E : Type) [Field E] [NumberField E] [Places E] [Algebra E K] :
    Place K → Place E
  | .finite v => .finite (v.below E)
  | .infinite v => .infinite (v.below E)

end Place

open Rat.HeightOneSpectrum in
@[reducible]
instance : Places ℚ where
  fin := Nat.Primes
  prime := primesEquiv.symm
  finiteModel p := { F := ℚ_[p], p := p }
  inf := Unit
  arch := Equiv.ofUnique _ _
  infiniteModel _ := { F := ℝ }
  q p := p
  q_spec p := by
    change (p : ℕ) = Ideal.absNorm ((Ideal.span {(p : ℤ)}).map
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm)
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, Module.finrank_self, pow_one]
  alg _ := DivisionRing.toRatAlgebra
  dense w := by
    cases w with
    | inl p => exact Padic.denseRange_ratCast p
    | inr _ => exact (Rat.denseRange_cast (𝕜 := ℝ))
  finite_spec p x := by
    change ‖(x : ℚ_[p])‖ ≤ 1 ↔ _
    rw [Padic.norm_rat_le_one_iff_padicValuation_le_one]
    have h := valuation_equiv_padicValuation
      (primesEquiv.symm p : HeightOneSpectrum (𝓞 ℚ))
    simp only [Equiv.apply_symm_apply] at h
    exact (Valuation.isEquiv_iff_val_le_one.mp h).symm
  infinite_spec _ x := by
    change ‖(x : ℝ)‖ = _
    rw [Rat.infinitePlace_apply, Rat.cast_abs, Real.norm_eq_abs]

/-- Finite place of ℚ corresponding to `p`. Defeq `p`. -/
abbrev ratPlace (p : Nat.Primes) : FPlace ℚ := p

instance : Unique (IPlace ℚ) := (inferInstance : Unique Unit)

/-- Real place of ℚ. -/
abbrev ratInf : IPlace ℚ := ()

section Local
variable (F : Type*) [NormedField F] [IsUltrametricDist F]

/-- Valuation subring from a nonarchimedean norm. -/
def localSubring : ValuationSubring F where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := norm_zero.trans_le zero_le_one
  one_mem' := norm_one.le
  mul_mem' hx hy := (norm_mul _ _).trans_le <| _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hx) hy
  neg_mem' hx := (norm_neg _).trans_le hx
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  mem_or_inv_mem' x := by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    exact (le_total ‖x‖ 1).imp id fun h =>
      (norm_inv x).trans_le (inv_le_one_of_one_le₀ h)

/-- Ring of integers of a nonarchimedean normed field. -/
abbrev LocalInt : Type _ := ↥(localSubring F)

/-- Residue field of a nonarchimedean normed field. -/
abbrev LocalRes := IsLocalRing.ResidueField (LocalInt F)

end Local

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
