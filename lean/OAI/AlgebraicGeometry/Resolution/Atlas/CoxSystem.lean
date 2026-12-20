module

public import OAI.AlgebraicGeometry.Resolution.Atlas.Basic
public import OAI.RingTheory.CommonField.RationalExtension

/-!
# The total-coordinate construction

Ideal systems, graded envelopes and centers used in the reduction of atlas resolution to graded affine resolution.
See `Atlas.ResolvingCenter` for an overview.
-/

open OAI.RingTheory.CommonField

@[expose] public section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {ι J : Type u} [Fintype J]

/-- A finite family `M` of coherent fractional ideal systems indexed by `J`.
Certain indices `δ` correspond to affine charts, in the sense that the associated ideal
is trivial on that chart and has enough global sections. -/
structure CoxSystem (A : ι → Subalgebra k K) (a : ι → Submodule k K)
    (M : ι → J → Submodule k K) (δ : ι → J) : Prop where
  ne_zero (i j) : M i j ≠ 0
  stable (i j) : Stable (A i) (M i j)
  finitelyGenerated (i j) : FinitelyGenerated (A i) (M i j)
  compatible (j) : Compatible A (fun i ↦ M i j)
  prod_le (i) : (∏ j, M i j) ≤ a i
  prod_unit (i) (R : Subalgebra k K) [IsLocalRing R] :
    A i ≤ R → UnitSpan R (a i) → UnitSpan R (∏ j, M i j)
  diagonal (i) : M i (δ i) = (A i).toSubmodule
  one_mem (i l) : 1 ∈ M l (δ i)
  generates_chart (i) : A i ≤ Algebra.adjoin k {x | ∀ l, x ∈ M l (δ i)}

variable {L : Type u} [Field L] [Algebra k L]

/-- A single affine algebra and marking coordinating all the charts. -/
structure CoxEnvelope (A : ι → Subalgebra k K) (a : ι → Submodule k K)
    (M : ι → J → Submodule k K) (δ : ι → J)
    (β : RationalExtension k K J L) (B : Subalgebra k L) (b : Submodule k L) : Prop where
  le_of_contains_chart (i) (S : Subalgebra k L) :
    (A i).map β.ι ≤ S → (∀ j, variableMultiple β (M i j) j ≤ S.toSubmodule) → B ≤ S
  var_mem (i) : β.t (δ i) ∈ B
  restrict_chart (i) (S : Subalgebra k L) : B ≤ S → (β.t (δ i))⁻¹ ∈ S →
    (A i).map β.ι ≤ S ∧ (∀ j, variableMultiple β (M i j) j ≤ S.toSubmodule) ∧
    extendSpan S b = extendSpan S ((a i).map β.ι.toLinearMap)
  coeff_mem (i d c) : β.term d c ∈ B → c ∈ extendSpan (A i) (∏ j, M i j ^ (d j))
  finiteType : Algebra.FiniteType k B
  fractionRing : IsFractionRing B L
  grading : IsGrading B (β.homogeneousPart B)
  isHomogeneous : FiniteHomogeneousSpan B (β.homogeneousPart B) b
  ne_zero : b ≠ 0
  smooth : SmoothOff B b

/-- A candidate downstairs center with a formula comparing it to the graded affine
center `H` wherever all variable multiples generate the unit ideal. -/
structure CoxCenter (A : ι → Subalgebra k K) (a : ι → Submodule k K)
    (M : ι → J → Submodule k K)
    (β : RationalExtension k K J L) (B : Subalgebra k L) (H : Submodule k L)
    (I : ι → Submodule k K) : Prop where
  mark : IsMarking A I
  le_marking (i) : I i ≤ a i
  prod_dvd (i) : (∏ j, M i j) ∣ I i
  extension_eq (i) (S : Subalgebra k L) :
    (A i).map β.ι ≤ S → B ≤ S → (∀ j, UnitSpan S (variableMultiple β (M i j) j)) →
      ∃ n : ℕ, extendSpan S ((I i).map β.ι.toLinearMap) =
        extendSpan S (((∏ j, M i j).map β.ι.toLinearMap) ^ n * H)

end OAI.AlgebraicGeometry.Resolution.Atlas
