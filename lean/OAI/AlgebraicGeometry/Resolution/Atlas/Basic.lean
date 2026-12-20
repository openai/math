module

public import OAI.AlgebraicGeometry.Resolution.Graded.Basic
public import OAI.RingTheory.CommonField.Operations

/-!
# Resolution on a finite birational affine atlas

A nonempty finite atlas for a separated integral variety is encoded using affine subalgebras
in its function field. The compatibility of ideals on overlaps refers simply to extension to
the supremum subalgebra.
-/

open OAI.RingTheory.CommonField

@[expose] public section

universe u
namespace OAI.AlgebraicGeometry.Resolution.Atlas

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {ι : Type u}

/-- Each affine coordinate ring has fraction field `K`. On an overlap,
localizing the common overring gives a localization of either coordinate ring. -/
structure IsBirational (A : ι → Subalgebra k K) : Prop where
  finiteType (i) : Algebra.FiniteType k (A i)
  fractionRing (i) : IsFractionRing (A i) K
  overlap (i j) : PreservesLocalizations (A i) (A i ⊔ A j)

/-- Families of subspaces compatible on overlaps (finite generation handled separately). -/
structure Compatible (A : ι → Subalgebra k K) (M : ι → Submodule k K) : Prop where
  agree (i j) :
    extendSpan (A i ⊔ A j) (M i) = extendSpan (A i ⊔ A j) (M j)

/-- A compatible family of nonzero ideals, represented as subspaces of
the common fraction field. -/
structure IsMarking (A : ι → Subalgebra k K) (a : ι → Submodule k K) : Prop
    extends Compatible A a where
  ne_zero (i) : a i ≠ 0
  stable (i) : Stable (A i) (a i)
  le (i) : a i ≤ (A i).toSubmodule

namespace Compatible

variable {A : ι → Subalgebra k K} {M N : ι → Submodule k K}

theorem const (A : ι → Subalgebra k K) (C : Submodule k K) : Compatible A (fun _ ↦ C) :=
  ⟨fun _ _ ↦ rfl⟩

theorem ring (A : ι → Subalgebra k K) : Compatible A fun i ↦ (A i).toSubmodule :=
  ⟨fun _ _ ↦ (extendSpan_toSubmodule le_sup_left).trans (extendSpan_toSubmodule le_sup_right).symm⟩

theorem mul (hM : Compatible A M) (hN : Compatible A N) :
    Compatible A fun i ↦ M i * N i :=
  ⟨fun i j ↦ by rw [extendSpan_mul, extendSpan_mul, hM.agree i j, hN.agree i j]⟩

theorem pow (hM : Compatible A M) (n : ℕ) :
    Compatible A fun i ↦ M i ^ n :=
  ⟨fun i j ↦ extendSpan_pow_congr (hM.agree i j) _⟩

theorem prod {α : Type*} {F : ι → α → Submodule k K} {s : Finset α}
    (h : ∀ x ∈ s, Compatible A fun i ↦ F i x) :
    Compatible A fun i ↦ ∏ x ∈ s, F i x :=
  ⟨fun i j ↦ extendSpan_prod_congr fun x hx ↦ (h x hx).agree i j⟩

theorem iSup {α : Sort*} {F : ι → α → Submodule k K}
    (h : ∀ x, Compatible A fun i ↦ F i x) :
    Compatible A fun i ↦ ⨆ x, F i x :=
  ⟨fun i j ↦ by
    rw [extendSpan_iSup, extendSpan_iSup]
    exact iSup_congr fun x ↦ (h x).agree i j⟩

end Compatible

end

end OAI.AlgebraicGeometry.Resolution.Atlas
