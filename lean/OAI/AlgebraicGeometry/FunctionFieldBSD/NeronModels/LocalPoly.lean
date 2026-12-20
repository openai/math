module
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# The normalized all-places local polynomial

Setup: `K` function field, `Kv` completion at `v`, constants characteristic
`p`, `q` in this file the cardinality of the residue field at `v`.

Use as algebraic closure of `K` the relative algebraic closure in a fixed
algebraic closure of `Kv`. This fixes the action of the local Galois group
on geometric cohomology. For inertia and Frobenius use the constant-field
formulation appropriate in equal characteristic, i.e. action on all
algebraic constants.

`IsLocalPoly` normalizes the variable as follows: for the raw polynomial
`P_v(X) = det(1-XΦ | H¹ ^ I)`, use `P(T) = P_v(T/q)`. We state the determinant
by its evaluations over the (infinite) field `ℚ_ℓ`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD
namespace LocalPoly

variable {K Kv : Type} [Field K] [Field Kv] [Algebra K Kv]

abbrev Gal (Kv : Type) [Field Kv] :=
  AlgebraicClosure Kv ≃ₐ[Kv] AlgebraicClosure Kv

/-- Trivial action on all algebraic constants (testing on all roots of unity). -/
def inertia (σ : Gal Kv) : Prop :=
  ∀ x : AlgebraicClosure Kv, (∃ n : ℕ, 0 < n ∧ x^n = 1) → σ x = x

/-- Inverse `q`-power on algebraic constants. -/
def geomFrob (q : ℕ) (σ : Gal Kv) : Prop :=
  ∀ x : AlgebraicClosure Kv, (∃ n : ℕ, 0 < n ∧ x^n = 1) → (σ x)^q = x

variable (K Kv)
abbrev bar : Type := ↥(algebraicClosure K (AlgebraicClosure Kv))

variable {Kv}
def onBar (σ : Gal Kv) : bar K Kv ≃ₐ[K] bar K Kv :=
  algebraicClosure.algEquivOfAlgEquiv (σ.restrictScalars K)

variable {K} (A : AGp (Sp K))

abbrev geom (Kv : Type) [Field Kv] [Algebra K Kv] :=
  pullback A.alg.π (Sp.map (algebraMap K (bar K Kv)))

def semi (σ : Gal Kv) : geom A Kv ⟶ geom A Kv :=
  pullback.map _ _ _ _ (𝟙 _) (Sp.map (onBar K σ).toRingEquiv.toRingHom) (𝟙 _)
    (by simp)
    (by
      rw [Category.comp_id, ← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext (onBar K σ).commutes).symm)

abbrev H (Kv : Type) [Field Kv] [Algebra K Kv] (ℓ : ℕ) [Fact ℓ.Prime] :=
  Et.cohomQ (geom A Kv) ℓ 1

/-- Local Galois action by pullback. -/
def act (ℓ : ℕ) [Fact ℓ.Prime] (σ : Gal Kv) : Module.End ℚ_[ℓ] (H A Kv ℓ) :=
  Et.pullQ ℓ 1 (semi A σ)

/-- Inertia invariants. -/
def invSpace (Kv : Type) [Field Kv] [Algebra K Kv] (ℓ : ℕ) [Fact ℓ.Prime] :
    Submodule ℚ_[ℓ] (H A Kv ℓ) where
  carrier := {x | ∀ σ, inertia σ → act A ℓ σ x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy σ h := by rw [map_add, hx σ h, hy σ h]
  smul_mem' c _ hx σ h := by rw [map_smul, hx σ h]

end LocalPoly

open LocalPoly

variable {K : Type} [Field K]

/-- `P` gives the normalized local polynomial in rational coefficients.
Quantify over all geometric Frobenius lifts, explicitly requiring existence.
`detEq` includes the stability needed to restrict to the invariant space. -/
structure IsLocalPoly (A : AGp (Sp K))
    (Kv : Type) [Field Kv] [Algebra K Kv] (q : ℕ) (P : Polynomial ℚ) : Prop where
  exists_geom : ∃ σ : Gal Kv, geomFrob q σ
  finite (ℓ : ℕ) [Fact ℓ.Prime] (h : (ℓ : K) ≠ 0) : Module.Finite ℚ_[ℓ] (H A Kv ℓ)
  detEq (ℓ : ℕ) [Fact ℓ.Prime] (h : (ℓ : K) ≠ 0)
      (σ : Gal Kv) (hσ : geomFrob q σ) :
    ∃ hs : ∀ x ∈ invSpace A Kv ℓ, act A ℓ σ x ∈ invSpace A Kv ℓ,
      ∀ T : ℚ_[ℓ], (P.map (algebraMap ℚ ℚ_[ℓ])).eval T =
        LinearMap.det (1 - (T/(q:ℚ_[ℓ])) • (act A ℓ σ).restrict hs)

end OAI.AlgebraicGeometry.FunctionFieldBSD
