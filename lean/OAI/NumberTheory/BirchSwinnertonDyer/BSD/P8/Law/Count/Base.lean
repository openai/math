module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.LinearAlgebra.Dimension.Finrank


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count

open BSDSpec.P8.Law Function Finset

abbrev Sym (q : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod q) V] :=
  { b : V →ₗ[ZMod q] V →ₗ[ZMod q] ZMod q // ∀ x y, b x y = b y x }

abbrev Sp {q : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    (e : V →ₗ[ZMod q] V →ₗ[ZMod q] ZMod q) :=
  { f : V ≃ₗ[ZMod q] V // ∀ x y, e (f x) (f y) = e x y }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count
