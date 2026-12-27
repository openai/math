module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Unit

/-! Equivariant Dirichlet unit theorem up to isogeny. -/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

/-- For `U` the S-units, an equivariant injection with finite cokernel. -/
theorem exists_global_units_lattice
    (K : Type) [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
    (S : Set (Place L)) (hS : S.Finite) (hinf : ∀ v, Place.infinite v ∈ S)
    (hact : ∀ (g : Gal(L/K)), ∀ v ∈ S, g • v ∈ S)
    (U : AddSubgroup (Additive Lˣ))
    (hU : ∀ x, x ∈ U ↔ ∀ v : FPlace L, Place.finite v ∉ S →
      ‖algebraMap L v.Completion (x.toMul : L)‖ = 1) :
    ∃ e : (S → ℤ) →+ U × ℤ,
    Function.Injective e ∧ e.range.index ≠ 0 ∧
    ∀ (g : Gal(L/K)) (x : S → ℤ),
      let y := e (fun v => x ⟨_, hact g⁻¹ _ v.property⟩)
      y.1.1.toMul = g • (e x).1.1.toMul ∧ y.2 = (e x).2 := by
  exact CFT.exists_global_units_lattice K S hS hinf hact U hU

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
