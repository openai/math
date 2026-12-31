module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Basic application lemmas on continuous homomorphisms. -/

public section

namespace OAI.NumberTheory.Langlands.ContinuousMonoidHom
open _root_.ContinuousMonoidHom

variable {A E : Type*} [Monoid A] [TopologicalSpace A]
  [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E]
  (f g : A →ₜ* E) (n : ℤ) (a : A)

theorem inv_apply : f⁻¹ a = (f a)⁻¹ := rfl
theorem div_apply : (f / g) a = f a / g a := rfl

theorem zpow_apply : (f ^ n) a = f a ^ n := by
  cases n with
  | ofNat => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, pow_apply]
  | negSucc => rw [zpow_negSucc, zpow_negSucc, inv_apply, pow_apply]

end OAI.NumberTheory.Langlands.ContinuousMonoidHom
