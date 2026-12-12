module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Purity
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import OAI.NumberTheory.Transcendence.Arith.Local.Action
import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField

/-!
# Choosing a cyclotomic value of infinite order
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Arith.Local

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Purity

lemma loud (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ σ, Fixes σ E ∧ ∃ z : ℂˣ, z^2 = cyc σ ∧ 1 < ‖(z : ℂ)‖ := by
  have : NumberField E := ⟨⟩
  have u : IsUnit ((3:ℕ) : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
  obtain ⟨g,h⟩ := cycQ_surjective 2 (u.unit^2)
  have e : (GK E).index ≠ 0 := by rw [index_GK]; exact Module.finrank_pos.ne'
  obtain ⟨n,p,-,m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero e g
  obtain ⟨σ,r⟩ := galCRes_surjective (g^n)
  have a : cycQ 2 (galCRes σ) = cyclotomicCharacter ℂ 2 σ :=
    cyclotomicCharacter_eq 2 qbar.val.toRingHom (galCRes σ).toRingEquiv σ (galCRes_coe σ)
  refine ⟨σ,galCRes_mem_GK.mp (by rw [r]; exact m),
    (Units.map (stdEmbInt 2).toMonoidHom u.unit)^n,?_,?_⟩
  · rw [cyc,← a,r,map_pow,h,map_pow,map_pow,pow_right_comm]
  · rw [Units.val_pow_eq_pow_val,norm_pow]
    have hn : 1 < ‖(stdEmbInt 2) u.unit.val‖ := by
      rw [u.unit_spec,map_natCast]; norm_num
    exact one_lt_pow₀ hn p.ne'
