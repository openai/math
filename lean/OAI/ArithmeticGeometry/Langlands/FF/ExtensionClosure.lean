module

public import OAI.ArithmeticGeometry.Langlands.FF.Canonical.Closure
public import OAI.ArithmeticGeometry.Langlands.FF.DVR
import OAI.ArithmeticGeometry.Langlands.FF.Extend.Pair
import OAI.ArithmeticGeometry.Langlands.FF.Extend.Ultra.UltraRich
import OAI.ArithmeticGeometry.Langlands.Sen.AxClosure
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import Mathlib.Analysis.Real.Cardinality

/-!
# Closure for extension field argument in PeriodRR
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open TopologicalSpace Cardinal Extend

lemma size_cp (p : ℕ) [Fact p.Prime] : #(Cp p) ≤ 𝔠 := by
  have h : Function.Injective (fun x i => dist x (denseSeq (Cp p) i)) := by
    intro x y e
    have eq : dist x = dist y := (denseRange_denseSeq (Cp p)).equalizer
      (continuous_const.dist continuous_id) (continuous_const.dist continuous_id) e
    exact dist_eq_zero.mp (by rw [eq, dist_self])
  refine (mk_le_of_injective h).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_nat, mk_real, continuum_power_aleph0]

lemma rat_cp (p : ℕ) [Fact p.Prime] : ∃ q : ℚ, 1 < ‖(q : Cp p)‖ := by
  refine ⟨(p : ℚ)⁻¹, ?_⟩
  rw [Rat.cast_inv, Rat.cast_natCast, norm_inv,
    ← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap, norm_one, mul_one]
  exact (one_lt_inv₀ (norm_pos_iff.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).mpr
    Padic.norm_p_lt_one

namespace Canonical

lemma extension_result : ExtensionTheory := by
  constructor
  intro p hp H u hu D A hA F
  subst u
  have eq : A = affine H := SetLike.ext (fun x => hA x)
  subst A
  let Ω := Ultra.FieldOver (Cp p)
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (Cp p) Ω).injective
  let : Rich Ω := Ultra.rich (fun _ _ h => NormedField.exists_lt_norm_lt _ h.le)
    (size_cp p) (rat_cp p)
  obtain ⟨q,hq⟩ := Rich.nontriv (F := Ω)
  let : NontriviallyNormedField Ω := { (inferInstance : NormedField Ω) with
    non_trivial := ⟨_, hq⟩ }
  let := NormedAlgebra.restrictScalars ℚ_[p] (Cp p) Ω
  let : IsScalarTower ℚ_[p] (Cp p) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Perfectoid p Ω := Tilt.perfectoid_of_isAlgClosed
  let := Sen.axAPI
  exact Extend.extend Ω H

public section

scoped instance extensionTheory : ExtensionTheory := extension_result

end
end Canonical
end OAI.ArithmeticGeometry.Langlands.FF
