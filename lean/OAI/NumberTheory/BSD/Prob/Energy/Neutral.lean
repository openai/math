module

public import OAI.NumberTheory.BSD.Prob.Degree.Neutral
public import OAI.NumberTheory.BSD.Prob.Energy.Probe

/-!
# Neutrality and zero energy
-/

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD.Degree

open HeckeWeil.AR ShaFiniteness

variable {L : Type*} [RankLat L] {D : Degree L}

lemma neutral_iff_supports : D.Neutral ↔ D.Supports 0 := by
  simp [neutral_iff, supports_iff, eq_comm]

namespace Neutral

variable (h : D.Neutral)
include h

lemma supports : D.Supports 0 := neutral_iff_supports.mp h

lemma finite : D.Finite := h.supports.finite

lemma maximizer : D.Maximizer 0 :=
  h.supports.maximizer D.simple_zero.regular (by simp)

lemma probe : D.probe = 0 := h.maximizer.eq_probe.symm

lemma energy : D.energy = 0 := h.maximizer.obj_eq.symm.trans D.obj_zero

lemma spread {P : F L} (hp : D.Regular P) : D.spread P ≤ 0 := by
  simpa using h.supports.spread_le hp

end Neutral

lemma Finite.neutral_iff (h : D.Finite) : D.Neutral ↔ D.energy = 0 := by
  refine ⟨Neutral.energy, fun he => ?_⟩
  have hzero : D.probe = 0 := size_eq_zero.mp (sq_eq_zero_iff.mp
    (by rw [h.size_sq, he, mul_zero]))
  rw [neutral_iff_supports, ← hzero]
  exact h.supports

end OAI.NumberTheory.BSD.Degree
