module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Root
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Step
import OAI.NumberTheory.Langlands.LFieldGroup

/-! The pure scalar leg -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

/-- Parameters of a scalar band ramp. -/
structure SoloLeg where
  x : ℝ
  ℓ : ℝ
  a : ℝ
  b : ℝ

namespace SoloLeg

open ArithmeticGeometry.Langlands

variable (m : SoloLeg) (p : ℕ)

def req : Request (⊥ : GField) := ⟨1, p, m.x, m.ℓ, m.a, m.b, 0⟩

structure Fits (w : ℝ) : Prop where
  pos : 0 < m.b
  taper : m.b ≤ m.a
  len : 0 < m.ℓ
  short : m.ℓ ≤ Real.log p
  slack : m.ℓ * m.a < w

lemma area : (m.req p).area = m.ℓ := by
  rw [Request.area, GField.toLField_bot, LField.d_bot, Nat.cast_one, div_one]
  rfl

lemma fits {w} (h : m.Fits p w) : (m.req p).Fits p w where
  step := Profile.Step.zero
  slope := h.pos
  taper := h.taper
  len := h.len
  short := h.short
  slack := by
    rw [area, mul_comm]
    change Profile.mass 0 + m.ℓ * m.a < _
    rw [Profile.mass_zero, zero_add]
    exact h.slack

variable [Fact p.Prime]

lemma hom_ext (i j : (⊥ : GField) →+* Cp p) : i = j := by
  ext x
  obtain ⟨q, rfl⟩ := LField.botEquiv.symm.surjective x
  rw [← Rat.cast_id q, map_ratCast, map_ratCast, map_ratCast]

lemma uniform (i : (⊥ : GField) →+* Cp p) :
    AinfOrder.Uniform i p 1 := by
  have np : ‖(p : Cp p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap,
      Padic.norm_p, norm_one, mul_one]
  have eq : ((p : NumberField.RingOfIntegers (⊥ : GField)) : (⊥ : GField)) = p := by simp
  refine ⟨by decide, ?_, fun x hx => ?_⟩
  · rw [eq, map_natCast, np]
    simp [pRad, Real.rpow_neg (Nat.cast_nonneg _)]
  · have s (y : (⊥ : GField)) : ‖i y‖ = ‖(LField.botEquiv y : ℚ_[p])‖ := by
      obtain ⟨q, rfl⟩ := LField.botEquiv.symm.surjective y
      rw [RingEquiv.apply_symm_apply]
      have e : i (LField.botEquiv.symm q) = q := by
        rw [← Rat.cast_id q, map_ratCast, map_ratCast, Rat.cast_id]
      rw [e, ← map_ratCast (algebraMap ℚ_[p] (Cp p)) q, norm_algebraMap,
        norm_one, mul_one]
    rw [s] at hx
    rw [s, eq, map_natCast, np]
    let z : ℤ_[p] := ⟨_, hx.le⟩
    have h : z ∈ Ideal.span {(p : ℤ_[p])^1} := by
      rw [pow_one, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
      exact hx
    change ‖z‖ ≤ _
    simpa using (z.norm_le_pow_iff_mem_span_pow 1).mpr h

lemma legal (i : (⊥ : GField) →+* Cp p) : (m.req p).Local i :=
  ⟨1, uniform _ _⟩

end SoloLeg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
