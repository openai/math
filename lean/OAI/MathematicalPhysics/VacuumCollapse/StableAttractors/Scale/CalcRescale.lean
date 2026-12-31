module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Changing base to a fixed positive power

A version for general scales of the H base-change in Epoch.Subpower.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

@[expose] public section
noncomputable section

def power (K : Scale) (r : ℝ) (hr : 0 < r) : Scale where
  val := K.val ^ r
  one_lt := Real.one_lt_rpow K.one_lt hr
  large c := by
    evt [K.large (|c| ^ r⁻¹)] with h
    exact (le_abs_self c).trans <|
      (Real.rpow_inv_le_iff_of_pos (abs_nonneg c) K.pos.le hr).mp h

structure Powers (K : Scale) (r : ℝ) (k : Scale) : Prop where
  pos : 0 < r
  eq [Cur] : k.val = K.val ^ r

theorem powers (K : Scale) (r : ℝ) (hr : 0 < r) : K.Powers r (K.power r hr) :=
  ⟨hr, rfl⟩

variable {K k : Scale} {r : ℝ} (p : K.Powers r k)
include p
namespace Powers

theorem pow [Cur] (b : ℝ) : k.val ^ b = K.val ^ (r * b) := by
  rw [p.eq, Real.rpow_mul K.pos.le]

theorem symm : k.Powers r⁻¹ K :=
  ⟨inv_pos.mpr p.pos, by intro; rw [p.pow, mul_inv_cancel₀ p.pos.ne', Real.rpow_one]⟩

theorem trans {k' : Scale} {r' : ℝ} (h : k.Powers r' k') : K.Powers (r*r') k' :=
  ⟨mul_pos p.pos h.pos, by intro; rw [h.eq, p.pow]⟩

theorem rescale : Function.Surjective (r * ·) :=
  fun c => ⟨c / r, mul_div_cancel₀ c p.pos.ne'⟩

variable {E : ℋ (Type*)} [∀ [Cur], Norm E]
variable {b : ℝ} {x : ℋ E} {y : ℋ ℝ}

theorem bd : k.Bd b x ↔ K.Bd (r * b) x := by
  symm
  rw [Bd, p.rescale.forall]
  simp only [Bd, @pow _ _ _ p, mul_lt_mul_iff_right₀ p.pos]

theorem lo : k.Lo b x ↔ K.Lo (r * b) x := by
  symm
  rw [Lo, p.rescale.forall]
  simp only [Lo, @pow _ _ _ p, mul_lt_mul_iff_right₀ p.pos]

theorem mag : k.Mag b x ↔ K.Mag (r * b) x :=
  and_congr p.bd p.lo

theorem modt : k.Modt x ↔ K.Modt x := by
  symm
  rw [Modt, p.rescale.exists]
  simp only [Modt, p.bd]

theorem negl : k.Negl x ↔ K.Negl x := by
  symm
  rw [Negl, p.rescale.forall]
  simp only [Negl, p.bd]

theorem dom : k.g.Dom x y ↔ K.g.Dom x y := by
  symm
  simp only [g, Gauge.Dom]
  rw [p.rescale.forall]
  simp only [@pow _ _ _ p, mul_pos_iff_of_pos_left p.pos]

end Powers

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
