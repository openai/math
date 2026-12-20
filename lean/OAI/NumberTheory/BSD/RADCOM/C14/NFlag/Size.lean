module
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Geometry

/-! Size and distance. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob} {x y : C.NFlag}

protected theorem size_nonneg (x : C.NFlag) : 0 ≤ x.size := by
  flag_at x.host
  exact OAI.NumberTheory.HeckeWeil.AR.size_nonneg _

theorem size_smul (x : C.NFlag) {t : ℝ} (ht : 0 ≤ t) : (t • x).size = t * x.size := by
  flag_at x.host
  exact size_dil ht _

theorem size_add_le (h : x.host = y.host) : (x + y).size ≤ x.size + y.size := by
  flag_at x.host
  exact size_cadd_le ..

theorem d₂_zero (h : x.host = X) : x.d₂ (X.anchor 0) = x.size := by
  flag_at X
  rw [anchor_zero]
  rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
