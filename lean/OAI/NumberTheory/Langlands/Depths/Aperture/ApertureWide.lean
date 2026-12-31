module
public import OAI.NumberTheory.Langlands.Aperture
public import OAI.NumberTheory.Langlands.AF.Scales

/-! Positive apertures, change of width and of normalization. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Depths.Aperture

variable {C : Ac} [Abel C] [Depths C] {w v u : {x : ℝ // 0 < x}}

def widen (h : w ≤ v) : AF (Aperture C w) (Aperture C v) := Win.widen h

variable (C) (h : w ≤ v)

theorem widen_seq (k : v ≤ u) : (widen (C := C) h).seq (widen k) = widen (h.trans k) := rfl

theorem widen_refl : widen (C := C) (le_refl w) = AF.id _ := rfl

theorem widen_exact : (widen (C := C) h).Exact := Win.widen_exact C h

theorem widen_full : (widen (C := C) h).Full := Win.widen_full C h

theorem widen_faithful : (widen (C := C) h).Faithful := Win.widen_faithful C h

variable (w)

def normalize : AF (Win C w) (Aperture C w) := AF.id _

def expand : AF (Aperture C w) (Win C w) := AF.id _


variable [Measured C]

theorem normalize_len (X : Win C w) :
    len _ (normalize C w X) = len _ X / w := by
  rw [len_eq, ← Win.incl_len X]
  rfl

theorem normalize_scales : (normalize C w).Scales (w : ℝ)⁻¹ :=
  ⟨AF.Exact.id _, fun X ↦ by rw [normalize_len, div_eq_inv_mul], inv_nonneg.mpr w.2.le⟩

theorem expand_scales : (expand C w).Scales w := by
  refine ⟨AF.Exact.id _, fun X ↦ ?_, w.2.le⟩
  rw [len_eq X, mul_div_cancel₀ _ w.2.ne', ← Win.incl_len]
  rfl

variable {w}

theorem widen_scales : (widen (C := C) h).Scales ((w : ℝ) / v) := by
  refine ⟨widen_exact C h, fun X ↦ ?_, div_nonneg w.2.le v.2.le⟩
  rw [len_eq, len_eq X]
  change len C (incl X) / v = _
  rw [mul_comm, div_mul_div_cancel₀ w.2.ne']

end OAI.NumberTheory.Langlands.Depths.Aperture
