module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Geo
import OAI.NumberTheory.ShaFiniteness.Green.Defined

/-! Coordinate descent between KB and ℂ. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open OAI.NumberTheory.RankCircuits.EC

variable (E : Curve)

theorem map_range_iff {K L : Type*} [Field K] [Field L] [E.Smooth K]
    (f : K →+* L) (P : E.Point L) :
    P ∈ (E.map f).range ↔
      (∃ x, f x = P.x) ∧ (∃ y, f y = P.y) := by
  constructor
  · rintro ⟨P, rfl⟩
    simp
  rintro ⟨⟨x,hx⟩, ⟨y,hy⟩⟩
  rcases eq_or_ne P 0 with rfl | hp
  · exact (E.map f).range.zero_mem
  have h : E.On x y := by
    unfold On
    apply f.injective
    rw [map_pow, map_add, map_add, map_pow, map_mul, map_intCast, map_intCast, hx, hy]
    exact Point.on hp
  exact ⟨E.affine x y h, Point.ext (by simp [hp]) (by simpa) (by simpa)⟩

theorem arch_mem_alg (x : ℂ) :
    (∃ k, algebraMap KB ℂ k = x) ↔ x ∈ OAI.NumberTheory.ShaFiniteness.alg := by
  change _ ↔ x ∈ algebraicClosure ℚ ℂ
  rw [mem_algebraicClosure_iff]
  constructor
  · rintro ⟨k,rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic k).algHom (algebraMap KB ℂ).toRatAlgHom
  intro hx
  have h : x ∈ algebraicClosure KB ℂ := mem_algebraicClosure_iff.mpr (hx.tower_top KB)
  rw [(algebraicClosure KB ℂ).eq_bot_of_isAlgClosed_of_isAlgebraic] at h
  exact h

theorem uc_range_iff (P : E.Point ℂ) :
    P ∈ E.uc.range ↔ E.uniform P ∈ OAI.NumberTheory.ShaFiniteness.Algebraic E.geo := by
  rw [uc, map_range_iff, OAI.NumberTheory.ShaFiniteness.Algebraic, OAI.NumberTheory.ShaFiniteness.mem_defined, x_uniform, y_uniform,
    arch_mem_alg, arch_mem_alg]

theorem uc_algebraic (P : E.Point KB) :
    E.uniform (E.uc P) ∈ OAI.NumberTheory.ShaFiniteness.Algebraic E.geo :=
  (E.uc_range_iff _).mp ⟨P, rfl⟩

theorem uc_range_saturated (P : E.Point ℂ) {n : ℕ} (hn : n ≠ 0) :
    n • P ∈ E.uc.range ↔ P ∈ E.uc.range := by
  have : NeZero n := ⟨hn⟩
  rw [uc_range_iff, uc_range_iff, map_nsmul, OAI.NumberTheory.ShaFiniteness.nsmul_mem_algebraic]

end OAI.NumberTheory.BSD.RADCOM.Curve
