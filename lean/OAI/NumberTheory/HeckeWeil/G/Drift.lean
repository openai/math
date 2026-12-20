module
public import OAI.NumberTheory.HeckeWeil.G.Box

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped unitInterval Topology

/-! # The quadratic growth coefficient -/

variable {F : Frame} {A B : F} {W : Web F} {x x' : W A}

@[simp] lemma zero_powPt (n : ℕ) : powPt (0 : W A) n = 0 := by
  induction n <;> simp [*, powPt_succ]

/-- Drift. For short moves in curved webs this is the asymptotic distance rate of powers. -/
def drift (x x' : W A) : ℝ := √(coupling x x' x x' / 2)

lemma drift_nonneg (x x' : W A) : 0 ≤ drift x x' := Real.sqrt_nonneg _

lemma drift_le (x x' : W A) : drift x x' ≤ dist x x' := by
  rw [drift, Real.sqrt_le_iff]
  refine ⟨dist_nonneg, ?_⟩
  linarith [coupling_le x x' x x']

lemma drift_comm (x x' : W A) : drift x x' = drift x' x := by
  unfold drift coupling
  rw [dist_comm, dist_comm x]

@[simp] lemma drift_self (x : W A) : drift x x = 0 := by simp [drift, coupling]

lemma center_iff_coupling : Center x ↔ coupling x 0 x 0 = 0 := by
  rw [Center, coupling, ten_zero, dist_origin, dist_origin]
  constructor <;> intro h <;> linarith

lemma Center.drift_zero (hx : Center x) : drift x 0 = 0 := by
  simp [drift, center_iff_coupling.mp hx]

variable [Curved W]

lemma Short.tendsto_sq (h : Short x x') :
    Tendsto (fun n => (dist (powPt x n) (powPt x' n) / n) ^ 2)
      atTop (𝓝 (coupling x x' x x' / 2)) := by
  let c := coupling x x' x x' / 2
  have : Tendsto (fun n : ℕ => c + (dist x x' ^ 2 - c) / n) atTop (𝓝 (c + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_pow, h.dist_sq_pow]
  unfold c
  field_simp
  ring

lemma Short.tendsto_drift (h : Short x x') :
    Tendsto (fun n => dist (powPt x n) (powPt x' n) / n) atTop (𝓝 (drift x x')) := by
  refine h.tendsto_sq.sqrt.congr fun n => Real.sqrt_sq (by positivity)

lemma Short.drift_sq (h : Short x x') : drift x x' ^ 2 = coupling x x' x x' / 2 :=
  tendsto_nhds_unique (h.tendsto_drift.pow 2) h.tendsto_sq

lemma Short.coupling_bound (h : Short x x') (y y' : W B) :
    |coupling x x' y y'| ≤ 2 * drift x x' * dist y y' := by
  apply ge_of_tendsto ((h.tendsto_drift.const_mul 2).mul_const (dist y y'))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have a := (h.pow n).abs_coupling y y'
  rw [h.couple_pow, abs_mul, Nat.abs_cast] at a
  field_simp
  linarith

lemma Short.dist_sq_ten_of_drift (h : Short x x') (hd : drift x x' = 0)
    (y y' : W B) :
    dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have : coupling x x' y y' = 0 := by simpa [hd] using h.coupling_bound y y'
  rw [dist_sq_ten, this, add_zero]

lemma Short.center (h : Short x 0) (hd : drift x 0 = 0) : Center x := by
  rw [center_iff_coupling]
  linarith [h.drift_sq, congrArg (· ^ 2) hd]

lemma Short.tendsto_size (h : Short x 0) :
    Tendsto (fun n => size (powPt x n) / n) atTop (𝓝 (drift x 0)) := by
  simpa [dist_origin] using h.tendsto_drift

lemma Short.drift_triangle {y : W A} (h : Short x x') (h₁ : Short x y) (h₂ : Short y x') :
    drift x x' ≤ drift x y + drift y x' := by
  refine le_of_tendsto_of_tendsto' h.tendsto_drift (h₁.tendsto_drift.add h₂.tendsto_drift) ?_
  intro n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) (by positivity)

omit [Curved W] in
lemma drift_ten_r (x x' : W A) (y : W B) : drift (x ⊗ᵍ y) (x' ⊗ᵍ y) = drift x x' := by
  unfold drift coupling
  rw [← W.dist_act (F.shuffle ..)]
  simp

omit [Curved W] in
lemma drift_ten_l (x : W A) (y y' : W B) : drift (x ⊗ᵍ y) (x ⊗ᵍ y') = drift y y' := by
  unfold drift coupling
  rw [← W.dist_act (F.shuffle ..)]
  simp

lemma Short.drift_ten {y y' : W B} (hx : Short x x') (hy : Short y y') :
    drift (x ⊗ᵍ y) (x' ⊗ᵍ y') ≤ drift x x' + drift y y' := by
  simpa [drift_ten_l, drift_ten_r] using
    (hx.ten hy).drift_triangle (hx.ten (.refl y)) ((Short.refl x').ten hy)

/-- A centered point with midpoint to the origin. In complete CAT webs
the second condition is redundant. -/
structure Radial (x : W A) : Prop where
  center : Center x
  short : Short x 0

namespace Radial

lemma ten {y : W B} (hx : Radial x) (hy : Radial y) : Radial (x ⊗ᵍ y) := by
  have h := hx.short.ten hy.short
  rw [ten_zero] at h
  refine ⟨h.center (le_antisymm ?_ (drift_nonneg ..)), h⟩
  simpa [hx.center.drift_zero, hy.center.drift_zero] using hx.short.drift_ten hy.short

lemma drift_eq_zero (hx : Radial x) (hx' : Radial x') (h : Short x x') :
    drift x x' = 0 := by
  refine le_antisymm ((h.drift_triangle hx.short hx'.short.symm).trans ?_) (drift_nonneg ..)
  rw [drift_comm 0, hx.center.drift_zero, hx'.center.drift_zero, add_zero]

lemma dist_sq_ten (hx : Radial x) (hx' : Radial x') (h : Short x x') (y y' : W B) :
    dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  h.dist_sq_ten_of_drift (hx.drift_eq_zero hx' h) y y'

/-- Does not require the move between x and x' to be short. -/
lemma dist_le_ten (hx : Radial x) (hx' : Radial x') (y y' : W B) :
    dist y y' ≤ dist (x ⊗ᵍ y) (x' ⊗ᵍ y') := by
  have h := Curved.cross_le (x ⊗ᵍ y) (x' ⊗ᵍ y') (W.o A ⊗ᵍ y) (W.o A ⊗ᵍ y')
  rw [cross, hx.short.dist_sq_ten_of_drift hx.center.drift_zero,
    hx'.short.dist_sq_ten_of_drift hx'.center.drift_zero,
    dist_ten_l, dist_ten_r, dist_ten_r, dist_comm y' y] at h
  nlinarith [dist_nonneg (x := x ⊗ᵍ y) (y := x' ⊗ᵍ y')]

end Radial

end OAI.NumberTheory.HeckeWeil.G
