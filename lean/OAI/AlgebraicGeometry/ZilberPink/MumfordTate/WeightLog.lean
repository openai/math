module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.DyadicStep

/-!
# Weight gauge logs
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid
variable [M : World] [Arith M]
variable {I : Type} [DecidableEq I] [Fintype I]
variable {k : ★ℝ}

def GaugeLogBounds (k : ★ℝ) (w : I → ℤ) (E : GL I (★ℝ)) :=
  ∃ a : I → (★ℝ)ˣ, E⁻¹.val = diagonal (fun i => (a i).val) ∧
    ∀ i, lg k (a i).val = w i / (2:★ℝ)

lemma root_log (hk : Huge k) (m : ℤ) : lg k (rootK k ^ m).val = m / (2:★ℝ) := by
  have s : (rootK k).val ^ 2 = k := by rw [rootK_eq hk.one_le, RealAPI.sq_sqrt hk.nonneg]
  have t : (2:★ℝ) * lg k (rootK k).val = 1 := by
    simpa [s,lg,abs_of_pos hk.pos,zoom_self hk.log.ne_zero] using
      (lg_pow (k:=k) (rootK k).ne_zero 2).symm
  have z : lg k (rootK k).val = 1 / (2:★ℝ) := by linarith
  rcases m.natAbs_eq with h|h <;> rw [h] <;> generalize m.natAbs = n
  · simp [lg_pow (rootK k).ne_zero,z,div_eq_mul_inv]
  · simp [_root_.zpow_neg,lg_inv,lg_pow (rootK k).ne_zero,z,div_eq_mul_inv]

lemma gaugeLogBounds (hk : Huge k) (w : I → ℤ) : GaugeLogBounds k w (weightGauge k w) := by
  refine ⟨fun i => rootK k ^ w i,?_,fun i => root_log hk _⟩
  rw [weightGauge,← map_inv,weightDiag_val]
  simp [_root_.zpow_neg]

lemma GaugeLogBounds.down {w : I → ℤ} {E} (f : GaugeLogBounds k w E) {u : (★ℝ)ˣ} {m : ℤ}
    (h : lg k u.val = m / (2:★ℝ)) :
    GaugeLogBounds k (fun i => w i - m) (dilate u E) := by
  obtain ⟨a,d,l⟩ := f
  refine ⟨fun i => u⁻¹ * a i,?_,fun i => ?_⟩
  · rw [dilate_inv,dilate_val,d]
    ext i j
    simp [diagonal_apply]
  rw [Units.val_mul,lg_mul (Units.ne_zero _) (Units.ne_zero _),Units.val_inv_eq_inv_val,
    lg_inv,h,l,Int.cast_sub];ring

lemma DyadicStep.tilt [Band.LevelKit M] {D r} (p : DyadicStep (2*D) r k) (m : ℤ) :
    ∃ δ : ★ℤ, Limited (level (sLog k) δ) ∧ lg k (twoRaised δ).val = m / (2:★ℝ) := by
  refine ⟨_, p.ticks (m*D), ?_⟩
  rw [lg_twoRaised]
  change Grid.level (sLog k) _ = _
  rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  have h := p.speed
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  linear_combination (m:★ℝ)/2 * h

variable [Giant k] {w : I → ℤ} {E : GL I (★ℝ)}

lemma GaugeLogBounds.gaze (f : GaugeLogBounds k w E) {v : Matrix I Unit (★ℝ)}
    (c : MaxEntry (Subpower k) v) (h : ∀ i j, v i j ≠ 0 → w i ≤ 0) :
    ComparisonGauge (Subpower k) 1 E v := by
  obtain ⟨a,d,l⟩ := f
  rw [ComparisonGauge,d,Units.val_one,Matrix.mul_one]
  intro i j
  rw [diagonal_mul]
  by_cases z : v i j = 0
  · rw [z,mul_zero]; exact Holds.zero
  have b : Holds (Subpower k) (a i).val := (lg_subpower Giant.huge (a i).ne_zero).mpr
    (by rw [l]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h i j z) (by positivity))
  exact b.mul (c i j)

variable {J : Type} [DecidableEq J] [Fintype J]

lemma GaugeLogBounds.below (f : GaugeLogBounds k w E) {D : GL J (★ℝ)} {X : Matrix I J (★ℝ)}
    (g : ComparisonGauge (Subpower k) D E X)
    {σ : J → I} (one : 1 ≤ |(X.submatrix σ id).det|)
    {p : ℤ} (h : 2*p ≤ ∑ j, w (σ j)) :
    (p : ★ℝ) + bulkLog k D ≤ 0 := by
  obtain ⟨a,d,l⟩ := f
  let A := diagonal (fun j => (a (σ j)).val)
  let B := X.submatrix σ id
  have c : MaxEntry (Subpower k) ((E⁻¹.val * X * D.val).submatrix σ id) := fun _ _ => g _ _
  change MaxEntry _ ((E⁻¹.val * X).submatrix σ id * D.val) at c
  have e : (E⁻¹.val * X).submatrix σ id = A * B := by
    ext; simp [d,A,B]
  rw [e] at c
  have az : A.det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _
  have bz : B.det ≠ 0 := abs_pos.mp (zero_lt_one.trans_le one)
  have ne : (A * B * D.val).det ≠ 0 := by
    rw [det_mul,det_mul]; exact mul_ne_zero (mul_ne_zero az bz) (det_ne _)
  have u := (lg_subpower Giant.huge ne).mp c.det
  rw [det_mul,det_mul,lg_mul (mul_ne_zero az bz) (det_ne _),lg_mul az bz] at u
  refine le_trans (add_le_add_left ((le_add_of_le_of_nonneg ?_ ?_)) _) u
  · rw [det_diagonal,lg_prod (fun _ _ => Units.ne_zero _)]
    simp_rw [l]
    rw [← Finset.sum_div,le_div_iff₀' (by positivity)]
    exact_mod_cast h
  rw [← lg_one (k:=k)]
  exact lg_mono Giant.huge one_ne_zero (by rwa [abs_one])

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
