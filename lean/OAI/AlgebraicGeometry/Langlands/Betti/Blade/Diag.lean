module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Top
public import OAI.AlgebraicGeometry.Langlands.Betti.Hilbert
public import Mathlib.Analysis.Complex.Order

/-!
Positive (1,1) forms, via restriction to lines.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade

open scoped ComplexConjugate ComplexOrder ContDiff
open Complex (I)
variable {n m l : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

/-- Shorthand for pull along a complex-linear map. -/
abbrev cPull (L : V m →L[ℂ] V n) := pull (L.restrictScalars ℝ)

lemma cPull_id (a : Blade n) : cPull (.id ℂ (V n)) a = a := pull_id a

lemma cPull_comp (L : V m →L[ℂ] V n) (K : V l →L[ℂ] V m) (a : Blade n) :
    cPull (L.comp K) a = cPull K (cPull L a) :=
  pull_comp (L.restrictScalars ℝ) (K.restrictScalars ℝ) a

lemma cPull_cancel (L : V m →L[ℂ] V n) (K : V n →L[ℂ] V m)
    (h : Function.LeftInverse L K) (a) :
    cPull K (cPull L a) = a := by
  have e : L.comp K = .id ℂ _ := ContinuousLinearMap.ext h
  rw [← cPull_comp, e, cPull_id]

lemma cdRestrictScalars {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℂ F] [NormedSpace ℂ G]
    {r : WithTop ℕ∞} {L : E → F →L[ℂ] G} (h : ContDiffAt ℝ r L x) :
    ContDiffAt ℝ r (fun y => (L y).restrictScalars ℝ) x :=
  (ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ).contDiff.contDiffAt.comp x h

lemma cdCPull {r : WithTop ℕ∞} {L : E → V m →L[ℂ] V n}
    (h : ContDiffAt ℝ r L x)
    {a : E → Blade n} (ha : ContDiffAt ℝ r a x) :
    ContDiffAt ℝ r (fun y => cPull (L y) (a y)) x :=
  cdPull (cdRestrictScalars h) ha

/-- Line in direction v. -/
def line : V n →L[ℂ] V 1 →L[ℂ] V n :=
  ContinuousLinearMap.smulRightL ℂ (V 1) (V n) (ContinuousLinearMap.proj 0)

lemma line_apply (v : V n) (z : V 1) : line v z = z 0 • v := rfl

lemma line_unitVec (v : V n) : line v (unitVec 0) = v := by
  simp [line_apply, unitVec]

/-- Read off the coefficient on a holomorphic line, in units
`I dz ∧ dbarz`. -/
def diag (v : V n) : Blade n →ₗ[ℂ] ℂ :=
  top.comp (cPull (line v)).toLinearMap

lemma diag_apply (v : V n) (a) : diag v a = top (cPull (line v) a) := rfl

lemma diag_pull (L : V m →L[ℂ] V n) (v : V m) (a) :
    diag v (cPull L a) = diag (L v) a := by
  have e : L.comp (line v) = line (L v) := by
    ext z : 1
    rw [ContinuousLinearMap.comp_apply, line_apply, line_apply, map_smul]
  rw [diag_apply, diag_apply, ← cPull_comp, e]

lemma diag_cc (v : V n) (a) : diag v (cc a) = conj (diag v a) := by
  simp only [diag_apply, cPull, pull_cc, top_cc]

lemma cdDiag {v : E → V n} {a : E → Blade n} (hv : ContDiffAt ℝ ∞ v x)
    (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun y => diag (v y) (a y)) x :=
  cdLinC top (cdCPull (cdLinC line.toLinearMap hv) ha)

lemma top_vol_one : top (vol (0 : Fin 1)) = 1 := by
  have e : volumeBlade 1 = vol 0 := by simp [volumeBlade, full, word, slot]
  rw [← e, top_volumeBlade]

lemma line_cov (v : V n) (f : V n →L[ℂ] ℂ) :
    cPull (line v) (cov (f.restrictScalars ℝ)) = f v • dz 0 := by
  rw [cPull, pull_cov]
  change cov ((f.comp (line v)).restrictScalars ℝ) = _
  rw [cov_complex]
  simp [line_unitVec]

lemma diag_product (v : V n) (f g : V n →L[ℂ] ℂ) :
    diag v (I • (cov (f.restrictScalars ℝ) * cc (cov (g.restrictScalars ℝ)))) =
      f v * conj (g v) := by
  have ch : ∀ a, cPull (line v) (cc a) = cc (cPull (line v) a) := pull_cc _
  rw [diag_apply, map_smul, map_mul, ch, line_cov, line_cov, cc_smul, cc_dz,
    smul_mul_assoc, mul_smul_comm, smul_smul (f v), smul_comm I, ← vol,
    map_smul, top_vol_one, smul_eq_mul, mul_one]

lemma diag_square (v : V n) (f : V n →L[ℂ] ℂ) :
    diag v (I • (cov (f.restrictScalars ℝ) * cc (cov (f.restrictScalars ℝ)))) =
      ↑(‖f v‖ ^ 2) := by rw [diag_product, Complex.mul_conj, Complex.sq_norm]

/-- Mixed coordinate (1,1) blade. -/
def tile (i j : Fin n) : Blade n := I • (dz i * db j)

lemma diag_tile (v : V n) (i j) :
    diag v (tile i j) = v i * conj (v j) := by
  rw [tile, ← cc_dz]
  exact diag_product v (.proj i) (.proj j)

lemma diag_vol (v : V n) (i) : diag v (vol i) = ↑(‖v i‖ ^ 2) := by
  rw [show vol i = tile i i from rfl, diag_tile, Complex.mul_conj, Complex.sq_norm]

/-- The bidegree (1,1) subspace. -/
abbrev mixed (n : ℕ) := band n (fun p q => p = 1 ∧ q = 1)

lemma tile_mem (i j : Fin n) : tile i j ∈ mixed n := by
  have hz : dz i ∈ band n (fun p q => p = 1 ∧ q = 0) := dz_mem_band ⟨rfl,rfl⟩ i
  have hb : db j ∈ band n (fun p q => p = 0 ∧ q = 1) := db_mem_band ⟨rfl,rfl⟩ j
  exact (mixed n).smul_mem _ (mul_mem_band hz hb (by intros; omega))

/-- Positive definite real (1,1)-form. -/
structure Positive (a : Blade n) : Prop where
  mixed : a ∈ mixed n
  real : cc a = a
  pos (v) : v ≠ 0 → 0 < diag v a

lemma Positive.pull {a : Blade n} (ha : Positive a)
    (L : V m →L[ℂ] V n) (h : Function.Injective L) :
    Positive (cPull L a) where
  mixed := pull_mem_band ha.mixed L
  real := by rw [cPull, ← pull_cc, ha.real]
  pos v hv := by rw [diag_pull]; exact ha.pos _ (by simpa using h.ne hv)

/-- Standard (1,1)-form `I∑ dz_j ∧ dbarz_j`. -/
def euclid (n : ℕ) : Blade n := ∑ i, vol i

lemma diag_euclid (v : V n) : diag v (euclid n) = ↑(∑ i, ‖v i‖ ^ 2) := by
  rw [euclid, map_sum, Complex.ofReal_sum]
  simp only [diag_vol]

lemma diag_euclid_unitVec (i : Fin n) : diag (unitVec i) (euclid n) = 1 := by
  simp [diag_euclid, unitVec, Pi.single_apply, apply_ite, ite_pow]

lemma euclid_positive (n : ℕ) : Positive (euclid n) where
  mixed := (mixed n).sum_mem fun i _ => tile_mem i i
  real := by simp only [euclid, map_sum, cc_vol]
  pos v hv := by
    rw [diag_euclid]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Complex.zero_lt_real.mpr (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩)

lemma euclid_mul (a : Blade n) : euclid n * a = a * euclid n := by
  simp only [euclid, Finset.sum_mul, Finset.mul_sum, vol_mul]

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
