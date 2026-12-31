module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Normalize
public import OAI.AlgebraicGeometry.Langlands.Betti.Jac

/-!
Powers and volume of a positive (1,1)-form.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade
open scoped ComplexOrder
variable {n : ℕ}

lemma shift_vol (i : Fin n) : shift (vol i) = vol i.succ := by
  simp [vol, shift_dz, shift_db]

lemma vol_sq (i : Fin n) : vol i * vol i = 0 := by
  nth_rw 1 [vol]; rw [smul_mul_assoc, mul_assoc, db_vol, mul_zero, smul_zero]

lemma euclid_succ : euclid (n+1) = vol 0 + shift (euclid n) := by
  simp [euclid, Fin.sum_univ_succ, shift_vol]

lemma euclid_pow_succ (k : ℕ) :
    euclid (n+1) ^ (k+1) = shift (euclid n ^ (k+1)) +
      ((k : ℂ) + 1) • (vol 0 * shift (euclid n ^ k)) := by
  induction k with
  | zero => simp [euclid_succ, add_comm]
  | succ k ih =>
    rw [pow_succ', ih, euclid_succ, add_mul, mul_add, mul_smul_comm,
      ← mul_assoc, vol_sq, zero_mul, smul_zero, add_zero, mul_add,
      mul_smul_comm, ← mul_assoc (shift _) (vol 0), ← vol_mul, mul_assoc,
      ← map_mul, ← pow_succ', ← map_mul, ← pow_succ', Nat.cast_succ,
      add_smul (_ + 1), one_smul]
    exact (add_comm ..).trans (add_assoc ..)

lemma pow_mixed {a : Blade n} (ha : a ∈ mixed n) (k : ℕ) :
    a ^ k ∈ band n (fun p q => p = k ∧ q = k) := by
  induction k with
  | zero => rw [pow_zero]; exact one_mem_band ⟨rfl,rfl⟩
  | succ k ih =>
    rw [pow_succ]
    exact mul_mem_band ih ha (by intros; omega)

lemma pow_zero_of_mixed {a : Blade n} (ha : a ∈ mixed n) {k} (h : n < k) :
    a ^ k = 0 := by
  apply ext
  intro w
  rw [map_zero]
  exact pow_mixed ha k w (fun he => h.not_ge (he.1 ▸ w.p_le))

lemma euclid_pow_zero {k} (h : n < k) : euclid n ^ k = 0 :=
  pow_zero_of_mixed (euclid_positive n).mixed h

lemma volumeBlade_succ :
    volumeBlade (n+1) = vol 0 * shift (volumeBlade n) :=
  rfl

lemma euclid_pow_top (n) : euclid n ^ n = (n.factorial : ℂ) • volumeBlade n := by
  induction n with
  | zero => simp [volumeBlade, word]
  | succ n ih =>
    rw [euclid_pow_succ, euclid_pow_zero (Nat.lt_succ_self n), map_zero, zero_add, ih,
      map_smul, mul_smul_comm, smul_smul, volumeBlade_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]

lemma top_euclid_pow (n) : top (euclid n ^ n) = n.factorial := by
  simp [euclid_pow_top, top_volumeBlade]

lemma top_cPull (L : V n →L[ℂ] V n) (a) :
    top (cPull L a) = ↑(‖L.det‖ ^ 2) * top a := by
  rw [cPull, top_pull, det_real]

lemma Positive.top_pow {a : Blade n} (ha : Positive a) :
    0 < top (a ^ n) := by
  have h : (unframe a).det ≠ 0 := by
    rw [ContinuousLinearMap.det, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
      LinearMap.ker_eq_bot]
    exact ha.frame_iso.inverse.injective
  rw [← ha.unframe_norm, ← map_pow, top_cPull, top_euclid_pow]
  exact mul_pos (Complex.zero_lt_real.mpr (sq_pos_of_pos (norm_pos_iff.mpr h)))
    (Nat.cast_pos.mpr n.factorial_pos)

lemma top_pow_pos {a : Blade n} (mixed : a ∈ mixed n) (real : cc a = a)
    (pos : ∀ v, v ≠ 0 → 0 < diag v a) :
    0 < top (a ^ n) :=
  Positive.top_pow ⟨mixed, real, pos⟩

open Topology Filter

lemma top_pow_nonneg {a : Blade n} (mixed : a ∈ mixed n) (real : cc a = a)
    (pos : ∀ v, 0 ≤ diag v a) :
    0 ≤ top (a ^ n) := by
  let f (t : ℝ) := a + (t : ℂ) • euclid n
  have h : Continuous (fun t => top (f t ^ n)) :=
    top.toContinuousLinearMap.continuous.comp ((continuous_const.add
      (Complex.continuous_ofReal.smul continuous_const)).pow n)
  have ht : Tendsto (fun t => top (f t ^ n)) (𝓝[>] 0) (𝓝 (top (a ^ n))) := by
    simpa [f] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  refine (top_pow_pos (a := f t) ?_ ?_ ?_).le
  · exact Submodule.add_mem _ mixed (Submodule.smul_mem _ _ (euclid_positive n).mixed)
  · simp only [f, map_add, real, cc_smul, Complex.conj_ofReal, (euclid_positive n).real]
  · intro v hv
    rw [show f t = _ + _ from rfl, map_add, map_smul]
    exact add_pos_of_nonneg_of_pos (pos v)
      (mul_pos (Complex.zero_lt_real.mpr ht) ((euclid_positive n).pos v hv))

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
