module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Recipe
import OAI.NumberTheory.Langlands.Xi

/-!
# First-digit separation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open BLine Real Filter
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {a : Params p}


namespace Spark

open ArithmeticGeometry.Langlands

variable (e : Spark p)

lemma sharp : e.val.sharp = 1 := by
  change e.val.val 0 = _
  simpa using (e.prim 0).pow_eq_one

lemma norm : ‖e.val‖ = 1 := by rw [← Tilt.norm_sharp, e.sharp, norm_one]

def usual (p : ℕ) [Fact p.Prime] : Spark p :=
  ⟨(Tilt.eps p).val, fun n ↦
    (Sen.zeta_primitive p n).map_of_injective (algebraMap (QpBar p) (Cp p)).injective⟩

lemma pow_isometry (i : ℕ) (x y : C p) :
    dist (e.val ^ i * x) (e.val ^ i * y) = dist x y := by
  rw [dist_eq_norm, ← mul_sub, norm_mul, norm_pow, e.norm, one_pow, one_mul, dist_eq_norm]

lemma pow_bound (i : ℕ) : dist (e.val ^ i) 1 ≤ dist e.val 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    refine (IsUltrametricDist.dist_triangle_max _ (e.val ^ i) _).trans (max_le ?_ ih)
    simpa only [mul_one] using (e.pow_isometry i e.val 1).le

/-- Any primitive system is a limit of powers. -/
lemma dist_bound (f : Spark p) : dist f.val 1 ≤ dist e.val 1 := by
  choose i _ hi using fun n ↦ (e.prim n).eq_pow_of_pow_eq_one (f.prim n).pow_eq_one
  have : Tendsto (fun n ↦ e.val ^ i n) atTop (nhds f.val) := by
    rw [Tilt.isEmbedding_val.tendsto_nhds_iff, tendsto_pi_nhds]
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    simp only [Function.comp_apply]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Tilt.val_pow_p_pow f.val d j,
      ← Tilt.val_pow_p_pow (e.val ^ _) d j, Tilt.val_pow, hi]
  exact le_of_tendsto (this.dist tendsto_const_nhds) (Eventually.of_forall fun _ ↦ e.pow_bound _)

lemma dist_one : dist e.val 1 = pRad p (p / ((p : ℝ)-1)) :=
  (le_antisymm ((usual p).dist_bound e) (e.dist_bound _)).trans
    ((dist_eq_norm ..).trans (Tilt.depth_eps_sub_one p))

lemma first_digit {i j : ℕ} (ne : i % p ≠ j % p) :
    dist (e.val ^ i) (e.val ^ j) = pRad p (p / ((p : ℝ)-1)) := by
  wlog le : j ≤ i generalizing i j
  · rw [dist_comm]; exact this ne.symm (le_of_not_ge le)
  have cp : Nat.Coprime p (i-j) :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr ((Nat.modEq_iff_dvd' le).not.mp ne.symm)
  let f : Spark p := ⟨e.val ^ (i-j), fun n ↦ by
    rw [Tilt.val_pow]; exact (e.prim n).pow_of_coprime _ (cp.pow_left _).symm⟩
  have h := (e.pow_isometry j (e.val ^ (i-j)) 1).trans f.dist_one
  rwa [← pow_add, Nat.add_sub_cancel' le, mul_one] at h

end Spark
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
