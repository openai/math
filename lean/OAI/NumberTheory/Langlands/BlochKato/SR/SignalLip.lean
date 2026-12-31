module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
public import OAI.Analysis.Langlands.Age.Convolve

/-!
# Unitary signal is path Lipschitz

For convenience, an elementary argument that `|V(t)-I| = O(t)`
for a continuous unitary one-parameter group `V`.
On a small interval all `V(s)` are close to `I`. Thus stepping
with increment `t`, each matrix increment is close to `V(t)-I`
(relative to its size); they cannot cancel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Matrix Multiplicative
open scoped Matrix.Norms.Frobenius

private lemma step_bound {E : Type*} [NormedRing E] [NormedSpace ℝ E]
    (V : ℝ → E) (v0 : V 0 = 1) (add : ∀ s t, V (s+t) = V s * V t)
    {d} (close : ∀ s, |s| < d → ‖V s - 1‖ < 1/2) (t : ℝ)
    (n : ℕ) (steps : ∀ i : ℕ, i < n → |(i:ℝ)*t| < d) :
    ‖(n:ℝ) • (V t - 1) - (V (n*t)-1)‖ ≤ n * (1/2 * ‖V t - 1‖) := by
  induction n with
  | zero => simp [v0]
  | succ n ih =>
    have h : ‖(V (n*t) - 1) * (V t - 1)‖ ≤ 1/2 * ‖V t - 1‖ :=
      (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (close _ (steps n (by omega))).le
        (norm_nonneg _))
    rw [Nat.cast_succ, add_smul, one_smul, add_mul, one_mul, add, add_mul, one_mul]
    have p := (norm_sub_le _ _).trans
      (add_le_add (ih (fun i hi => steps i (by omega))) h)
    refine le_trans (le_of_eq (congrArg (‖·‖) ?_)) p
    simp only [sub_mul, mul_sub, mul_one, one_mul]; abel

private lemma step_lip {E : Type*} [NormedRing E] [NormedSpace ℝ E]
    (V : ℝ → E) (v0 : V 0 = 1) (add : ∀ s t, V (s+t) = V s * V t)
    (cont : Continuous V) {B} (bound : ∀ s, ‖V s - 1‖ ≤ B) :
    ∃ K, 0 ≤ K ∧ ∀ t, ‖V t - 1‖ ≤ K * |t| := by
  obtain ⟨d,dp,h⟩ := Metric.continuous_iff.mp cont 0 (1/2) (by norm_num)
  have close (s) (hs : |s| < d) : ‖V s - 1‖ < 1/2 := by
    rw [← v0, ← dist_eq_norm]
    exact h _ (by simpa using hs)
  have bp := (norm_nonneg _).trans (bound 0)
  refine ⟨2*B/d, by positivity, fun t => ?_⟩
  by_cases z : t = 0
  · simp [z, v0]
  let n := ⌈d / |t|⌉₊
  have pos := abs_pos.mpr z
  have steps (i : ℕ) (hi : i < n) : |(i:ℝ)*t| < d := by
    rw [abs_mul, Nat.abs_cast]
    exact (lt_div_iff₀ pos).mp (Nat.lt_ceil.mp hi)
  have e := (norm_add_le _ _).trans
    (add_le_add (step_bound V v0 add close t n steps) (bound (n*t)))
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (by positivity)] at e
  have p : (d / |t|) * ‖V t - 1‖ ≤ 2*B :=
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (norm_nonneg _)).trans (by
      change (n:ℝ) * _ ≤ _
      linarith)
  rwa [div_mul_eq_mul_div, div_le_iff₀ pos, mul_comm d, ← le_div_iff₀ dp,
    ← div_mul_eq_mul_div] at p

namespace Spectrum

open Analysis.Langlands

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

/-- The multiplicative orientation for the directional signal. -/
def scout (g : R.G) := (R.U g)ᴴ

lemma scout_cont : Continuous R.scout := R.continuous_U.matrix_conjTranspose

lemma scout_mul (a b) : R.scout (a*b) = R.scout a * R.scout b := by
  simp [scout, R.reverse]

lemma scout_one : R.scout 1 = 1 := by
  have e := R.reverse 1 1
  rw [mul_one] at e
  have p := congrArg ((R.U 1)ᴴ * ·) e
  rw [← Matrix.mul_assoc, R.unitary, Matrix.one_mul] at p
  rw [scout, ← p, conjTranspose_one]

lemma scout_path : Age.PathLip (fun z : R.Time => R.scout z.2) := by
  intro P
  obtain ⟨B,h⟩ := (isCompact_range R.scout_cont.norm).bddAbove
  have b (g) : ‖R.scout g‖ ≤ B := h ⟨g,rfl⟩
  have bp := (norm_nonneg _).trans (b 1)
  let V (t : ℝ) := R.scout (P (ofAdd t)).2
  have cont : Continuous V := R.scout_cont.comp (P.continuous.comp continuous_id).snd
  have bound (t) := (norm_sub_le (V t) 1).trans (add_le_add (b _) le_rfl)
  obtain ⟨K,kp,lip⟩ := step_lip V (by simp [V, scout_one])
    (fun s t => by simp [V, scout_mul]) cont bound
  refine ⟨B*K*B, by positivity, ?_⟩
  have aux (a c : R.Time) (t : ℝ) :
      ‖R.scout (a * P (ofAdd t) * c).2 - R.scout (a*c).2‖ ≤ B*K*B*|t| := by
    simp only [Prod.snd_mul, scout_mul]
    rw [← Matrix.sub_mul, ← mul_sub_one]
    have p : ‖R.scout a.2 * (V t - 1)‖ ≤ B*(K*|t|) :=
      (norm_mul_le ..).trans (mul_le_mul (b _) (lip t) (norm_nonneg _) bp)
    refine (norm_mul_le ..).trans ((mul_le_mul p (b _) (norm_nonneg _) (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  intro t a side z _
  cases side
  · simpa only [Age.shift, Bool.false_eq_true, ↓reduceIte, mul_assoc, mul_inv_cancel_left] using
      aux a (a⁻¹*z) t
  · simpa only [Age.shift, ↓reduceIte, mul_assoc, mul_inv_cancel, mul_one] using
      aux (z*a) a⁻¹ t

end Spectrum
end OAI.NumberTheory.Langlands.BlochKato.SR
