module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually

/-!
# From weights to cheap / tiny estimates
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

variable {p : Nat.Primes} {O : Ops p} [O.Laws]
variable {I : Type*} {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
  {u v w : I → ℝ} {X : ∀ i, Matrix (a i) (b i) O.R}

/-- Pay a polynomial price in log radius, to get a negligible cost. -/
theorem negligible (h : O.Weight u w X) (n : I → ℕ) (hu : Poly v u)
    (hv : Poly v (fun i => ell (n i))) :
    ∃ r : I → ℝ, Poly v r ∧ ∀ t : I → ℝ,
      (∀ᶠ i in comap n atTop, w i + r i ≤ t i) →
      Negligible n (fun i => O.cost (X i) (t i)) := by
  obtain ⟨P, hp⟩ := h
  refine ⟨_, (hu.abs.add ((hv.pow 4).add (.const _ 1))).growth P, ?_⟩
  intro t ht
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [ht, tendsto_comap.eventually (eventually_ge_atTop 1)] with i hi hn
  apply (Laws.cost_mono _ hi).trans
  refine (hp _ _ (le_add_of_nonneg_left <| by positivity)).trans ?_
  rw [neg_one_mul]
  have hn' : 1 ≤ (n i : ℝ) := by exact_mod_cast hn
  gcongr
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  unfold ell
  gcongr
  simp

private theorem tends (n : I → ℕ) : Tendsto (fun i => (n i : ℝ)) (comap n atTop) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_comap

open Real in
private theorem poly_log_ell (n : I → ℕ) :
    Poly (fun i => log (n i)) (fun i => ell (n i)) := by
  refine ((Poly.const _ (log 2)).add (Poly.refl _)).of_le' fun i => ?_
  rw [abs_of_nonneg (ell_nonneg _)]
  unfold ell
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  rcases Nat.eq_zero_or_pos (n i) with e|h
  · simpa [e] using log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h : 1 ≤ (n i : ℝ) := by exact_mod_cast h
  rw [← Real.log_mul (by norm_num) (by linarith : (n i : ℝ) ≠ 0)]
  exact Real.log_le_log (by positivity) (by linarith)

theorem cheap (h : O.Tame u X) (n : I → ℕ)
    (hu : Poly (fun i => ell (n i)) u) :
    O.Cheap n X := by
  obtain ⟨r, hr, hc⟩ := h.negligible n hu (.refl _)
  obtain ⟨k, hk⟩ := ((poly_log_ell n).trans hr).eventually_lt_pow
    (Real.tendsto_log_atTop.comp (tends n))
  refine ⟨k, hc _ ?_⟩
  filter_upwards [hk] with i hi
  rw [zero_add]
  exact (le_abs_self _).trans hi.le

theorem heavy (h : O.Tame u X) (n : I → ℕ)
    (hu : Poly (fun i => n i) u) :
    O.Heavy n X := by
  obtain ⟨r, hr, hc⟩ := h.negligible n hu (Moderate.refl _ |>.ell)
  obtain ⟨k, hk⟩ := hr.eventually_lt_pow (tends n)
  refine ⟨k, hc _ ?_⟩
  filter_upwards [hk] with i hi
  rw [zero_add]
  exact (le_abs_self _).trans hi.le

theorem tiny (h : O.Weight u w X) (n : I → ℕ)
    (hu : Poly (fun i => ell (n i)) u)
    {c : ℝ} (hc : 0 < c)
    (hw : ∀ᶠ i in comap n atTop, w i ≤ -c * (n i : ℝ)^2) :
    O.Tiny n X := by
  obtain ⟨r, hr, hcost⟩ := h.negligible n hu (.refl _)
  refine ⟨c / 2, half_pos hc, hcost _ ?_⟩
  filter_upwards [hw, hr.eventually_lt_mul (tends n) (half_pos hc),
    (tends n).eventually (eventually_ge_atTop 1)] with i hi hi' hn
  have : r i ≤ (c / 2) * (n i : ℝ)^2 :=
    (lt_of_abs_lt hi').le.trans <| mul_le_mul_of_nonneg_left (by nlinarith) (half_pos hc).le
  linarith

theorem ultra (h : O.Weight u w X) (n : I → ℕ)
    (hu : Poly (fun i => n i) u)
    (hw : ∀ k : ℕ, ∀ᶠ i in comap n atTop, w i ≤ -((n i : ℝ)^k)) :
    O.Ultra n X := by
  obtain ⟨r, hr, hc⟩ := h.negligible n hu (Moderate.refl _ |>.ell)
  intro k
  obtain ⟨j, hj⟩ := (hr.add ((Poly.refl _).pow k)).eventually_lt_pow (tends n)
  refine hc _ ?_
  filter_upwards [hw j, hj] with i hi hi'
  linarith [lt_of_abs_lt hi']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight
