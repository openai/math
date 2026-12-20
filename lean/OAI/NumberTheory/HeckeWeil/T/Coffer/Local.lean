module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Local
public import OAI.NumberTheory.HeckeWeil.T.Coffer.Places

/-!
# Column bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
open Tensor

variable {K : Type} [Field K] [NumberField K] [Ports K]

namespace Small
variable {t : FinPorts K} {x y : K} {a b : ℝ}

lemma mono (hx : Small t a x) (h : a ≤ b) : Small t b x :=
  le_trans hx (two_mono h)

lemma zero : Small t a (0 : K) := by
  rw [Small, map_zero]; positivity

lemma of_int (h : IsIntegral ℤ x) : Small t 0 x := by
  rw [Small, Real.rpow_zero]
  exact t.val.abv_le_one ⟨x, h⟩

lemma neg (hx : Small t a x) : Small t a (-x) := by
  simpa [Small] using hx

lemma mul (hx : Small t a x) (hy : Small t b y) : Small t (a + b) (x * y) := by
  rw [Small, map_mul, two_add]
  exact mul_le_mul hx hy (t.val.abv.nonneg _) (by positivity)

lemma add (hx : Small t a x) (hy : Small t a y) : Small t a (x + y) :=
  (t.val.isNonarchimedean ..).trans (max_le hx hy)

lemma sum {I : Type*} (s : Finset I) (f : I → K) (h : ∀ i ∈ s, Small t a (f i)) :
    Small t a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Small

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Log-Frobenius (or nonarch size) bound. -/
def Fits (t : Till K) (v : X → K) (a : ℝ) : Prop :=
  match t with
  | .inl t => ∀ x, Small t a (v x)
  | .inr σ => ∑ x, ‖σ.embedding (v x)‖ ^ 2 ≤ ((2 : ℝ) ^ a) ^ 2

namespace Fits

variable {t : Till K} {σ : NumberField.InfinitePlace K} {a b : ℝ} {v w : X → K}

theorem zero : Fits t (0 : X → K) a := by
  cases t with
  | inl => exact fun x => Small.zero
  | inr => simp [Fits, sq_nonneg]

theorem neg (h : Fits t v a) : Fits t (-v) a := by
  cases t with
  | inl => exact fun x => (h x).neg
  | inr => simpa [Fits] using h

theorem mono (h : Fits t v a) (e : a ≤ b) : Fits t v b := by
  cases t with
  | inl => exact fun x => (h x).mono e
  | inr =>
    simp only [Fits] at h ⊢
    exact h.trans (pow_le_pow_left₀ (by positivity) (two_mono e) _)

theorem comap (h : Fits t v a) (e : Y ≃ X) : Fits t (v ∘ e) a := by
  cases t with
  | inl => exact fun x => h _
  | inr =>
    simp only [Fits, Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h

theorem entry (h : Fits (.inr σ) v a) (x) :
    ‖σ.embedding (v x)‖ ≤ (2 : ℝ) ^ a :=
  le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun y => ‖σ.embedding (v y)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans
      (show (∑ y, ‖σ.embedding (v y)‖ ^ 2) ≤ ((2 : ℝ) ^ a) ^ 2 from h))
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)

theorem prod {u : Y → K} (h : Fits t v a) (k : Fits t u b) :
    Fits t (tmul v u) (a + b) := by
  cases t with
  | inl => exact fun _ => (h _).mul (k _)
  | inr =>
    simp only [Fits] at h k ⊢
    simp_rw [Fintype.sum_prod_type, tmul_apply, map_mul, norm_mul, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [two_add, mul_pow]
    exact mul_le_mul h k (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem add (h : Fits t v a) (k : Fits t w a) :
    Fits t (v + w) (a + 1) := by
  cases t with
  | inl => exact fun x => ((h x).add (k x)).mono (by linarith)
  | inr σ =>
    simp only [Fits, Pi.add_apply, map_add] at h k ⊢
    have p (z u : ℂ) : ‖z + u‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖u‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) _).trans
        (by nlinarith only [sq_nonneg (‖z‖ - ‖u‖)])
    refine (Finset.sum_le_sum fun _ _ => p ..).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, two_add, Real.rpow_one]
    linarith only [h, k]

end Fits

theorem solid_fits {v : X → K} (h : IntegralEntries v) :
    ∃ a : ℝ, ∀ t, Fits t v a := by
  obtain ⟨c, hc⟩ :=
    (Set.finite_range (fun σ : NumberField.InfinitePlace K =>
      ∑ x, ‖σ.embedding (v x)‖ ^ 2)).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  rintro (_ | σ)
  · exact fun x => (Small.of_int (h x)).mono (by positivity)
  · simp only [Fits, Real.rpow_natCast]
    refine (hc (Set.mem_range_self σ)).trans (hn.le.trans ?_)
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem Fits.unit [Unique X] (t : Till K) : Fits t (fun _ : X => 1) 0 := by
  cases t with
  | inl => exact fun _ => Small.of_int isIntegral_one
  | inr => simp [Fits]

theorem Fits.pow {t : Till K} {v : X → K} {a}
    (h : Fits t v a) (n : ℕ) :
    Fits t (tpow v n) (n * a) := by
  induction n with
  | zero =>
    rw [show tpow v 0 = (fun _ => 1) by funext; simp, Nat.cast_zero, zero_mul]
    exact unit t
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n + 1) => X)).symm
    have eq : tpow v (n + 1) = tmul v (tpow v n) ∘ e := by
      funext x
      exact Fin.prod_univ_succ _
    rw [eq, Nat.cast_succ, add_mul, one_mul, add_comm _ a]
    exact (h.prod ih).comap e

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
