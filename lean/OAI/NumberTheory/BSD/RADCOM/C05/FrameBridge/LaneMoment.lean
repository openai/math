module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.LaneAPI
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Rotation
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.ChargeMoment

/-!
# Lane moments
-/

noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss
open scoped BigOperators RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.LaneData

variable {Λ : Type} [Fintype Λ] {r : ℕ} (d : LaneData Λ r)

local notation "H" => Fin r → ℝ
local notation "P" => (Fin r → ℝ) × (Fin r → ℝ)

public section

@[expose] def scalar (j : ℕ) : ℝ := avg (gauss ℝ) (fun x ↦ x^j)

theorem scalar_two : scalar 2 = 1 := gauss_sq_real

theorem scalar_nonneg (j) : 0 ≤ scalar (2*j) :=
  avg_nonneg (by fun_prop) (fun _ ↦ (even_two_mul _).pow_nonneg _)

omit [Fintype Λ] in
theorem raw_moment_left (k : Λ) (j : ℕ) (y : H) :
    avg (gauss (H)) (fun x ↦ d.raw (x,y) k ^ (2*j)) =
      ((∑ i, (y (d.π k i))^2) / r) ^ j * scalar (2*j) := by
  let s (i) := y (d.π k i)
  let f (t : ℝ) := (t / √r) ^ (2*j)
  have h : 0 ≤ s ⬝ᵥ s := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  calc
    _ = avg (gauss (H)) (fun x ↦ f (∑ i, s i • x i)) := by
      apply avg_congr
      intro x
      simp [raw, PermCharge.slope, s, f, mul_comm]
    _ = avg (gauss ℝ) (fun x ↦ f (√(s ⬝ᵥ s) • x)) := avg_mix _ (by unfold f; fun_prop)
    _ = _ := by
      rw [scalar, ← avg_const_mul]
      apply avg_congr
      intro x
      unfold f
      rw [smul_eq_mul, pow_mul, div_pow, mul_pow, Real.sq_sqrt h, Real.sq_sqrt (by positivity),
        mul_div_right_comm, mul_pow, ← pow_mul]
      simp [dotProduct, s, sq]

private theorem moment_radius (π : Fin r → Fin r) (j : ℕ) (hr : 0 < r) :
    avg (gauss (H)) (fun y ↦ ((∑ i, (y (π i))^2) / r) ^ j) ≤ scalar (2*j) := by
  have hn : (r : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ avg (gauss (H)) (fun y ↦ ∑ i, (r:ℝ)⁻¹ * (y (π i))^(2*j)) := by
      refine avg_mono (by fun_prop) (by fun_prop) fun y ↦ ?_
      rw [div_eq_inv_mul, Finset.mul_sum]
      simp only [pow_mul]
      exact (convexOn_pow j).map_sum_le (p := fun i ↦ y (π i)^2) (w := fun _ ↦ (r:ℝ)⁻¹)
        (by intros; positivity) (by simp [hn]) (fun _ _ ↦ Set.mem_Ici.mpr (sq_nonneg _))
    _ = ∑ _i : Fin r, (r:ℝ)⁻¹ * scalar (2*j) := by
      simp only [avg_pull]
      apply Finset.sum_congr rfl
      intro i _
      rw [gauss_eval (π i) (f := fun x : ℝ ↦ x ^ (2*j)) (by fun_prop)]
      rfl
    _ = _ := by simp [hn]

@[fun_prop] theorem pleasant_raw : Pleasant d.raw := by
  change Pleasant (fun z : P ↦ d.rawBi z.1 z.2)
  fun_prop

@[fun_prop] theorem pleasant_c : Pleasant d.c := by
  change Pleasant (fun z : P ↦ d.cBi z.1 z.2)
  fun_prop

@[fun_prop] theorem pleasant_slope : Pleasant d.slope := by
  unfold slope; fun_prop

@[fun_prop] theorem pleasant_moment (j) : Pleasant (d.moment j) := by
  unfold moment; fun_prop

@[fun_prop] theorem pleasant_rawSq : Pleasant d.rawSq := by
  unfold rawSq dot; fun_prop

@[fun_prop] theorem pleasant_fee : Pleasant d.fee := by
  unfold fee quart; fun_prop

namespace Valid
variable {d} (hd : d.Valid)
include hd

theorem raw_moment (k) (j : ℕ) :
    avg (gauss (P)) (fun z ↦ d.raw z k ^ (2*j)) ≤ scalar (2*j) ^ 2 := by
  rw [gauss_fubini_symm (by fun_prop)]
  simp_rw [raw_moment_left]
  rw [avg_mul_const, sq]
  exact mul_le_mul_of_nonneg_right (moment_radius _ j hd.pos) (scalar_nonneg j)

private theorem weighted_le {f : Λ → ℝ} {C : ℝ} (h : ∀ i, f i ≤ C) :
    ∑ i, d.w i * f i ≤ C :=
  calc
    _ ≤ ∑ i, d.w i * C :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (hd.nonneg i)
    _ = _ := by rw [← Finset.sum_mul, hd.sum, one_mul]

theorem avg_rawSq :
    avg (gauss (P)) d.rawSq ≤ 1 := by
  unfold rawSq dot
  simp only [avg_pull, ← sq]
  apply hd.weighted_le
  intro i
  simpa only [Nat.mul_one, scalar_two, one_pow] using hd.raw_moment i 1

theorem avg_slope_sq :
    avg (gauss (P)) (fun z ↦ ‖d.slope z‖ ^ 2) ≤ 1 :=
  (avg_mono (by fun_prop) (by fun_prop) hd.norm_slope_le).trans hd.avg_rawSq

private theorem jensen (f : Λ → ℝ) {p : ℕ} (hp : Even p) :
    (∑ i, d.w i * f i) ^ p ≤ ∑ i, d.w i * f i ^ p :=
  hp.convexOn_pow.map_sum_le (fun i _ ↦ hd.nonneg i) hd.sum (fun _ _ ↦ Set.mem_univ _)

theorem avg_slope_fourth :
    avg (gauss (P)) (fun z ↦ ‖d.slope z‖ ^ 4) ≤ scalar 4 ^ 2 := by
  calc
    _ ≤ avg (gauss (P)) (fun z ↦ ∑ i, d.w i * d.raw z i ^ 4) := by
      refine avg_mono (by fun_prop) (by fun_prop) fun z ↦ ?_
      simp only [show 4 = 2*2 from rfl, pow_mul]
      refine (pow_le_pow_left₀ (sq_nonneg _) (hd.norm_slope_le z) 2).trans ?_
      simp only [rawSq, dot, ← sq]
      exact hd.jensen _ even_two
    _ ≤ _ := by
      simp only [avg_pull]
      exact hd.weighted_le fun i ↦ hd.raw_moment i 2

theorem mean_moment (j : ℕ) :
    avg (gauss (P)) (fun z ↦ d.mean z ^ (2*j)) ≤ scalar (2*j) ^ 2 := by
  unfold mean
  refine (avg_mono (by fun_prop) ?_ (fun z ↦ hd.jensen (d.raw z) (even_two_mul j))).trans ?_
  · fun_prop
  simp only [avg_pull]
  exact hd.weighted_le fun i ↦ hd.raw_moment i j

theorem c_moment (k) (j : ℕ) :
    avg (gauss (P)) (fun z ↦ d.c z k ^ (2*j)) ≤ 2 ^ (2*j) * scalar (2*j) ^ 2 := by
  by_cases hc : d.centered = true
  · calc
      _ ≤ avg (gauss (P)) (fun z ↦ 2 ^ (2*j) *
            (d.raw z k ^ (2*j) + d.mean z ^ (2*j)) / 2) := by
        refine avg_mono (by fun_prop) (by unfold mean; fun_prop) fun z ↦ ?_
        have h := (even_two_mul j).convexOn_pow.2
          (Set.mem_univ (2*d.raw z k)) (Set.mem_univ (-(2*d.mean z)))
          (show (0:ℝ) ≤ 2⁻¹ by norm_num) (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
        simp only [smul_eq_mul, (even_two_mul j).neg_pow, mul_pow] at h
        rw [show (2:ℝ)⁻¹ * (2*d.raw z k) + 2⁻¹ * -(2*d.mean z) =
          d.c z k by rw [c, ite_eq_left hc]; ring] at h
        exact h.trans_eq (by ring)
      _ ≤ _ := by
        simp only [avg_pull]
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [hd.raw_moment k j, hd.mean_moment j]
  · simp only [c, ite_eq_right hc]
    exact (hd.raw_moment k j).trans
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num)))

theorem avg_moment (j : ℕ) :
    avg (gauss (P)) (fun z ↦ d.moment j (d.slope z)) ≤
      2 ^ (2*j+2) * scalar (2*j+2) ^ 2 := by
  simp only [slope, hd.moment_pack, avg_pull]
  exact hd.weighted_le fun i ↦ hd.c_moment i (j+1)

theorem avg_fee :
    avg (gauss (P)) d.fee ≤ (scalar 4 + scalar 4) + 1 := by
  unfold fee quart
  rw [avg_add, avg_div, avg_add]
  refine add_le_add ?_ hd.avg_rawSq
  have h : avg (gauss (H)) (fun x ↦ ∑ i, x i ^ 4) = r * scalar 4 := by
    rw [avg_sum]
    simp_rw [fun i ↦ gauss_eval i (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)]
    simp [scalar]
  rw [gauss_fubini (by fun_prop), gauss_fubini_symm (by fun_prop)]
  simp only [avg_const, h]
  rw [← mul_add, mul_div_cancel_left₀ _ (by exact_mod_cast hd.pos.ne')]

end Valid

open PermCharge

local notation "S" => Signs (Fin r)

/-- Comparison slope at signs. -/
@[expose] def sign (z : S) : d.U :=
  d.pack (d.center (fun i ↦ single (d.π i) z))

theorem sum_sign {n} (z : Fin n → S) :
    ∑ j, d.sign (z j) = d.pack (d.center (fun i ↦ pooled (d.π i) z)) := by
  rw [show (fun i ↦ pooled (d.π i) z) = ∑ j, (fun i ↦ single (d.π i) (z j)) by
      ext; rw [pooled, Finset.sum_apply], map_sum, map_sum]
  rfl

namespace Valid
variable {d} (hd : d.Valid)
include hd

private theorem second {α : Type*} [Fintype α] (f : α → Λ → ℝ) {M : ℝ}
    (h : ∀ i, 𝔼 z, f z i ^ 2 ≤ M) :
    𝔼 z, ‖d.pack (d.center (f z))‖ ^ 2 ≤ M := by
  simp_rw [hd.norm_pack]
  calc
    _ ≤ 𝔼 z, d.dot (f z) (f z) := Finset.expect_le_expect fun z _ ↦ hd.dot_center_le _
    _ ≤ M := by
      simp_rw [dot, ← sq, Finset.expect_sum_comm, ← Finset.mul_expect]
      exact hd.weighted_le h

theorem expect_sign_sq : 𝔼 z, ‖d.sign z‖ ^ 2 ≤ 1 := by
  have : NeZero r := ⟨hd.pos.ne'⟩
  exact hd.second (fun z i ↦ single (d.π i) z) (fun i ↦ (expect_single_sq _).le)

theorem expect_sum_sign_sq (n : ℕ) :
    𝔼 z : Fin n → S, ‖∑ j, d.sign (z j)‖ ^ 2 ≤ n := by
  simp_rw [sum_sign]
  exact hd.second (fun z i ↦ pooled (d.π i) z) (fun i ↦ expect_pooled_sq_le _)

omit hd in
private theorem expect_le_sqrt {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ}
    {M : ℝ} (h : 𝔼 z, f z ^ 2 ≤ M) : 𝔼 z, f z ≤ √M := by
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ h
  have ha : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.card_univ, Finset.mul_sum]
  exact even_two.convexOn_pow.map_sum_le (p := f) (w := fun _ ↦ (Fintype.card α : ℝ)⁻¹)
    (by intros; positivity) (by simp [ha]) (fun _ _ ↦ Set.mem_univ _)

theorem expect_sign : 𝔼 z, ‖d.sign z‖ ≤ 1 :=
  (expect_le_sqrt hd.expect_sign_sq).trans_eq Real.sqrt_one

theorem expect_sum_sign (n : ℕ) :
    𝔼 z : Fin n → S, ‖∑ j, d.sign (z j)‖ ≤ √n :=
  expect_le_sqrt (hd.expect_sum_sign_sq n)

end Valid
end
end OAI.NumberTheory.BSD.RADCOM.LaneData
