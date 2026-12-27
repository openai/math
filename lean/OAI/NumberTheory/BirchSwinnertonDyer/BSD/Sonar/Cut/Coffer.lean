module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Locker
import Mathlib.Analysis.PSeries

/-!
# Consequences of the mass estimates
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open Real

variable {m : ℂ → ℝ} {d a : ℝ}
variable (h : Shoal m d)

private lemma freq_slab {z : ℂ} {x : ℝ} (hx : 0 ≤ x) (hz : |z.im| ∈ Set.Icc x (x+1)) :
    Slab ⌊log (x+1)⌋₊ z := by
  have h0 : 0 < x+1 := by positivity
  constructor
  · refine hz.2.trans ((log_le_iff_le_exp h0).mp ?_)
    linarith [Nat.lt_floor_add_one (log (x+1))]
  · refine ((le_log_iff_exp_le h0).mp (Nat.floor_le (log_nonneg (by linarith)))).trans ?_
    linarith [hz.1, Complex.abs_im_le_norm z]

namespace Shoal
include h

/-- Unit bin by absolute offset. -/
private lemma pair (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : Finset ℂ) (y k : ℝ),
    (∀ z ∈ s, Slab n z) → (∀ z ∈ s, |z.im - y| ∈ Set.Icc k (k+1)) →
    ∑ z ∈ s, weight m a z ≤ C * price d n := by
  obtain ⟨C,hC,e⟩ := h.bin h.bay ha
  refine ⟨2*C, by positivity, ?_⟩
  intro n s y k g box
  rw [mul_assoc]
  refine sum_split (fun z => 0 ≤ z.im - y) (fun r sub same =>
    e n r (fun z hz => g z (sub hz)) (fun z hz w hw => ?_))
  obtain ⟨l,u⟩ := box z (sub hz)
  obtain ⟨p,q⟩ := box w (sub hw)
  rw [rpow_zero]
  rcases same with same|same
  · rw [abs_of_nonneg (same z hz)] at l
    rw [abs_of_nonneg (same w hw)] at p
    rw [abs_le] at *
    constructor <;> linarith
  · rw [abs_of_neg (not_le.mp (same z hz))] at l
    rw [abs_of_neg (not_le.mp (same w hw))] at p
    rw [abs_le] at *
    constructor <;> linarith

lemma row (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : Finset ℂ),
    (∀ z ∈ s, Slab n z) → ∀ y : ℝ,
    ∑ z ∈ s, weight m a z * (1+(z.im-y)^2)⁻¹ ≤ C * price d n := by
  have hs : Summable (fun j : ℕ => (1+(j:ℝ)^2)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    refine .of_nonneg_of_le (fun _ => by positivity) ?_
      ((summable_nat_add_iff 1).mpr (summable_nat_pow_inv.mpr (by decide : 1 < 2)))
    intro n
    gcongr
    linarith
  obtain ⟨C,hC,e⟩ := h.pair ha
  refine ⟨C * ∑' j : ℕ, (1+(j:ℝ)^2)⁻¹, by positivity, ?_⟩
  intro n s g y
  have := price_nonneg d n
  rw [mul_right_comm]
  refine group_tsum (fun z => ⌊|z.im-y|⌋₊) hs (fun _ => by positivity) (by positivity) ?_
  intro j r hr
  have box z (hz : z ∈ r) : |z.im-y| ∈ Set.Icc (j:ℝ) (j+1) :=
    (hr z hz).2 ▸ ⟨Nat.floor_le (abs_nonneg _), (Nat.lt_floor_add_one _).le⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (e n r y j (fun z hz => g z (hr z hz).1) box)
    (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  apply mul_le_mul_of_nonneg_left _ weight_nonneg
  rw [← sq_abs (z.im-y)]
  gcongr
  exact (box z hz).1

lemma low (t : Taut m d) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 2 ≤ H → ∀ s : Finset ℂ,
    (∀ z ∈ s, |z.im| ≤ H) → ∑ z ∈ s, weight m a z ≤ C * log H ^ 2 := by
  obtain ⟨C,hC,e⟩ := h.slab_total t ha
  refine ⟨16*C, by positivity, ?_⟩
  intro H hH s hs
  let N := ⌊log (H+1)⌋₊
  have hN : (N : ℝ)+1 ≤ 4 * log H := by
    have l := Nat.floor_le (log_nonneg (by linarith : 1 ≤ H+1))
    have g : log (H+1) ≤ log (H^2) := log_le_log (by linarith) (by nlinarith)
    rw [log_pow] at g
    norm_num at g
    dsimp [N]
    linarith [log_le_log (by norm_num) hH, one_sub_inv_le_log_of_pos (x:=2) (by norm_num)]
  calc
    _ ≤ ∑ _n ∈ Finset.range (N+1), C * (N+1) := by
      refine group_bound (g := fun z => ⌊log (|z.im|+1)⌋₊) ?_ ?_
      · intro z hz
        simp only [Finset.mem_range, Nat.lt_succ_iff]
        unfold N; gcongr; exact hs z hz
      · intro n hn r hr
        have g z hz : Slab n z :=
          (hr z hz).2 ▸ freq_slab (abs_nonneg _) ⟨le_rfl, by linarith⟩
        refine (e n r g).trans ?_
        gcongr
        exact Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    _ = C * (N+1)^2 := by simp; ring
    _ ≤ C * (4 * log H)^2 := by gcongr
    _ = _ := by ring

lemma early (t : Taut m d) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (y : ℝ), a ≤ y →
    ‖∑ z ∈ h.through n, slice m z y‖ ≤ C * (n+1:ℝ)^2 := by
  obtain ⟨C,hC,e⟩ := h.low t ha
  refine ⟨C,hC,fun n y hy => ?_⟩
  have k := e (exp (n+1)) (by linarith [add_one_le_exp ((n:ℝ)+1)]) (h.through n) (by
    intro z hz
    refine (Complex.abs_im_le_norm z).trans ((norm_lt_exp_shell z).le.trans ?_)
    gcongr; exact (h.mem_through.mp hz).1.le)
  rw [log_exp] at k
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun _ _ =>
    h.norm_slice_le _ (Or.inl hy))).trans k)

end Shoal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
