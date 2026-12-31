module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DyadicEnvelope
import Mathlib.Analysis.Calculus.ContDiff.RCLike -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Stub.SobRKernel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Symbol estimates: rapid tails on both sides of the band

For the dyadic pieces defined in `Sob.R.Basic`:

* `anaSym_decay` and `anaSym_val_decay`: the analysis symbol
  at `p = 2^n` (difference between this low pass and the previous one)
  decays like `near n ⟨ξ⟩` to any power — also after scale-normalized
  derivatives. For power `m`, pay aperture loss `r^{-m}`.
* `synthSym_val_decay`: value estimate also for the synthesis symbol.
* `hasSum_anaSym`: absolute convergence and telescoping to 1.

Proof: the two low passes are close to the same constant 0 or 1,
according to which side we are on (see `pair_bounds`, drawing on
`Sob.R.Kernel`; `cap` fixes the constant when differentiating). Both
analysis and synthesis polynomials vanish on the resulting constant pair.
This works even for n=0 with "previous" defined as zero: always on
the high side `⟨ξ⟩ ≥ 2^n`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Stub

set_option autoImplicit false

public section
noncomputable section

open scoped Price

open DyadicEnvelope
open scoped ContDiff

variable {d : ℕ}

theorem sym_high (d k m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) (w : List (Fin d)), w.length ≤ k →
      ∀ ξ, ‖pds w (a.sym n) ξ‖ ≤
        C / a.r ^ m * (2^n / br ξ)^m / (2^n)^w.length := /-impl-/ by
  obtain ⟨C, hC, H⟩ := sym_decay d k m
  refine ⟨C, hC, fun a n w hw ξ => (H a n w hw ξ).trans ?_⟩
  have h : br ξ ≤ (2:ℝ)^n * br (((2:ℝ)^n)⁻¹ • ξ) := by
    rw [← brR_of_div (by positivity)]
    apply brR_mono
    rw [abs_one, abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
    exact one_le_pow₀ one_le_two
  price +logs only [h, hC, a.pos, br_pos ξ]

theorem smooth_prevSym (a : Stub d) (n : ℕ) : ContDiff ℝ ∞ (a.prev n) := /-impl-/ by
  cases n
  · exact contDiff_const
  · exact a.smooth_sym _

theorem smooth_anaSym (a : Stub d) (n : ℕ) : ContDiff ℝ ∞ (a.anaSym n) := /-impl-/
  (a.smooth_sym n).sub (a.smooth_prevSym n)

-- begin internal

private def cap (n : ℕ) (x : ℝ) : ℂ := if x/2^n < 2^n/x then 1 else 0

private theorem adjust {B D x y p q : ℝ} {k j m : ℕ} (hq : 0 < q)
    (h : q ≤ 2*p) (hj : j ≤ k) (hB : 0 < B) (hD : B ≤ D) (hx : 0 < x) (hy : x ≤ 2*y) :
    B * x^m / p^j ≤ D * 2^(k+m) * y^m / q^j := by
  have hp := pos_of_mul_pos_right (hq.trans_le h) zero_le_two
  rw [div_le_div_iff₀ (pow_pos hp j) (pow_pos hq j)]
  calc
    _ ≤ D * (2*y)^m * (2^k * p^j) := by
      refine mul_le_mul_of_nonneg (mul_le_mul hD (pow_le_pow_left₀ hx.le hy _)
        (by positivity) (hB.le.trans hD)) ?_ (by positivity) (by positivity)
      refine (pow_le_pow_left₀ hq.le h _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (by positivity)
    _ = _ := by ring

private theorem pair_bounds (d k m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) (w : List (Fin d)), w.length ≤ k →
      ∀ ξ, let t := cap n (br ξ)
           let R := C / a.r ^ m * near n (br ξ)^m / (2^n)^w.length
           ‖pds w (fun y => a.sym n y - t) ξ‖ ≤ R ∧
           ‖pds w (fun y => a.prev n y - t) ξ‖ ≤ R := by
  obtain ⟨A, hA, HA⟩ := sym_high d k m
  obtain ⟨B, hB, HB⟩ := sym_error d k m
  let C := (A+B) * (2:ℝ)^(k+m)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro a n w hw ξ t R
  have hx := br_pos ξ
  have hr := pow_pos a.pos m
  have ha : a.r ≤ 1 := le_trans (le_add_of_nonneg_left (norm_nonneg _)) a.small
  have H (i : ℕ) (h₁ : (2:ℝ)^i ≤ 2^n) (h₂ : (2:ℝ)^n ≤ 2*2^i) :
      ‖pds w (fun y => a.sym i y - t) ξ‖ ≤ R := by
    unfold t cap R near C
    rw [mul_div_right_comm (A+B)]
    split_ifs with h
    · rw [min_eq_left h.le]
      apply (HB a i w hw ξ).trans
      rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div]
      refine adjust (by positivity) h₂ hw hB ?_ (by positivity) ?_
      · exact (le_div_iff₀ hr).mpr ((mul_le_of_le_one_right hB.le
          (pow_le_one₀ a.pos.le ha)).trans (le_add_of_nonneg_left hA.le))
      · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        linear_combination (br ξ)*h₂
    · rw [min_eq_right (le_of_not_gt h)]
      simp only [sub_zero]
      apply (HA a i w hw ξ).trans
      refine adjust (by positivity) h₂ hw (by positivity) ?_ (by positivity) ?_
      · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hB.le) hr.le
      · exact (div_le_div_of_nonneg_right h₁ hx.le).trans
          (le_mul_of_one_le_left (by positivity) one_le_two)
  have h := H n le_rfl (le_mul_of_one_le_left (by positivity) one_le_two)
  refine ⟨h, ?_⟩
  cases n with
  | zero =>
    have ht : t = 0 := ite_eq_right (by
      rw [pow_zero, div_one, not_lt]
      exact ((div_le_one hx).mpr (one_le_br ξ)).trans (one_le_br _))
    simp only [ht, prev, Pi.zero_apply, sub_zero, pds_zero, norm_zero]
    exact (norm_nonneg _).trans h
  | succ i =>
    apply H i (pow_le_pow_right₀ one_le_two (Nat.le_succ _))
    rw [pow_succ, mul_comm]

-- end internal

theorem anaSym_decay (d k m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) (w : List (Fin d)), w.length ≤ k →
      ∀ ξ, ‖pds w (a.anaSym n) ξ‖ ≤
        C / a.r ^ m * near n (br ξ)^m / (2^n)^w.length := /-impl-/ by
  obtain ⟨C, hC, H⟩ := pair_bounds d k m
  refine ⟨C+C, add_pos hC hC, ?_⟩
  intro a n w hw ξ
  let t := cap n (br ξ)
  have hsub (f : X d → ℂ) (hf : ContDiff ℝ ∞ f) :
      CAt w.length (fun y => f y - t) ξ :=
    ((hf.sub (contDiff_const (c := t))).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have he : a.anaSym n = fun y => (a.sym n y - t) - (a.prev n y - t) := by
    funext y
    rw [sub_sub_sub_cancel_right]
    rfl
  rw [he, pds_sub w (hsub _ (a.smooth_sym n)) (hsub _ (a.smooth_prevSym n)),
    add_div, add_mul, add_div]
  exact (norm_sub_le ..).trans (add_le_add (H a n w hw ξ).1 (H a n w hw ξ).2)

theorem anaSym_val_decay (d m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) ξ,
      ‖a.anaSym n ξ‖ ≤ C / a.r ^ m * near n (br ξ)^m := /-impl-/ by
  obtain ⟨C, hC, H⟩ := anaSym_decay d 0 m
  exact ⟨C, hC, fun a n ξ => by simpa using H a n [] le_rfl ξ⟩

/-- Uniform bound, no aperture loss. -/
theorem sym_uniform (d : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) ξ, ‖a.sym n ξ‖ ≤ C := /-impl-/ by
  obtain ⟨C, hC, H⟩ := sym_high d 0 0
  exact ⟨C, hC, fun a n ξ => by simpa using H a n [] le_rfl ξ⟩

theorem sum_range_anaSym (a : Stub d) (N : ℕ) (ξ : X d) :
    ∑ n ∈ Finset.range (N+1), a.anaSym n ξ = a.sym N ξ := /-impl-/ by
  induction N with
  | zero => simp [anaSym, prev]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, anaSym, prev, add_sub_cancel]

theorem sum_norm_anaSym (d : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (ξ : X d) (s : Finset ℕ),
      ∑ n ∈ s, ‖a.anaSym n ξ‖ ≤ C / a.r := /-impl-/ by
  obtain ⟨A, hA, HA⟩ := anaSym_val_decay d 1
  obtain ⟨B, hB, HB⟩ := sum_near (δ := 1) zero_lt_one
  refine ⟨A*B, mul_pos hA hB, ?_⟩
  intro a ξ s
  apply (Finset.sum_le_sum fun n _ => HA a n ξ).trans
  simp only [pow_one, ← Finset.mul_sum]
  rw [mul_div_right_comm]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hA.le a.pos.le)
  simpa only [Real.rpow_one] using HB _ (br_pos ξ) s

open Filter
open scoped Topology

theorem tendsto_sym (a : Stub d) (ξ : X d) :
    Tendsto (fun n => a.sym n ξ) atTop (𝓝 1) := /-impl-/ by
  obtain ⟨A, _, HA⟩ := sym_error d 0 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (g := fun n => A * (br ξ / 2^n)) (fun _ => norm_nonneg _)
  · exact fun n => by simpa using HA a n [] le_rfl ξ
  · have h := (tendsto_const_nhds (x := A)).mul
      (tendsto_const_nhds (x := br ξ) |>.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    simpa only [mul_zero] using h

theorem hasSum_anaSym (a : Stub d) (ξ : X d) :
    HasSum (fun n => a.anaSym n ξ) 1 := /-impl-/ by
  obtain ⟨_, _, H⟩ := sum_norm_anaSym d
  have hs := summable_of_sum_le (fun _ => norm_nonneg _) (H a ξ)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs]
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [sum_range_anaSym] using a.tendsto_sym ξ

theorem synthSym_val_decay (d m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) ξ,
      ‖a.synthSym n ξ‖ ≤ C / a.r ^ m * near n (br ξ)^m := /-impl-/ by
  obtain ⟨A, hA, HA⟩ := sym_uniform d
  obtain ⟨B, hB, HB⟩ := pair_bounds d 0 m
  let f (z : ℂ × ℂ) := 3*(z.1+z.2)-2*(z.1^2+z.1*z.2+z.2^2)
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 (max A 1)) (isCompact_closedBall ..)
  refine ⟨(K+1)*B, by positivity, ?_⟩
  intro a n ξ
  have hp : ‖a.prev n ξ‖ ≤ A := by
    cases n
    · simpa only [prev, Pi.zero_apply, norm_zero] using hA.le
    exact HA a _ ξ
  have h := HB a n [] le_rfl ξ
  simp only [List.length_nil, pow_zero, div_one, pds_nil] at h
  rw [mul_div_assoc, mul_assoc]
  let t := cap n (br ξ)
  have ht : ‖t‖ ≤ 1 ∧ f (t, t) = 0 := by
    simp only [f, t, cap]
    split_ifs <;> norm_num
  change ‖f (a.sym n ξ, a.prev n ξ)‖ ≤ _
  rw [← sub_zero (f _), ← ht.2]
  refine (lipschitzOnWith_iff_norm_sub_le.mp hK ?_ ?_).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) (max_le h.1 h.2)
      (norm_nonneg _) (by positivity))
  · rw [mem_closedBall_zero_iff]
    exact le_max_of_le_left (max_le (HA _ _ _) hp)
  · rw [mem_closedBall_zero_iff]
    exact le_max_of_le_right (max_le ht.1 ht.1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Stub
