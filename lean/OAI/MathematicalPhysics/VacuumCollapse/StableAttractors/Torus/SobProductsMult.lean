module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.MultBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsConv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Fourier multiplier bounds and commutators

Discrete multipliers with control on one difference at comparable
frequencies (`MultBd`). Including restrictions of C¹ symbols, and
the model `wt^q`. We extract the full derivative gain in commuting
against multiplication by a high-Sobolev function.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

public section
noncomputable section

open scoped Price

variable {d : ℕ} {q M : ℝ} {m : D d}

theorem MultBd.nonneg (hm : MultBd q m M) : 0 ≤ M := /-impl-/ by
  simpa only [wt_zero, Real.one_rpow, mul_one] using (norm_nonneg _).trans (hm.bound 0)

theorem MultBd.mono (hm : MultBd q m M) {M' : ℝ} (h : M ≤ M') : MultBd q m M' := /-impl-/ by
  refine ⟨fun k => (hm.bound k).trans ?_, fun k l hkl => (hm.diff k l hkl).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right h (by positivity)
  · rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)

theorem MultBd.op (hm : MultBd q m M) {s t : ℝ} (hst : t + q ≤ s) :
    (tor d).Op s (tor d) t (fun u => m * u) M := /-impl-/ by
  refine op_multiplier fun k => (hm.bound k).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_wt k) (by price)) hm.nonneg

-- begin internal

private theorem br_step {k l : Z d} (h : wt (k-l) ≤ wt l / 2) {z : X d}
    (hz : z ∈ segment ℝ (lat l) (lat k)) (s : ℝ) :
    br z ^ s ≤ (2:ℝ)^|s| * wt l ^ s := by
  rw [segment_eq_image'] at hz
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [← lat_sub]
  let y := t • lat (k-l)
  have hy : br y ≤ br (lat l) / 2 := by
    apply le_trans (br_smul_le t _)
    rw [abs_of_nonneg ht0, max_eq_left ht1, one_mul]
    exact h
  change br (lat l + y) ^ s ≤ _ * br (lat l) ^ s
  refine rpow_le_of_comparable (br_pos _) (br_pos _) zero_lt_two ?_ ?_ _
  · price [br_add (lat l) y, br_pos (lat l)]
  · have := br_sub (lat l + y) y
    rw [add_sub_cancel_right] at this
    price

-- end internal

/-- Obtain discrete multiplier symbol bounds by restriction. -/
theorem multBd_of_C1 (d : ℕ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : X d → ℂ) (M : ℝ), ContDiff ℝ 1 p →
      (∀ ξ, ‖p ξ‖ ≤ M * br ξ ^ q) →
      (∀ i ξ, ‖pd i p ξ‖ ≤ M * br ξ ^ (q - 1)) →
      MultBd q (fun k => p (lat k)) (C * M) := /-impl-/ by
  obtain ⟨K, hK, op⟩ := (Pi.basisFun ℝ (Fin d)).exists_opNorm_le (F := ℂ)
  let D := (2:ℝ)^|q-1|
  let C := 1 + K * D
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro p M hp h₀ h₁
  have hM : 0 ≤ M := by
    simpa only [br_zero, Real.one_rpow, mul_one] using (norm_nonneg _).trans (h₀ 0)
  constructor
  · intro k
    exact (h₀ _).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM hC)
      (by positivity))
  intro k l h
  have hb : ∀ x ∈ segment ℝ (lat l) (lat k),
      ‖fderiv ℝ p x‖ ≤ K * (M * (D * wt l ^ (q-1))) := by
    intro x hx
    apply op (by positivity)
    intro i
    rw [Pi.basisFun_apply]
    exact (h₁ i x).trans
      (mul_le_mul_of_nonneg_left (br_step h hx (q-1)) hM)
  have hi := (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hp.differentiable one_ne_zero x) hb (left_mem_segment ..) (right_mem_segment ..)
  rw [← lat_sub] at hi
  apply hi.trans
  have hd : ‖lat (k-l)‖ ≤ wt (k-l) := norm_le_br _
  unfold C
  linear_combination (K*D*M*wt l^(q-1))*hd + (wt (k-l)*wt l^(q-1))*hM

theorem multBd_wt (d : ℕ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ MultBd q (fun k : Z d => ((wt k ^ q : ℝ) : ℂ)) C := /-impl-/ by
  let f (x : ℝ) := x ^ q
  have H : ContDiffOn ℝ 1 f (Set.Icc (1/2) 2) :=
    contDiffOn_id.rpow_const_of_ne (fun x hx => (lt_of_lt_of_le (by norm_num) hx.1).ne')
  obtain ⟨C, hC⟩ := H.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨max 1 C, by positivity, ?_, ?_⟩
  · intro k
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (by positivity) (le_max_left ..)
  intro k l h
  have hl := wt_pos l
  have hd : |wt k - wt l| ≤ wt (k-l) := by
    have h₁ := wt_add (k-l) l
    have h₂ := wt_sub k (k-l)
    rw [sub_add_cancel] at h₁
    rw [sub_sub_cancel] at h₂
    price only [h₁, h₂]
  have hx : wt k / wt l ∈ Set.Icc (1/2) 2 := by
    rw [Set.mem_Icc, div_le_iff₀ hl, le_div_iff₀ hl]
    price only [hl, hd, h]
  have lip := hC.dist_le_mul _ hx _ (by norm_num : (1:ℝ) ∈ Set.Icc (1/2) 2)
  unfold f at lip
  rw [Real.dist_eq, Real.dist_eq, Real.one_rpow, Real.div_rpow (wt_nonneg _) hl.le,
    div_sub_one (by positivity), div_sub_one hl.ne', abs_div, abs_div,
    abs_of_pos (by positivity : 0 < wt l ^ q), abs_of_pos hl,
    div_le_iff₀ (by positivity)] at lip
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply lip.trans
  rw [← mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub_one hl.ne']
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_right ..) hd (abs_nonneg _) (by positivity)) (by positivity)

/-- Tame commutator. The first pair of input norms handles low coefficient
frequencies by differencing the symbol; the second pair handles the rest. -/
theorem bd_comm_mulD_mixed (d : ℕ) (q s r a b : ℝ)
    (hr : d / 2 + 1 < r)
    (ha : s ≤ a) (ha' : s + q ≤ a)
    (hab : 0 ≤ a + b) (hab' : q ≤ a + b)
    (hd : d / 2 + s + q < a + b) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃m f u M A B A' B'⦄,
      MultBd q m M →
      (tor d).Bd r f A → (tor d).Bd (s + q - 1) u B →
      (tor d).Bd a f A' → (tor d).Bd b u B' →
      (tor d).Bd s (m * mulD f u - mulD f (m * u)) (C * M * (A * B + A' * B')) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := bil_mixed d 1 (q-1) 0 q s r (s+q-1) a b
    (by price only []) (by price only [hr]) (by simpa) (by simpa) hab (by simpa) (by simpa)
  refine ⟨C, hC, ?_⟩
  intro m f u M A B A' B' hm hf hu hf' hu'
  let p := fun k h => m k - m (k-h)
  have hs : Shape 1 (q-1) 0 q p M := by
    refine ⟨hm.nonneg, ?_, ?_⟩
    · intro k h hle
      simpa only [Real.rpow_one, sub_sub_cancel] using
        hm.diff k (k-h) (by simpa only [sub_sub_cancel])
    · intro k h _
      rw [Real.rpow_zero, mul_one, mul_add]
      exact (norm_sub_le ..).trans (add_le_add (hm.bound _) (hm.bound _))
  have eq : m * mulD f u - mulD f (m * u) = bil p f u := by
    have hv : (tor d).Has (b-q) (m * u) :=
      ((hm.op (by rw [sub_add_cancel])).bd hu').has
    funext k
    rw [Pi.sub_apply, Pi.mul_apply, mulD, mulD, bil, ← tsum_mul_left,
      ← ((hf'.has.compat hu'.has hab k).mul_left _).tsum_sub
        (hf'.has.compat hv (by price only [hab']) k)]
    exact tsum_congr fun h => by
      rw [Pi.mul_apply]
      dsimp [p]
      rw [sub_mul, sub_mul, mul_assoc, mul_left_comm (f h), mul_assoc]
  rw [eq]
  exact H hs hf hu hf' hu'

/-- Plain commutator (no tame split). With input and output levels as
parameters so no arithmetic rewrites at the call site. -/
theorem bd_comm_mulD (d : ℕ) (q t s r : ℝ)
    (hst : s + q - 1 ≤ t) (hr : d / 2 + 1 < r)
    (h₁ : s ≤ r) (h₂ : s + q ≤ r) (h₃ : 0 ≤ r + t) (h₄ : q ≤ r + t) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃m f u M A B⦄,
      MultBd q m M → (tor d).Bd r f A → (tor d).Bd t u B →
      (tor d).Bd s (m * mulD f u - mulD f (m * u)) (C * M * A * B) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := bd_comm_mulD_mixed d q s r r t hr h₁ h₂ h₃ h₄
    (by price only [hr, hst])
  refine ⟨C+C, add_pos hC hC, ?_⟩
  intro m f u M A B hm hf hu
  rw [mul_assoc _ A B, add_mul, add_mul, ← mul_add]
  exact H hm hf (hu.lower hst) hf hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
