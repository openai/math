module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Setup

/-!
# Twisted schedules

A twist `z` over period `P` for the allocator signals: in complex notation
`ξ (n + reps P) = z • ξ n`. As with real periodic inputs, one can fill
this in by tiling from a single period.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

structure ValidTwist (s : Setup) (P : ℝ) (z : ℂ) (ξ : Cx (Slots ℝ)) : Prop where
  shift (w) (n : ℤ) : ξ w (n + s.reps P) = ξ (w * z) n
  zero (w n i) : s.na ≤ i → ξ w n i = 0

def tileTwist (s : Setup) (P : ℝ) (z : ℂ) (ξ : Cx (Slots ℝ)) : Cx (Slots ℝ) :=
  Cx.ofLinear (LinearMap.pi fun n =>
    let k := n / (s.reps P : ℤ)
    LinearMap.pi fun i =>
      if i < s.na then
        (LinearMap.proj i ∘ₗ LinearMap.proj (n % (s.reps P : ℤ))) ∘ₗ (z ^ k • ξ).toLinear
      else 0)

variable {s : Setup} {P : ℝ} {z : ℂ} {ξ η : Cx (Slots ℝ)}

theorem validTwist_zero (s : Setup) (P : ℝ) (z : ℂ) : s.ValidTwist P z 0 :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

namespace ValidTwist

theorem add (h : s.ValidTwist P z ξ) (k : s.ValidTwist P z η) :
    s.ValidTwist P z (ξ + η) :=
  ⟨fun _ _ => by simp only [Cx.add_apply, Pi.add_apply, h.shift, k.shift],
    fun w n i hi => by simp [h.zero _ _ _ hi, k.zero _ _ _ hi]⟩

theorem smul (a : ℂ) (h : s.ValidTwist P z ξ) : s.ValidTwist P z (a • ξ) :=
  ⟨fun w n => by rw [Cx.smul_apply, Cx.smul_apply, h.shift, mul_right_comm],
    fun _ _ _ => h.zero _ _ _⟩

theorem valid (h : s.ValidTwist P 1 ξ) (w : ℂ) : s.Valid P (ξ w) :=
  ⟨fun n => by rw [h.shift, mul_one], h.zero w⟩

theorem shifts (h : s.ValidTwist P z ξ) (hz : z ≠ 0) (w : ℂ) (n k : ℤ) :
    ξ w (n + s.reps P * k) = ξ (w * z ^ k) n := by
  induction k using Int.induction_on generalizing w with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, ← add_assoc, h.shift, ih, zpow_add₀ hz, zpow_one,
      mul_right_comm, mul_assoc]
  | pred k ih =>
    have he := h.shift (w / z) (n + s.reps P * (- (k : ℤ) - 1))
    rw [div_mul_cancel₀ _ hz, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel, ih] at he
    rw [mul_sub, mul_one, ← add_sub_assoc, ← he, zpow_sub₀ hz, zpow_one, div_mul_eq_mul_div,
      mul_div_assoc]

theorem fold (h : s.ValidTwist P z ξ) (hz : z ≠ 0) (w : ℂ) (n : ℤ) :
    ξ w n = ξ (w * z ^ (n / (s.reps P : ℤ))) (n % (s.reps P : ℤ)) := by
  rw [← h.shifts hz, Int.emod_add_mul_ediv]

end ValidTwist

theorem tileTwist_apply (s : Setup) (P : ℝ) (z : ℂ) (ξ : Cx (Slots ℝ)) (w : ℂ) (n : ℤ) (i : ℕ) :
    s.tileTwist P z ξ w n i =
      if i < s.na then ξ (w * z ^ (n / (s.reps P : ℤ))) (n % (s.reps P : ℤ)) i else 0 := by
  rw [tileTwist, Cx.ofLinear_apply, LinearMap.pi_apply, LinearMap.pi_apply]
  split <;> rfl

theorem validTwist_tileTwist (h : 0 < s.reps P) (hz : z ≠ 0) (ξ : Cx (Slots ℝ)) :
    s.ValidTwist P z (s.tileTwist P z ξ) := by
  constructor
  · intro w n
    funext i
    rw [tileTwist_apply, tileTwist_apply, Int.add_ediv_of_dvd_right (dvd_refl _),
      Int.ediv_self (by positivity), zpow_add₀ hz, zpow_one, ← mul_assoc, mul_right_comm]
    simp
  · intro w n i hi
    rw [tileTwist_apply, ite_eq_right (not_lt.mpr hi)]

theorem ValidTwist.tileTwist_eq (h : s.ValidTwist P z ξ) (hz : z ≠ 0) :
    s.tileTwist P z ξ = ξ := by
  ext w n i
  rw [tileTwist_apply]
  split
  · rw [← h.fold hz]
  · exact (h.zero _ _ _ (not_lt.mp ‹_›)).symm

variable {n : ℤ} {i : ℕ}

theorem tileTwist_cell (h : (n, i) ∈ s.cells P) (z : ℂ) (ξ : Cx (Slots ℝ)) (w : ℂ) :
    s.tileTwist P z ξ w n i = ξ w n i := by
  simp [cells] at h
  rw [tileTwist_apply, ite_eq_left h.2, Int.ediv_eq_zero_of_lt h.1.1 h.1.2,
    Int.emod_eq_of_lt h.1.1 h.1.2, zpow_zero, mul_one]

private theorem residue_cell (h : 0 < s.reps P) (n : ℤ) (hi : i < s.na) :
    (n % (s.reps P : ℤ), i) ∈ s.cells P := by
  simp [cells, hi]
  exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

theorem ValidTwist.eq_of_cells (hx : s.ValidTwist P z ξ) (hy : s.ValidTwist P z η)
    (h : 0 < s.reps P) (hz : z ≠ 0) (eq : ∀ w n i, (n, i) ∈ s.cells P → ξ w n i = η w n i) :
    ξ = η := by
  ext w n i
  by_cases hi : i < s.na
  · rw [hx.fold hz, hy.fold hz]
    exact eq _ _ _ (residue_cell h _ hi)
  · rw [hx.zero _ _ _ (not_lt.mp hi), hy.zero _ _ _ (not_lt.mp hi)]

theorem tileTwist_bound (h : 0 < s.reps P) (hz : ‖z‖ = 1)
    {R : ℝ} (hR : 0 ≤ R)
    (hξ : ∀ w n i, (n, i) ∈ s.cells P → ‖ξ w n i‖ ≤ ‖w‖ * R)
    (w : ℂ) (n : ℤ) (i : ℕ) :
    ‖s.tileTwist P z ξ w n i‖ ≤ ‖w‖ * R := by
  rw [tileTwist_apply]
  split
  · exact (hξ _ _ _ (residue_cell h _ ‹_›)).trans
      (by rw [norm_mul, norm_zpow, hz, one_zpow, mul_one])
  · rw [norm_zero]
    positivity

open Filter
open scoped Topology

theorem tendsto_tileTwist {ι : Type*} {l : Filter ι}
    {f : ι → Cx (Slots ℝ)} {W Z : ι → ℂ} {w : ℂ}
    (hz : z ≠ 0) (hZ : Tendsto Z l (𝓝 z)) (hW : Tendsto W l (𝓝 w))
    (hf : ∀ v, Tendsto (fun i => f i v) l (𝓝 (ξ v))) :
    Tendsto (fun i => s.tileTwist P (Z i) (f i) (W i)) l (𝓝 (s.tileTwist P z ξ w)) := by
  refine tendsto_pi_nhds.mpr fun n => tendsto_pi_nhds.mpr fun i => ?_
  simp only [tileTwist_apply]
  split_ifs
  · have h := hW.mul (hZ.zpow₀ (n / (s.reps P : ℤ)) (.inl hz))
    simp only [Cx.formula, Pi.sub_apply, Pi.smul_apply]
    exact (((Complex.continuous_re.tendsto _).comp h).smul (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (hf 1) _) i)).sub
        (((Complex.continuous_im.tendsto _).comp h).smul
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hf (-Complex.I)) _) i))
  · exact tendsto_const_nhds

theorem exists_tileTwist_bound (h : 0 < s.reps P) (ξ : Cx (Slots ℝ)) :
    ∃ R : ℝ, ∀ z : ℂ, ‖z‖ = 1 → ∀ w n i, ‖s.tileTwist P z ξ w n i‖ ≤ ‖w‖ * R := by
  refine ⟨∑ b ∈ s.cells P, (‖ξ.re b.1 b.2‖ + ‖ξ.im b.1 b.2‖),
    fun z hz => tileTwist_bound h hz (by positivity) (fun w n i hi => ?_)⟩
  refine le_trans (b := ‖w‖ * (‖ξ.re n i‖ + ‖ξ.im n i‖)) ?_
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun b : ℤ × ℕ => ‖ξ.re b.1 b.2‖ + ‖ξ.im b.1 b.2‖)
      (fun _ _ => by positivity) hi) (norm_nonneg _))
  simp only [Cx.formula, Pi.sub_apply, Pi.smul_apply, mul_add]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (norm_nonneg _))

theorem ValidTwist.exists_bound (hx : s.ValidTwist P z ξ) (h : 0 < s.reps P) (hz : ‖z‖ = 1) :
    ∃ R : ℝ, ∀ w n i, ‖ξ w n i‖ ≤ ‖w‖ * R := by
  rw [← hx.tileTwist_eq (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))]
  exact (exists_tileTwist_bound h ξ).imp fun _ hr => hr z hz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Setup
