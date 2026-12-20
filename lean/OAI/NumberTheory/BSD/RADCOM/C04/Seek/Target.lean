module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Navigate

/-! # Fixed-generator coefficients -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Find

open Filter Real

variable {E : Curve} {g : ℕ} {W : ℝ}

lemma Color.one_le_degree (c : Color E) : 1 ≤ c.degree := by
  cases c with
  | all => exact le_rfl
  | single k σ =>
    simp only [Color.degree]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := E.packetField k)

lemma Color.degree_pos (c : Color E) : 0 < c.degree :=
  lt_of_lt_of_le zero_lt_one c.one_le_degree

lemma Sim.Valid.mono {s : Sim E g} {k k'} (h : s.Valid W k) (le : k ≤ k') :
    s.Valid W k' :=
  ⟨h.pos, h.mass, h.depth.trans le,
    fun i => E.rational_packetField_mono le (h.rational i), h.coeff⟩

namespace Target

lemma exists_allowed (E : Curve) (g : ℕ) (hW : 1 ≤ W) :
    ∃ f : Target E g, f.Allowed W := by
  let b : Box := ⟨default, 1, zero_le_one⟩
  let s : Sim E g := ⟨b, .single 0 1, 0, 0⟩
  have hm : b.mass ≤ W := by
    rw [Box.mass, show b.h = 1 from rfl, one_mul]
    exact b.ell_le.trans ((by norm_num : (0.54:ℝ) ≤ 1).trans hW)
  exact ⟨.sim s, ⟨zero_lt_one, hm, le_rfl, fun _ => AddSubgroup.zero_mem _, fun _ => le_rfl⟩,
    nofun⟩

lemma width_nonneg (f : Target E g) : 0 ≤ f.width := by
  cases f with
  | sim t => exact t.box.ell_pos.le
  | digit p => exact le_rfl

namespace Allowed
variable {f : Target E g} (h : f.Allowed W) (hW : 0 < W)
include h

lemma coeff_nonneg (i : Fin g) : 0 ≤ f.axisCoeff i := by
  cases f with
  | sim t => exact (show t.Fixed W from h).valid.coeff i
  | digit p => exact le_rfl

include hW

lemma weight_pos : 0 < f.weight W := by
  cases f with
  | sim t =>
    exact div_pos (t.box.mass_pos.mpr (show t.Fixed W from h).valid.pos)
      (mul_pos hW t.color.degree_pos)
  | digit p => exact zero_lt_one

lemma weight_le : f.weight W ≤ 1 := by
  cases f with
  | sim t =>
    exact (div_le_one (mul_pos hW t.color.degree_pos)).mpr
      ((show t.Fixed W from h).valid.mass.trans (le_mul_of_one_le_right hW.le t.color.one_le_degree))
  | digit p => exact le_rfl

lemma one_le_gamma : 1 ≤ f.γ W 0 :=
  (one_le_div (h.weight_pos hW)).mpr
    ((h.weight_le hW).trans (one_le_exp_iff.mpr f.width_nonneg))

lemma gamma_nonneg (i : Axis g) : 0 ≤ f.γ W i := by
  cases i using Fin.cases with
  | zero => exact zero_le_one.trans (h.one_le_gamma hW)
  | succ i => exact h.coeff_nonneg i

lemma beta_bounds {n : ℕ} (hn : 0 < n) (bound : ∀ i, f.γ W i ≤ n) (i : Axis g) :
    f.β W n i ∈ Set.Icc (1 / (n:ℝ)) (2*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨le_add_of_nonneg_left (h.gamma_nonneg hW i), ?_⟩
  rw [β, two_mul]
  exact add_le_add (bound i) ((one_div_le_one_div_of_le zero_lt_one hn').trans (by simpa))

/-- Exponential density discount in terms of width of the band. -/
lemma moment_gamma {u : ℝ} (hu : 0 ≤ u) :
    Cube.moment 1 Finset.univ (f.γ W) u = exp (-f.width) * f.call W u := by
  rw [Cube.moment_scale 0 (d := Fin.cons 1 f.axisCoeff) (Finset.mem_univ _) Nat.one_pos hu
    (fun i _ => h.gamma_nonneg hW i) (h.one_le_gamma hW) rfl, call, exp_neg,
    γ, Fin.cons_zero]
  · field_simp [ne_of_gt (h.weight_pos hW)]
  · intro i
    cases i using Fin.cases with
    | zero => exact fun _ hn => (hn rfl).elim
    | succ i => exact fun _ _ => rfl

omit hW in
lemma eventually_fits {ι : Type*} {n depth : ι → ℕ} {l : Filter ι}
    (hn : Tendsto n l atTop) (hd : Tendsto depth l atTop) :
    ∀ᶠ i in l, f.Fits (depth i) (n i) := by
  have high := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hn
  cases f with
  | sim t =>
    have zero := (tendsto_const_nhds (x := 1)).div_atTop high
    filter_upwards [hd.eventually (eventually_ge_atTop t.color.depth),
      zero.eventually (ge_mem_nhds (show t.Fixed W from h).valid.pos),
      zero.eventually (ge_mem_nhds t.box.ell_pos)]
      with i h1 h2 h3 using ⟨h1, h2, h3⟩
  | digit p => exact high.eventually (eventually_ge_atTop (log p.val))

end Allowed

open scoped Topology in
lemma moment_beta (f : Target E g) (W u : ℝ) :
    Tendsto (fun n => Cube.moment 1 Finset.univ (f.β W n) u) atTop
      (𝓝 (Cube.moment 1 Finset.univ (f.γ W) u)) := by
  have h : Tendsto (fun n : ℕ => ∑ i, |f.β W n i - f.γ W i|) atTop (𝓝 0) := by
    simp only [β, add_sub_cancel_left, Finset.sum_const, nsmul_eq_mul]
    simpa only [abs_zero, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop).abs
  apply tendsto_sub_nhds_zero_iff.mp
  exact squeeze_zero_norm' (.of_forall fun _ => by
    rw [Real.norm_eq_abs]; exact Cube.moment_coeff _) h

end Target
end OAI.NumberTheory.BSD.RADCOM.Find
