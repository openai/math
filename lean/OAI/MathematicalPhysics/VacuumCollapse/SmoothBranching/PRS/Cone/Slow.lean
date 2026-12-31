module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Very slow cutoffs

We use smooth cutoffs on the spatial or spacetime cylinder, slowly
varying on the log scale. For simple multiplier estimates they are
built by averaging fixed widely spaced transitions. In particular,
on any of a large family of windows such a cutoff agrees **exactly**
with a constant plus a function globally small in cylinder jet norms.
This helps keep a range of localized Sobolev estimates, with prescribed
constants, after cutting off.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Slow

set_option autoImplicit false

public section

noncomputable section

open Cyl Filter Set
open scoped Topology FastInstances

variable {n : ℕ} {x : V n}

/-- A unit-width right step. -/
@[expose] def jump (a : ℝ) : V n → ℝ :=
  puncture fun x => Real.smoothTransition (ell x - a)

theorem jump_zero (a : ℝ) : jump a (0 : V n) = 0 := by simp [jump]

theorem jump_left {a : ℝ} (h : ell x ≤ a) : jump a x = 0 := by
  by_cases hx : x = 0
  · exact hx ▸ jump_zero a
  rw [jump, puncture_eq _ hx]
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem jump_right {a : ℝ} (hx : x ≠ 0) (h : a + 1 ≤ ell x) : jump a x = 1 := by
  rw [jump, puncture_eq _ hx]
  exact Real.smoothTransition.one_of_one_le (le_sub_iff_add_le'.mpr h)

theorem jump_cd (k : ℕ) :
    ∃ C, ∀ a, cdGauge k (jump a : V n → ℝ) C := by
  have hd (a : ℝ) : IsCd k (jump a : V n → ℝ) := by
    have hd : ContDiff ℝ k Real.smoothTransition := by
      exact_mod_cast @Real.smoothTransition.contDiff k
    refine ⟨jump_zero _, fun {x} hx => ?_⟩
    have g : ContDiffAt ℝ k (fun z => ell z - a) x := (contDiffAt_ell hx).sub contDiffAt_const
    refine (hd.contDiffAt.comp x g).congr_of_eventuallyEq ?_
    exact (eventually_ne_nhds hx).mono fun _ hy => puncture_eq _ hy
  obtain ⟨C, -, h⟩ := (hd 0).bdd_cnorm (isCompact_band 0 1) (fun h => h.1 rfl)
  have hb : ∀ x : V n, x ≠ 0 → cnorm k (jump 0) x ≤ max 1 C := by
    intro x hx
    have he := (contDiffAt_ell (m := 0) hx).continuousAt
    rcases lt_or_ge (ell x) 0 with hl | hl
    · have hz : jump 0 =ᶠ[𝓝 x] 0 :=
        (he.eventually (gt_mem_nhds hl)).mono fun _ hy => jump_left (le_of_lt hy)
      rw [cnorm_congr hz, cnorm_zero_fun]
      positivity
    rcases lt_or_ge 1 (ell x) with hr | hr
    · have hz : jump 0 =ᶠ[𝓝 x] (fun _ => 1) := by
        filter_upwards [eventually_ne_nhds hx, he.eventually (lt_mem_nhds hr)]
          with y hy h using jump_right hy (by rw [zero_add]; exact le_of_lt h)
      rw [cnorm_congr hz, cnorm, jnorm_const, norm_one]
      exact le_max_left ..
    exact (h _ ⟨hx, hl, hr⟩).trans (le_max_right ..)
  refine ⟨max 1 C, fun a => ⟨hd a, by positivity, fun {x} hx => ?_⟩⟩
  let b := Real.exp (-a)
  have hp : 0 < b := Real.exp_pos _
  have he (y : V n) : jump a y = jump 0 (b • y) := by
    by_cases hy : y = 0
    · simp [hy, jump_zero]
    rw [jump, jump, puncture_eq _ hy, puncture_eq _ (smul_ne_zero hp.ne' hy)]
    congr 1
    rw [sub_zero, ell, ell, rad_smul, abs_of_pos hp,
      Real.log_mul hp.ne' (rad_pos_iff.mpr hy).ne']
    rw [show Real.log b = -a from Real.log_exp _, add_comm, sub_eq_add_neg]
  convert hb _ (smul_ne_zero hp.ne' hx) using 1
  simp only [cnorm, rad_smul, abs_of_pos hp, dir_smul hp, mul_smul]
  rw [show (fun y => jump a (rad x • y)) = _ from funext fun y => he _]

variable {N : ℕ} {a : ℝ}

private def stretch (N : ℕ) : ℝ := N * (2*(N+1) : ℝ) + 1

private def stop (N : ℕ) (a : ℝ) (i : ℕ) : ℝ := a + i * (2*(N+1) : ℝ)

private def slope (N : ℕ) (a : ℝ) (s : Finset ℕ) : V n → ℝ :=
  (N+1 : ℝ)⁻¹ • ∑ i ∈ s, jump (stop N a i)

private def stair (N : ℕ) (a : ℝ) : V n → ℝ :=
  slope N a (Finset.range (N+1))

private theorem stair_zero : stair N a (0 : V n) = 0 := by
  simp [stair, slope, Finset.sum_apply, jump_zero]

private theorem stair_left (h : ell x ≤ a) : stair N a x = 0 := by
  have hh (i : ℕ) : jump (stop N a i) x = 0 :=
    jump_left (h.trans (le_add_of_nonneg_right (by positivity)))
  simp [stair, slope, Finset.sum_apply, hh]

private theorem stair_right (hx : x ≠ 0) (h : a + stretch N ≤ ell x) : stair N a x = 1 := by
  have hh (i : ℕ) (hi : i ∈ Finset.range (N+1)) : jump (stop N a i) x = 1 := by
    refine jump_right hx (le_trans ?_ h)
    rw [stop, stretch, add_assoc]
    gcongr
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [stair, slope, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_congr rfl hh,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    mul_one, inv_mul_cancel₀ (by positivity : (N:ℝ)+1 ≠ 0)]

private theorem slope_cd (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N a s, cdGauge k (slope N a s : V n → ℝ) (s.card/(N+1)*C) := by
  obtain ⟨C, h⟩ := jump_cd (n := n) k
  refine ⟨C, (cdGauge_valid k).nonneg (h 0), fun N a s => ?_⟩
  rw [show (s.card:ℝ)/(N+1)*C = |(N+1 : ℝ)⁻¹| * ∑ _ ∈ s, C by
    rw [abs_of_pos (by positivity), Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
      mul_comm (s.card:ℝ), mul_assoc]]
  exact (cdGauge_valid k).smul _ ((cdGauge_valid k).sum fun _ _ => h _)

private theorem stair_cd (n k : ℕ) :
    ∃ C, ∀ N a, cdGauge k (stair N a : V n → ℝ) C := by
  obtain ⟨C, -, h⟩ := slope_cd n k
  refine ⟨C, fun N a => ?_⟩
  simpa only [stair, Finset.card_range, Nat.cast_add, Nat.cast_one,
    div_self (by positivity : (N:ℝ)+1 ≠ 0), one_mul] using h N a (Finset.range (N+1))

private theorem stair_freeze :
    ∃ C : ℕ → ℕ → ℝ, ∀ (N : ℕ) (a w : ℝ), ∃ t ∈ Icc (0:ℝ) 1,
      ∀ n, ∃ e : V n → ℝ, (∀ k, cdGauge k e (C n k / (N+1))) ∧
        ∀ x, x ≠ 0 → |ell x - w| ≤ N → stair N a x = t + e x := by
  choose C hC hb using slope_cd
  refine ⟨C, fun N a w => ?_⟩
  let L (i : ℕ) := stop N a i + 1 ≤ w - N
  let T (i : ℕ) := ¬ L i ∧ stop N a i < w + N
  classical
  let s := Finset.range (N+1)
  have hgap {i j} (hij : i < j) (hi : T i) (hj : T j) : False := by
    have h₁ : w - N < a + i * (2*(N+1) : ℝ) + 1 := lt_of_not_ge hi.1
    have h₂ : a + j * (2*(N+1) : ℝ) < w + N := hj.2
    have h₃ : ((i:ℝ)+1) * (2*(N+1)) ≤ j * (2*(N+1) : ℝ) := by
      gcongr; exact_mod_cast hij
    linarith only [h₁,h₂,h₃]
  have hc : (s.filter T).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    have hi := (Finset.mem_filter.mp hi).2
    have hj := (Finset.mem_filter.mp hj).2
    exact le_antisymm (le_of_not_gt fun h => hgap h hj hi) (le_of_not_gt fun h => hgap h hi hj)
  refine ⟨(s.filter L).card/(N+1), ⟨by positivity, ?_⟩, fun n =>
    ⟨slope N a (s.filter T), fun k => ?_, fun x hx hw => ?_⟩⟩
  · refine (div_le_one (by positivity)).mpr ?_
    exact_mod_cast ((Finset.card_le_card (Finset.filter_subset L s)).trans_eq
      (Finset.card_range _))
  · refine (cdGauge_valid k).mono (hb n k N a _) ?_
    rw [div_mul_eq_mul_div]
    gcongr
    exact mul_le_of_le_one_left (hC n k) (by exact_mod_cast hc)
  · have hr (i : ℕ) : jump (stop N a i) x =
        (if L i then 1 else (0 : ℝ)) + (if T i then jump (stop N a i) x else 0) := by
      have hx₁ := abs_le.mp hw
      by_cases hl : L i
      · rw [ite_eq_left hl, ite_eq_right (fun ht => ht.1 hl), add_zero]
        exact jump_right hx (hl.trans (by linarith only [hx₁]))
      rw [ite_eq_right hl, zero_add]
      by_cases ht : T i
      · rw [ite_eq_left ht]
      rw [ite_eq_right ht]
      have hi : w + N ≤ stop N a i := le_of_not_gt fun h => ht ⟨hl, h⟩
      exact jump_left ((show ell x ≤ w+N by linarith only [hx₁]).trans hi)
    simp only [stair, slope, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [Finset.sum_congr (show s = s from rfl) (fun i _ => hr i), Finset.sum_add_distrib,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add, ← Finset.sum_filter,
      div_eq_inv_mul]

/-- A cutoff to the right tail, as a punctured field. -/
def aft (N : ℕ) : V n → ℝ := stair N N

theorem aft_zero (N : ℕ) : aft N (0 : V n) = 0 := stair_zero

theorem aft_left : ell x ≤ N → aft N x = 0 := stair_left

theorem aft_right (N : ℕ) : ∃ A, ∀ {x : V n}, x ≠ 0 → A ≤ ell x → aft N x = 1 :=
  ⟨_, fun {_} => stair_right⟩

theorem aft_cd (n k : ℕ) : ∃ C, ∀ N, cdGauge k (aft N : V n → ℝ) C :=
  (stair_cd n k).imp fun _ h N => h N N

theorem aft_freeze :
    ∃ C : ℕ → ℕ → ℝ, ∀ (N : ℕ) (w : ℝ), ∃ t : ℝ, |t| ≤ 1 ∧
      ∀ n, ∃ e : V n → ℝ, (∀ k, cdGauge k e (C n k / (N+1))) ∧
        ∀ x, x ≠ 0 → |ell x - w| ≤ N → aft N x = t + e x := by
  obtain ⟨C,h⟩ := stair_freeze
  refine ⟨C, fun N w => ?_⟩
  obtain ⟨t,ht,he⟩ := h N N w
  exact ⟨t, by rw [abs_of_nonneg ht.1]; exact ht.2, he⟩

private def start (N : ℕ) : ℝ := -(N:ℝ) - stretch N

/-- A cutoff of compact support expanding both ways. -/
def window (N : ℕ) : V n → ℝ := stair N (start N) - stair N N

theorem window_zero (N : ℕ) : window N (0 : V n) = 0 := by
  rw [window, Pi.sub_apply, stair_zero, stair_zero, sub_self]

theorem window_middle (hx : x ≠ 0) (h : |ell x| ≤ N) : window N x = 1 := by
  rw [window, Pi.sub_apply, stair_left (abs_le.mp h).2, stair_right hx, sub_zero]
  rw [start, sub_add_cancel]
  exact (abs_le.mp h).1

theorem window_annular (N : ℕ) : Annular (window N : V n → ℝ) := by
  have hs : start N ≤ N := by
    have ht : 0 ≤ stretch N := by unfold stretch; positivity
    unfold start
    linarith only [ht, Nat.cast_nonneg (α := ℝ) N]
  refine ⟨_, isCompact_band (start N) (N + stretch N), fun h => h.1 rfl, fun x h => ?_⟩
  have hx : x ≠ 0 := by rintro rfl; exact h (window_zero N)
  have h : stair N (start N) x ≠ stair N N x := sub_ne_zero.mp h
  refine ⟨hx, le_of_not_ge fun h' => ?_, le_of_not_ge fun h' => ?_⟩
  · exact h ((stair_left h').trans (stair_left (h'.trans hs)).symm)
  · exact h ((stair_right hx ((add_le_add_left hs _).trans h')).trans (stair_right hx h').symm)

theorem window_cd (n k : ℕ) : ∃ C, ∀ N, cdGauge k (window N : V n → ℝ) C := by
  obtain ⟨_,h⟩ := stair_cd n k
  exact ⟨_, fun N => (cdGauge_valid _).sub (h N _) (h N _)⟩

theorem window_freeze :
    ∃ C : ℕ → ℕ → ℝ, ∀ (N : ℕ) (w : ℝ), ∃ t : ℝ, |t| ≤ 1 ∧
      ∀ n, ∃ e : V n → ℝ, (∀ k, cdGauge k e (C n k / (N+1))) ∧
        ∀ x, x ≠ 0 → |ell x - w| ≤ N → window N x = t + e x := by
  obtain ⟨C,h⟩ := stair_freeze
  refine ⟨fun n k => C n k + C n k, fun N w => ?_⟩
  obtain ⟨s,hs,he⟩ := h N (start N) w
  obtain ⟨t,ht,hf⟩ := h N N w
  refine ⟨s - t, ?_, fun n => ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, ht.1, ht.2]
  obtain ⟨e,hb,he⟩ := he n
  obtain ⟨f,hc,hf⟩ := hf n
  refine ⟨e - f, fun k => ?_, fun x hx hw => ?_⟩
  · rw [add_div]
    exact (cdGauge_valid _).sub (hb k) (hc k)
  · rw [window, Pi.sub_apply, Pi.sub_apply, he _ hx hw, hf _ hx hw, add_sub_add_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Slow
