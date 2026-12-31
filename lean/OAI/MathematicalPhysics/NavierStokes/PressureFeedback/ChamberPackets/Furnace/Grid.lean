module

public import OAI.Analysis.Calculus.JetBounds.Special

/-!
# Finite window grids

One-dimensional partitions are made by differencing a fixed Gevrey-2
transition profile. For a periodic coordinate, instead difference a
staircase with steps at each period.
-/

open OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Furnace

open Filter Set
open scoped ContDiff Topology

namespace Grid

/-- Normalized cutoff. -/
structure Profile (g : ℝ → ℝ) : Prop where
  le (x) : |g x| ≤ 1
  jet (m : ℕ) : JetBoundOn m 2 (1 / 2048) g univ 72

def cell (t : ℝ) : ℝ :=
  Real.smoothTransition (1 + t) - Real.smoothTransition t

def bezel (t : ℝ) : ℝ :=
  Real.smoothTransition (2 + t) - Real.smoothTransition (-1 + t)

private lemma shifted (a b : ℝ) :
    Profile (fun t => Real.smoothTransition (a + t) - Real.smoothTransition (b + t)) where
  le t := abs_sub_le_iff.mpr ⟨sub_le_self _ (Real.smoothTransition.nonneg _) |>.trans
    (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _) |>.trans
    (Real.smoothTransition.le_one _)⟩
  jet _ _ _ := ((jetAt_smoothTransition _).shift.sub
    (jetAt_smoothTransition _).shift).weaken (by norm_num)

lemma cell_ok : Profile cell := by unfold cell; simpa using shifted 1 0
lemma bezel_ok : Profile bezel := shifted _ _

private lemma small {t r} (hr : 1 ≤ r)
    (h : Real.smoothTransition (r + t) - Real.smoothTransition ((1 - r) + t) ≠ 0) : |t| ≤ r := by
  by_contra! hn
  apply h
  rcases lt_abs.mp hn with hp|hp
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

lemma bezel_small {t} (h : bezel t ≠ 0) : |t| ≤ 2 :=
  small (by norm_num) (by norm_num; exact h)

lemma cell_small {t} (h : cell t ≠ 0) : |t| ≤ 1 :=
  small le_rfl (by simpa [cell] using h)

lemma bezel_one {t} (ht : |t| ≤ 1) : bezel t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rw [bezel, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private lemma sum_diff (n : ℕ) (t : ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin n, (g (1 + (i.val + t)) - g (i.val + t)) = g (n + t) - g t := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g (1 + (i + t)) - g (i + t)) n]
  simpa [add_comm _ (1 : ℝ), add_assoc] using Finset.sum_range_sub (fun i => g (i + t)) n

lemma cell_sum (n : ℕ) (t : ℝ) (ht : t ≤ 0) (hn : 1 ≤ n + t) :
    ∑ i : Fin n, cell (i.val + t) = 1 := by
  simp only [cell, sum_diff, Real.smoothTransition.one_of_one_le hn,
    Real.smoothTransition.zero_of_nonpos ht, sub_zero]

lemma centersOn {M} (hm : 0 < M) (x₀ R : ℝ) (hr : 0 ≤ R) :
    ∃ (n : ℕ) (y : Fin n → ℝ), (n : ℝ) ≤ 2 * (M * R) + 2 ∧
      ∀ x, |x - x₀| ≤ R → ∑ i, cell (M * (x - y i)) = 1 := by
  let D := M * R
  refine ⟨⌈2 * D + 1⌉₊, fun i => x₀ + (D - i.val) / M, ?_, ?_⟩
  · exact (Nat.ceil_lt_add_one (by unfold D; positivity)).le.trans (by dsimp [D]; linarith)
  intro x hx
  have hd : |M * (x - x₀)| ≤ D := by
    rw [abs_mul, abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left hx hm.le
  have eq (i : ℕ) : M * (x - (x₀ + (D - i) / M)) = i + (M * (x - x₀) - D) := by
    rw [← sub_sub, mul_sub, mul_div_cancel₀ _ hm.ne']; ring
  simp_rw [eq]
  have hn := Nat.le_ceil (2 * D + 1)
  obtain ⟨a, b⟩ := abs_le.mp hd
  exact cell_sum _ _ (by linarith) (by linarith)

variable {g : ℝ → ℝ}

lemma Profile.smooth (h : Profile g) : ContDiff ℝ ∞ g :=
  contDiff_infty.mpr fun m => (h.jet m).contDiff

namespace Ring

def value (n t : ℝ) (i : ℤ) := (i : ℝ) + Real.smoothTransition (-(i * n) + t)

def stairs (n t : ℝ) := value n t ⌊(t + n / 2) / n⌋

def turn (n t : ℝ) := stairs n (1 + t) - stairs n t

def outer (n t : ℝ) := stairs n (2 + t) - stairs n (-1 + t)

variable {n : ℝ} (hn : 20 ≤ n)
include hn

private lemma center (t : ℝ) : |-(⌊(t + n / 2) / n⌋ * n) + t| ≤ n / 2 := by
  have h : 0 < n := by linarith
  obtain ⟨a, b⟩ := Int.floor_eq_iff.mp (show ⌊(t + n / 2) / n⌋ = _ from rfl)
  rw [le_div_iff₀ h] at a
  rw [div_lt_iff₀ h] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma central (t : ℝ) : ∃ i : ℤ, |-(i * n) + t| ≤ n / 2 := ⟨_, center hn t⟩

private lemma overlap {t : ℝ} {i j : ℤ}
    (hi : |-(i * n) + t| ≤ n - 1) (hj : |-(j * n) + t| ≤ n - 1) (h : i < j) :
    value n t i = value n t j := by
  obtain ⟨_, bi⟩ := abs_le.mp hi
  obtain ⟨aj, _⟩ := abs_le.mp hj
  have e : j = i + 1 := by
    by_contra! he
    have h' : (i : ℝ) + 2 ≤ j := by exact_mod_cast (show i + 2 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ n)]
  subst j
  push_cast at aj
  unfold value
  push_cast
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

private lemma eq {t : ℝ} {i : ℤ} (hi : |-(i * n) + t| ≤ n - 1) :
    stairs n t = value n t i := by
  have h' := (center hn t).trans (show n / 2 ≤ n - 1 by linarith)
  unfold stairs
  rcases lt_trichotomy ⌊(t + n / 2) / n⌋ i with h | rfl | h
  · exact overlap hn h' hi h
  · rfl
  · exact (overlap hn hi h' h).symm

private lemma step (t) : stairs n (t + n) = stairs n t + 1 := by
  obtain ⟨i, hi⟩ := central hn t
  have a := hi.trans (show n / 2 ≤ n - 1 by linarith)
  have e : -(((i + 1 : ℤ) : ℝ) * n) + (t + n) = -(i * n) + t := by push_cast; ring
  rw [eq hn a, eq hn (i := i + 1) (by rw [e]; exact a)]
  rw [value, value, e]; push_cast; ring

lemma per : Function.Periodic (turn n) n := fun t => by
  rw [turn, turn, ← add_assoc, step hn, step hn]; abel

lemma outer_per : Function.Periodic (outer n) n := fun t => by
  rw [outer, outer, ← add_assoc, step hn, ← add_assoc (-1 : ℝ), step hn]; abel

omit hn in
lemma sum (n : ℕ) (hn : (20 : ℝ) ≤ n) (t : ℝ) :
    ∑ i : Fin n, turn n (i.val + t) = 1 := by
  simp only [turn, sum_diff]
  rw [add_comm, step hn]; abel

lemma local_pair (t) : ∃ i : ℤ,
    turn n =ᶠ[𝓝 t] (fun u => cell (-(i * n) + u)) ∧
    outer n =ᶠ[𝓝 t] (fun u => bezel (-(i * n) + u)) := by
  obtain ⟨i, hi⟩ := central hn t
  have e : ∀ᶠ u in 𝓝 t, ∀ a ∈ Icc (-1 : ℝ) 2,
      stairs n (a + u) = i + Real.smoothTransition (a + (-(i * n) + u)) := by
    obtain ⟨a, b⟩ := abs_le.mp hi
    filter_upwards [Icc_mem_nhds (sub_one_lt t) (lt_add_one t)] with u hu r hr
    rw [eq hn (i := i) (abs_le.mpr ⟨by linarith [hu.1, hr.1], by linarith [hu.2, hr.2]⟩), value,
      add_left_comm _ r u]
  refine ⟨i, ?_, ?_⟩
  · filter_upwards [e] with u hu
    have h := hu 0 (by constructor <;> norm_num)
    rw [zero_add, zero_add] at h
    rw [turn, h, hu 1 (by constructor <;> norm_num), cell]
    abel
  · filter_upwards [e] with u hu
    rw [outer, hu 2 (by constructor <;> norm_num), hu (-1) (by constructor <;> norm_num), bezel]
    abel

lemma over {t} (h : turn n t ≠ 0) : outer n t = 1 := by
  obtain ⟨i, e, f⟩ := local_pair hn t
  rw [e.self_of_nhds] at h
  exact f.self_of_nhds.trans (bezel_one (cell_small h))

lemma small {t} (h : outer n t ≠ 0) : ∃ i : ℤ, |-(i * n) + t| ≤ 2 := by
  obtain ⟨i, e, f⟩ := local_pair hn t
  rw [f.self_of_nhds] at h
  exact ⟨i, bezel_small h⟩

omit hn in
private lemma local_ok {g f} (hf : Profile f)
    (h : ∀ t, ∃ a, g =ᶠ[𝓝 t] fun x => f (a + x)) :
    Profile g where
  le t := by obtain ⟨a, e⟩ := h t; rw [e.self_of_nhds]; exact hf.le _
  jet m t _ := by obtain ⟨a, e⟩ := h t; exact (hf.jet m _ trivial).shift.congr e

lemma ok : Profile (turn n) :=
  local_ok cell_ok fun t => by obtain ⟨_, e, _⟩ := local_pair hn t; exact ⟨_, e⟩

lemma outer_ok : Profile (outer n) :=
  local_ok bezel_ok fun t => by obtain ⟨_, _, e⟩ := local_pair hn t; exact ⟨_, e⟩

end Ring

end Grid

end PressureFeedback.ChamberPackets.Furnace

end

end OAI.MathematicalPhysics.NavierStokes
