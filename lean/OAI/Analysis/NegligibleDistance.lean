module

public import OAI.Analysis.UltrafilterScale
public import Mathlib.Analysis.Real.Sqrt

/-!
# Negligible at distance scale

Small API to work with distances under a macroscopic scale, i.e. multiplied
by square root of weight. General families and distances—not confined to
Growth objects or to a specific weight regime.
-/

@[expose] public noncomputable section

namespace OAI.Analysis.Scale
open Filter Topology

variable {ι : Type*} {s : Scale ι} {f g : ι → ℝ}

/-- Negligible after distance rescaling. -/
def Negligible (s : Scale ι) (f : ι → ℝ) : Prop :=
  s.eval (fun i => f i ^ 2) = 0

theorem Negligible.eval_sq (h : s.Negligible f) : s.eval (fun i => f i ^ 2) = 0 := h

theorem negligible_iff :
    s.Negligible f ↔ Tendsto (fun i => √(s.weight i) * f i) s.U (𝓝 0) := by
  rw [Negligible, eval_eq_zero_iff]
  have e : (fun i => s.weight i * f i ^ 2) = fun i => (√(s.weight i) * f i)^2 :=
    funext fun i => by rw [mul_pow, Real.sq_sqrt (s.nonneg _)]
  rw [e]
  constructor
  · intro h
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using h.sqrt
  · intro h
    simpa using h.pow 2

alias ⟨Negligible.tendsto, _⟩ := negligible_iff

theorem negligible_of_sq {a : ι → ℝ} (ha : s.eval a = 0) (h : ∀ᶠ i in s.U, f i ^ 2 ≤ a i) :
    s.Negligible f :=
  le_antisymm ((s.eval_mono h).trans_eq ha) (s.eval_nonneg (.of_forall fun _ => sq_nonneg _))

theorem Negligible.mono_sq (hg : s.Negligible g) (h : ∀ᶠ i in s.U, f i ^ 2 ≤ g i ^ 2) :
    s.Negligible f := negligible_of_sq hg.eval_sq h

theorem Negligible.mono (hg : s.Negligible g) (h₀ : ∀ i, 0 ≤ f i) (h : ∀ᶠ i in s.U, f i ≤ g i) :
    s.Negligible f := hg.mono_sq (h.mono fun i hi => pow_le_pow_left₀ (h₀ i) hi 2)

theorem Negligible.congr (hf : s.Negligible f) (h : ∀ᶠ i in s.U, f i = g i) : s.Negligible g :=
  hf.mono_sq (h.mono fun _ hi => (congrArg (· ^ 2) hi.symm).le)

theorem Negligible.add (hf : s.Negligible f) (hg : s.Negligible g) : s.Negligible fun i => f i + g i := by
  apply negligible_iff.mpr
  simpa only [mul_add, add_zero] using hf.tendsto.add hg.tendsto

theorem Negligible.const_mul (hf : s.Negligible f) (c : ℝ) : s.Negligible fun i => c * f i := by
  apply negligible_iff.mpr
  simpa only [mul_zero, mul_left_comm c] using hf.tendsto.const_mul c

theorem negligible_zero (s : Scale ι) : s.Negligible fun _ => 0 := by simp [Negligible]

theorem negligible_const (hs : Tendsto s.weight s.U (𝓝 0)) (c : ℝ) :
    s.Negligible fun _ => c := by
  rw [Negligible, eval_eq_zero_iff]
  simpa only [zero_mul] using hs.mul_const (c ^ 2)

theorem negligible_sq_add (hf : s.Negligible f) (hg : s.Negligible g) {e : ι → ℝ}
    (h : ∀ᶠ i in s.U, e i ^ 2 ≤ f i ^ 2 + g i ^ 2) :
    s.Negligible e := negligible_of_sq (by rw [eval_add, hf.eval_sq, hg.eval_sq, add_zero]) h

theorem negligible_of_sum_sq {J : Type*} [Fintype J] (f : J → ι → ℝ) (hf : ∀ j, s.Negligible (f j))
    (h : ∀ᶠ i in s.U, g i ^ 2 ≤ ∑ j, f j i ^ 2) :
    s.Negligible g := by
  refine negligible_of_sq ?_ h
  rw [eval_eq_zero_iff]
  simpa only [Finset.mul_sum, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun j _ => s.eval_eq_zero_iff.mp (hf j).eval_sq)

section Metric

variable {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    {x y z : ∀ i, X i}

theorem Negligible.bound_dist (hf : s.Negligible f) (h : ∀ᶠ i in s.U, dist (x i) (y i) ≤ f i) :
    s.Negligible fun i => dist (x i) (y i) := hf.mono (fun _ => dist_nonneg) h

theorem Negligible.symm (h : s.Negligible fun i => dist (x i) (y i)) :
    s.Negligible fun i => dist (y i) (x i) := h.congr (.of_forall fun _ => dist_comm ..)

theorem Negligible.trans (h : s.Negligible fun i => dist (x i) (y i))
    (h' : s.Negligible fun i => dist (y i) (z i)) :
    s.Negligible fun i => dist (x i) (z i) :=
  (h.add h').bound_dist (.of_forall fun _ => dist_triangle ..)

theorem Negligible.dist_sub_dist {x' y' : ∀ i, X i}
    (hx : s.Negligible fun i => dist (x i) (x' i))
    (hy : s.Negligible fun i => dist (y i) (y' i)) :
    s.Negligible fun i => dist (x i) (y i) - dist (x' i) (y' i) := by
  refine (hx.add hy).mono_sq (.of_forall fun i => ?_)
  apply sq_le_sq'
  all_goals
    linarith [dist_triangle (x i) (x' i) (y i), dist_triangle (x' i) (y' i) (y i),
      dist_triangle (x' i) (x i) (y' i), dist_triangle (x i) (y i) (y' i),
      dist_comm (y i) (y' i), dist_comm (x i) (x' i)]

end Metric

theorem Negligible.sub_symm (h : s.Negligible fun i => f i - g i) :
    s.Negligible fun i => g i - f i :=
  h.mono_sq (.of_forall fun _ => (sub_sq_comm ..).le)

theorem Negligible.sub_eval {c : ℝ} (h : s.Negligible fun i => f i - g i)
    (hg : s.eval (fun i => g i ^ 2) = algebraMap ℝ _ c) :
    s.eval (fun i => f i ^ 2) = algebraMap ℝ _ c := by
  let F (i : ι) := √(s.weight i) * f i
  let G (i : ι) := √(s.weight i) * g i
  rw [eval_tendsto_iff] at hg ⊢
  have hsub : Tendsto (fun i => F i - G i) s.U (𝓝 0) := by
    simpa [F, G, mul_sub] using h.tendsto
  have hG : Tendsto (fun i => G i ^ 2) s.U (𝓝 c) := by
    simpa only [G, mul_pow, Real.sq_sqrt (s.nonneg _)]
  have hsub' : Tendsto (fun i => |F i| - |G i|) s.U (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => abs_abs_sub_abs_le_abs_sub ..)
      ((tendsto_zero_iff_abs_tendsto_zero _).1 hsub)
  have hc : 0 ≤ c := ge_of_tendsto hG (.of_forall fun _ => sq_nonneg _)
  have hF : Tendsto (fun i => |F i|) s.U (𝓝 √c) := by
    simpa [Real.sqrt_sq_eq_abs] using hsub'.add hG.sqrt
  simpa only [sq_abs, F, mul_pow, Real.sq_sqrt (s.nonneg _), Real.sq_sqrt hc] using hF.pow 2

theorem Negligible.sub_eval_iff (h : s.Negligible fun i => f i - g i) (c : ℝ) :
    s.eval (fun i => f i ^ 2) = algebraMap ℝ _ c ↔
    s.eval (fun i => g i ^ 2) = algebraMap ℝ _ c :=
  ⟨h.sub_symm.sub_eval, h.sub_eval⟩

theorem Negligible.sub_le {c : ℝ} (h : s.Negligible fun i => f i - g i)
    (hg : s.eval (fun i => g i ^ 2) ≤ algebraMap ℝ _ c) :
    s.eval (fun i => f i ^ 2) ≤ algebraMap ℝ _ c := by
  have h₀ : algebraMap ℝ _ 0 ≤ s.eval (fun i => g i ^ 2) := by
    rw [map_zero]
    exact s.eval_nonneg (.of_forall fun _ => sq_nonneg _)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, s.eval (fun i => g i ^ 2) = algebraMap ℝ _ a :=
    ⟨_, trim_bounded h₀ hg⟩
  rw [h.sub_eval ha, ← ha]
  exact hg

theorem Negligible.sub_le_iff (h : s.Negligible fun i => f i - g i) (c : ℝ) :
    s.eval (fun i => f i ^ 2) ≤ algebraMap ℝ _ c ↔
    s.eval (fun i => g i ^ 2) ≤ algebraMap ℝ _ c :=
  ⟨h.sub_symm.sub_le, h.sub_le⟩

/-- Negligibility for every input sequence implies a uniform negligible bound.
Positivity assumption to conclude on the *unscaled* values; e.g. automatic
with DigitScale weights. -/
theorem negligible_uniform (hs : ∀ᶠ i in s.U, 0 < s.weight i)
    {X : ι → Type*} [∀ i, Nonempty (X i)] (F : ∀ i, X i → ℝ)
    (h : ∀ x : ∀ i, X i, s.Negligible fun i => F i (x i)) :
    ∃ b : ι → ℝ, s.Negligible b ∧ ∀ᶠ i in s.U, ∀ x, |F i x| ≤ b i := by
  let b i := ⨆ x, |F i x|
  have eps (c : ℝ) (hc : 0 < c) :
      ∀ᶠ i in s.U, ∀ x, |F i x| ≤ c / √(s.weight i) := by
    let x i := Classical.epsilon fun x => ¬ |F i x| ≤ c / √(s.weight i)
    filter_upwards [hs, ((h x).tendsto.eventually (Metric.ball_mem_nhds 0 hc))] with i hi he y
    simp only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at he
    by_contra h'
    exact Classical.epsilon_spec (⟨y, h'⟩ : ∃ y, ¬ |F i y| ≤ c / √(s.weight i))
      ((le_div_iff₀' (Real.sqrt_pos.2 hi)).mpr he.le)
  have bd : ∀ᶠ i in s.U, ∀ x, |F i x| ≤ b i := by
    filter_upwards [eps 1 one_pos] with i hi x
    refine le_ciSup (f := fun x => |F i x|) ⟨1 / √(s.weight i), ?_⟩ x
    rintro _ ⟨y, rfl⟩
    exact hi y
  refine ⟨b, negligible_iff.mpr (tendsto_order.2 ⟨?_, ?_⟩), bd⟩
  · intro c hc
    filter_upwards [bd] with i hi
    inhabit X i
    exact hc.trans_le (mul_nonneg (Real.sqrt_nonneg _) ((abs_nonneg _).trans (hi default)))
  · intro c hc
    filter_upwards [hs, eps _ (half_pos hc)] with i hi h
    exact ((le_div_iff₀' (Real.sqrt_pos.2 hi)).mp (ciSup_le h)).trans_lt (half_lt_self hc)

end OAI.Analysis.Scale
