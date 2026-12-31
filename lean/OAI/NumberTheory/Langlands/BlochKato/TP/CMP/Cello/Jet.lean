module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum

/-!
# Elementary smooth bounds
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

open scoped ContDiff
open Real Filter

structure Jet (k : ℕ) (M : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ j ≤ k, ∀ x, |iteratedDeriv j f x| ≤ M

namespace Jet

variable {k k' : ℕ} {M M' : ℝ} {f g : ℝ → ℝ}

lemma abs (h : Jet k M f) (x : ℝ) : |f x| ≤ M := by
  simpa using h.bound 0 (Nat.zero_le _) x

lemma nonneg (h : Jet k M f) : 0 ≤ M := (abs_nonneg _).trans (h.abs 0)

lemma mono (h : Jet k M f) (hb : M ≤ M') : Jet k M' f :=
  ⟨h.smooth, fun j hj x => (h.bound j hj x).trans hb⟩

lemma lower (h : Jet k M f) (hk : k' ≤ k) : Jet k' M f :=
  ⟨h.smooth, fun j hj => h.bound j (hj.trans hk)⟩

lemma congr (h : Jet k M f) (he : ∀ x, f x = g x) : Jet k M g := funext he ▸ h

lemma lipschitz (h : Jet k M f) (hk : 1 ≤ k) (x y : ℝ) :
    |f x - f y| ≤ M * |x-y| := by
  rw [← norm_eq_abs, ← norm_eq_abs]
  apply convex_univ.norm_image_sub_le_of_norm_deriv_le _ _ (Set.mem_univ _) (Set.mem_univ _)
  · exact fun z _ => h.smooth.differentiable (by simp) z
  · intro z _
    simpa using h.bound 1 hk z

lemma const (k : ℕ) (c : ℝ) : Jet k |c| (fun _ => c) := by
  refine ⟨contDiff_const, fun j _ x => ?_⟩
  rw [iteratedDeriv_const]
  split
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

lemma zero (k : ℕ) : Jet k 0 (fun _ => 0) := by simpa using const k 0

lemma le_infty (j : ℕ) : (j : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top)

lemma smooth_nat (h : Jet k M f) (j : ℕ) : ContDiff ℝ j f := h.smooth.of_le (le_infty j)

lemma add (h : Jet k M f) (h' : Jet k M' g) : Jet k (M+M') (fun x => f x + g x) := by
  refine ⟨h.smooth.add h'.smooth, fun j hj x => ?_⟩
  rw [iteratedDeriv_fun_add (h.smooth_nat j).contDiffAt (h'.smooth_nat j).contDiffAt]
  exact (abs_add_le _ _).trans (add_le_add (h.bound j hj _) (h'.bound j hj _))

lemma sub (h : Jet k M f) (h' : Jet k M' g) : Jet k (M+M') (fun x => f x - g x) := by
  refine ⟨h.smooth.sub h'.smooth, fun j hj x => ?_⟩
  rw [iteratedDeriv_fun_sub (h.smooth_nat j).contDiffAt (h'.smooth_nat j).contDiffAt]
  exact (abs_sub _ _).trans (add_le_add (h.bound j hj _) (h'.bound j hj _))

lemma mul (h : Jet k M f) (h' : Jet k M' g) :
    Jet k (2^k*M*M') (fun x => f x * g x) := by
  refine ⟨h.smooth.mul h'.smooth, fun j hj x => ?_⟩
  rw [iteratedDeriv_fun_mul (h.smooth_nat j).contDiffAt (h'.smooth_nat j).contDiffAt]
  have := h.nonneg
  have := h'.nonneg
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), j.choose i * M * M' := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have := Finset.mem_range.mp hi
      gcongr
      · exact h.bound _ (by omega) _
      · exact h'.bound _ (by omega) _
    _ = 2^j*M*M' := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      simp
    _ ≤ _ := by gcongr; norm_num

lemma translate (h : Jet k M f) (a : ℝ) : Jet k M (fun x => f (x+a)) := by
  refine ⟨h.smooth.comp (contDiff_id.add contDiff_const), fun j hj x => ?_⟩
  rw [iteratedDeriv_comp_add_const]
  exact h.bound j hj _

lemma dilate (h : Jet k M f) {a B : ℝ} (ha : |a| ≤ B) (hB : 1 ≤ B) :
    Jet k (B^k*M) (fun x => f (a*x)) := by
  refine ⟨h.smooth.comp (contDiff_const.mul contDiff_id), fun j hj x => ?_⟩
  rw [iteratedDeriv_comp_const_mul (h.smooth_nat j), abs_mul, abs_pow]
  exact mul_le_mul
    ((pow_le_pow_left₀ (abs_nonneg _) ha j).trans (pow_le_pow_right₀ hB hj))
    (h.bound j hj _) (abs_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)

lemma affine (h : Jet k M f) {a B : ℝ} (ha : |a| ≤ B) (hB : 1 ≤ B) (b : ℝ) :
    Jet k (B^k*M) (fun x => f (a*x+b)) := (h.translate b).dilate ha hB

lemma sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, Jet k M (f i)) : Jet k (s.card*M) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero k
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Finset.sum_insert hi,
      Nat.cast_add, Nat.cast_one]
    rw [add_comm _ (1:ℝ), add_mul, one_mul]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj =>
      h j (Finset.mem_insert_of_mem hj)))

/-- Smooth and constant on both tails gives uniform jet bounds. -/
lemma exists_tail (k : ℕ) (hf : ContDiff ℝ ∞ f) {a b l r : ℝ}
    (hl : ∀ x < a, f x = l) (hr : ∀ x, b < x → f x = r) :
    ∃ M, 1 ≤ M ∧ Jet k M f := by
  have hc : Continuous (fun x => ∑ j ∈ Finset.range (k+1), |iteratedDeriv j f x|) :=
    continuous_finsetSum _ fun j _ => (hf.continuous_iteratedDeriv j (le_infty j)).abs
  obtain ⟨C,hC⟩ := isCompact_Icc (a:=a) (b:=b) |>.bddAbove_image hc.continuousOn
  have := abs_nonneg l
  have := abs_nonneg r
  have := abs_nonneg C
  refine ⟨1 + |l| + |r| + |C|, by linarith, hf, fun j hj x => ?_⟩
  rcases lt_or_ge x a with hx|hx
  · have h : f =ᶠ[nhds x] fun _ => l := (gt_mem_nhds hx).mono hl
    rw [h.iteratedDeriv_eq]
    exact ((const k l).bound j hj x).trans (by linarith)
  rcases lt_or_ge b x with hx'|hx'
  · have h : f =ᶠ[nhds x] fun _ => r := (lt_mem_nhds hx').mono hr
    rw [h.iteratedDeriv_eq]
    exact ((const k r).bound j hj x).trans (by linarith)
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), |iteratedDeriv i f x| :=
      Finset.single_le_sum (f := fun i => |iteratedDeriv i f x|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    _ ≤ C := hC ⟨x, ⟨hx,hx'⟩, rfl⟩
    _ ≤ _ := by linarith [le_abs_self C]

lemma exists_compact (k : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ M, 1 ≤ M ∧ Jet k M f := by
  obtain ⟨l,hl⟩ := IsCompact.bddBelow hc
  obtain ⟨r,hr⟩ := IsCompact.bddAbove hc
  refine exists_tail k hf (a:=l) (b:=r) (l:=0) (r:=0) (fun x hx => ?_) (fun x hx => ?_)
  · exact not_ne_iff.mp (fun he => hx.not_ge (hl (subset_tsupport f he)))
  · exact not_ne_iff.mp (fun he => hx.not_ge (hr (subset_tsupport f he)))

lemma step_exists (k : ℕ) : ∃ M, 1 ≤ M ∧ Jet k M smoothTransition :=
  exists_tail k smoothTransition.contDiff
    (fun _ h => smoothTransition.zero_of_nonpos h.le)
    (fun _ h => smoothTransition.one_of_one_le h.le)

def stepBound (k : ℕ) : ℝ := (step_exists k).choose

lemma stepBound_ge (k : ℕ) : 1 ≤ stepBound k := (step_exists k).choose_spec.1

lemma step (k : ℕ) : Jet k (stepBound k) smoothTransition := (step_exists k).choose_spec.2

end Jet

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
