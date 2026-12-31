module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pick
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Thin.SparseSet
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidLimit
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.JetBound.RapidExp
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidTools
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Window
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Positive template via pairs of shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


open Filter Real Window

namespace Template

variable {a : ℝ} {f : ℝ → ℝ}

/-- An even majorant just big enough. -/
def Large (a : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, f (-x) = f x) ∧ ∀ x, (cosh (a*x))⁻¹ ≤ f x

theorem start (ha : 0 < a) :
    ∃ f, Large a f ∧ Rapid (cone a) f := by
  let g (x : ℝ) := rise 1 (-1) x * exp (-a*x)
  have hg (x) : 0 ≤ g x := mul_nonneg (smoothTransition.nonneg _) (exp_pos _).le
  have bg : Rapid (cone a) g := by
    intro j
    refine ⟨_, (((rise_rapid 1 (-1)).bound j).cut (JetBound.exponential (-a) j)).on_support
      (2*a) (cone_cont _) (by fun_prop) ?_⟩
    intro x hx
    have h : -1 ≤ x := le_of_not_gt (fun h => hx (by simp [rise_lo zero_le_one h.le]))
    rcases le_total x 0 with hn | hp
    · rw [cone, abs_of_nonpos hn]
      nlinarith
    rw [cone, abs_of_nonneg hp]
    linarith
  refine ⟨(2:ℝ) • (g + fun x => g (-x)), ⟨fun x => by simp [add_comm], ?_⟩,
    (bg.add fun j => ⟨_, (bg.bound j).reflect (by simp [cone])⟩).smul _⟩
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have h (x : ℝ) (hx : 0 ≤ x) : (cosh (a*x))⁻¹ ≤ 2 * (g x + g (-x)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hg (-x))) (by norm_num))
    rw [show g x = (exp (a*x))⁻¹ from by
      unfold g; rw [rise_hi zero_lt_one (by simpa), one_mul, neg_mul, exp_neg],
      cosh_eq]
    field_simp
    linarith [exp_pos (-(a*x))]
  intro x
  rcases le_total 0 x with hp | hn
  · exact h x hp
  rw [add_comm]
  simpa using h (-x) (by simpa)

/-- Cosine-zero operator, rescaled to retain the lower bound. -/
def toss (a s : ℝ) (f : ℝ → ℝ) :=
  (cosh (a*s)/2) • ((fun x => f (x-s)) + fun x => f (x- -s))

private theorem harm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4/(x+y) ≤ x⁻¹ + y⁻¹ := by field_simp; nlinarith [sq_nonneg (x-y)]

theorem Large.toss (h : Large a f) (s : ℝ) : Large a (toss a s f) := by
  constructor
  · intro x
    simp only [Template.toss, Pi.smul_apply, Pi.add_apply, sub_neg_eq_add]
    rw [show -x-s = -(x+s) by ring, show -x+s = -(x-s) by ring, h.1, h.1, add_comm]
  intro x
  have he : cosh (a*(x-s)) + cosh (a*(x- -s)) = 2*cosh (a*x)*cosh (a*s) := by
    rw [mul_sub, sub_neg_eq_add, mul_add, cosh_sub, cosh_add]
    ring
  have hlo := (harm (cosh_pos _) (cosh_pos _)).trans (add_le_add (h.2 (x-s)) (h.2 (x- -s)))
  apply le_trans _ (mul_le_mul_of_nonneg_left hlo (half_pos (cosh_pos (a*s))).le)
  rw [he]; field_simp; norm_num

variable {C : ℝ} {j : ℕ}

theorem toss_bound (ha : 0 < a) (h : JetBound (cone a) j f C) (s : ℝ) :
    JetBound (cone a) j (toss a s f) (exp ((a*s)^2) * C) := by
  have lim (b : ℝ) (hb : b = a ∨ b = -a) :
      JetBound (b * ·) j (toss a s f) (exp ((a*s)^2) * C) := by
    have bound (t) : JetBound (b * ·) j (fun x => f (x-t)) (exp (b*t)*C) :=
      (h.translateExact t).reweight _ fun _ x _ => by
        rcases hb with rfl|rfl
        · unfold cone
          nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (x-t)) ha.le]
        · unfold cone
          nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (x-t)) ha.le]
    apply (((bound s).add (bound (-s))).smul _).weaken
    rw [abs_of_pos (half_pos (cosh_pos _)), ← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ h.nonneg
    have e : cosh (b*s) = cosh (a*s) := by rcases hb with rfl|rfl <;> simp
    rw [cosh_eq] at e
    rw [mul_neg, div_mul_eq_mul_div, mul_div_assoc, e]
    have l := cosh_le_exp_half_sq (a*s)
    exact (mul_self_le_mul_self (cosh_pos _).le l).trans_eq (by rw [← exp_add, add_halves])
  refine ⟨(lim a (.inl rfl)).smooth, fun hk x => ?_⟩
  rcases le_total x 0 with hn | hp
  · simpa [cone, abs_of_nonpos hn] using (lim (-a) (.inr rfl)).est hk x
  simpa [cone, abs_of_nonneg hp] using (lim a (.inl rfl)).est hk x

theorem toss_kill (ha : 0 < a) (hf : Rapid (cone a) f) (u t : ℝ) (hu : u ≠ 0)
    (h : t = u ∨ pick f t = 0) : pick (toss a (π/2/u) f) t = 0 := by
  have tr (s) : Rapid (cone a) (fun x => f (x-s)) :=
    fun j => ⟨_, (hf.bound j).translate ha.le _⟩
  rw [toss, pick_smul, (tr _).pick_add (tr _) ha, pick_translate, pick_translate, ← add_mul]
  rcases h with rfl | h
  · push_cast
    have : (t:ℂ) ≠ 0 := by exact_mod_cast hu
    rw [mul_neg, show Complex.I*t*(π/2/t) = Complex.ofReal (π/2) * Complex.I by
      push_cast; field_simp, ← neg_mul, ← Complex.ofReal_neg,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp
  simp [h]

theorem finite (ha : 0 < a) :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ ∀ S : Finset ℝ, 0 ∉ S →
      ∃ g, Large a g ∧ (∀ t ∈ S, pick g t = 0) ∧
        ∀ j, JetBound (cone a) j g
          (exp ((a * (π/2))^2 * ∑ t ∈ S, 1 / t^2) * M j) := by
  obtain ⟨f, hf, rf⟩ := start ha
  refine ⟨_, rf.nonneg, fun S => ?_⟩
  induction S using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨f, hf, by simp, fun j => by simpa using rf.bound j⟩
  | @insert u S hu ih =>
    intro nz
    simp only [Finset.mem_insert, not_or] at nz
    obtain ⟨g, hg, kills, bd⟩ := ih nz.2
    have rg : Rapid (cone a) g := fun j => ⟨_, bd j⟩
    refine ⟨_, hg.toss (π/2/u), fun t ht =>
      toss_kill ha rg u t (Ne.symm nz.1) ((Finset.mem_insert.mp ht).imp_right (kills t)), fun j => ?_⟩
    rw [Finset.sum_insert hu, mul_add, show (a * (π/2))^2 * (1/u^2) = (a*(π/2/u))^2 by ring,
      exp_add, mul_assoc]
    exact toss_bound ha (bd j) _

end Template

/-- Positive even template vanishing spectrally at every nonzero request. -/
theorem Thin.template {X : Set ℝ} (h : Thin X) {a : ℝ} (ha : 0 < a) :
    ∃ f, Rapid (cone a) f ∧ (∀ x, f (-x) = f x) ∧ (∀ x, exp (-cone a x) ≤ f x) ∧
      ∀ t ∈ X, t ≠ 0 → pick f t = 0 := by
  let Y := X \ {0}
  have hY : Thin Y := h.mono Set.sdiff_subset
  obtain ⟨S, hs, all⟩ := hY.exhaust
  obtain ⟨D, hD⟩ := hY.square
  obtain ⟨M, hM, make⟩ := Template.finite ha
  choose f hf kills bd using fun n => make (S n) (fun h => (hs n h).2 rfl)
  have all_bd (j n) : JetBound (cone a) j (f n) (exp ((a * (π/2))^2 * D) * M j) := by
    apply (bd n j).weaken
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hD _ (hs n)) (sq_nonneg _))) (hM j)
  obtain ⟨g, hg, φ, hφ, lim⟩ := JetBound.subseq
    (fun x => mul_nonneg ha.le (abs_nonneg x)) all_bd
  refine ⟨g, fun j => ⟨_, hg j⟩, fun x =>
    tendsto_nhds_unique (lim _) ((lim _).congr (fun n => ((hf _).1 x).symm)), ?_, ?_⟩
  · intro x
    apply le_trans _ (ge_of_tendsto' (lim x) (fun n => (hf _).2 x))
    rw [exp_neg]
    apply (inv_le_inv₀ (exp_pos _) (cosh_pos _)).mpr
    rw [cosh_eq]
    have p := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) ha.le)
    have q := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs x) ha.le)
    rw [mul_neg] at q
    unfold cone; linarith
  · intro t ht nz
    obtain ⟨n, hn⟩ := all t ⟨ht, nz⟩
    exact tendsto_nhds_unique (pick_limit ha (fun k => all_bd 0 (φ k)) lim t)
      (tendsto_const_nhds.congr' ((hφ.tendsto_atTop.eventually (eventually_ge_atTop n)).mono
        (fun k hk => (kills _ _ (hn _ hk)).symm)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
