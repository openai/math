module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pasting paced fields

Auxiliary for retraction and pacing: interpolate periodic fields slowly changing
from cell to cell, with approximation bounds uniform over all shifts. Extracted
from the vacuum pacing construction so it also applies to packed launch fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Paste

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Filter Set
open scoped ContDiff Topology FastInstances

variable {n k m p : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : V n} {f : ℤ → V n → E} {δ : ℝ}

def slowTime (p : ℕ) (x : V n) := ell x / shift p

lemma step_pos (hp : 0 < p) : 0 < shift (p : ℤ) := shift_pos (by exact_mod_cast hp)

lemma time_cd (hx : x ≠ 0) : ContDiffAt ℝ k (slowTime p) x :=
  (contDiffAt_ell hx).div_const _

lemma time_dy (hp : 0 < p) (hx : x ≠ 0) (j : ℤ) :
    slowTime p (dy (j * p) x) = slowTime p x + j := by
  rw [slowTime, ell_dy hx, shift_mul, add_div, mul_div_cancel_right₀ _ (step_pos hp).ne']
  rfl

/-- Use a compact weight so we can immediately apply CdBall.smul. -/
def weight (p : ℕ) (i : ℤ) : V n → ℝ :=
  puncture fun x => Real.smoothTransition (2 * (slowTime p x - i) - 1 / 2) *
    Real.smoothTransition (3 - (slowTime p x - i))

lemma weight_zero {i : ℤ} (hx : x ≠ 0) (h : slowTime p x - i ≤ 1 / 4) :
    weight p i x = 0 := by
  rw [weight, puncture_eq _ hx, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma weight_one {i : ℤ} (hx : x ≠ 0) (h : 3 / 4 ≤ slowTime p x - i)
    (h' : slowTime p x - i ≤ 2) : weight p i x = 1 := by
  rw [weight, puncture_eq _ hx, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma weight_dy (hp : 0 < p) (i j : ℤ) (x : V n) :
    weight p (i + j) (dy (j * p) x) = weight p i x := by
  by_cases hx : x = 0
  · simp [hx, weight]
  rw [weight, puncture_eq _ ((dy_eq_zero _).not.mpr hx), weight, puncture_eq _ hx,
    time_dy hp hx, Int.cast_add, add_sub_add_right_eq_sub]

lemma weight_annular (hp : 0 < p) : Annular (weight (n := n) p 0) := by
  refine ⟨_, isCompact_band 0 (3 * shift p), fun h => h.1 rfl, fun x hx => ?_⟩
  change weight p 0 x ≠ 0 at hx
  have hne : x ≠ 0 := by rintro rfl; exact hx (puncture_at_zero _)
  rw [weight, puncture_eq _ hne, Int.cast_zero, sub_zero, mul_ne_zero_iff] at hx
  have hl := lt_of_not_ge (fun h => hx.1 (Real.smoothTransition.zero_of_nonpos h))
  have hu := lt_of_not_ge (fun h => hx.2 (Real.smoothTransition.zero_of_nonpos h))
  have hl' := (le_div_iff₀ (step_pos hp)).mp (show 0 ≤ slowTime p x by linarith)
  rw [zero_mul] at hl'
  exact ⟨hne, hl',
    (div_le_iff₀ (step_pos hp)).mp (show slowTime p x ≤ 3 by linarith)⟩

lemma weight_bound (hp : 0 < p) (m : ℕ) : ∃ C, ∀ i, CdBall m (weight (n := n) p i) C := by
  have hs : ContDiff ℝ m Real.smoothTransition :=
    Real.smoothTransition.contDiff (n := (m : ℕ∞))
  have hw : IsCd m (weight (n := n) p 0) := by
    apply isCd_puncture
    intro x hx
    have h := (time_cd (k := m) (p := p) hx).sub (contDiffAt_const (c := ((0 : ℤ) : ℝ)))
    exact (hs.contDiffAt.comp _ ((contDiffAt_const.mul h).sub contDiffAt_const)).mul
      (hs.contDiffAt.comp _ (contDiffAt_const.sub h))
  obtain ⟨C, hC⟩ := (weight_annular hp).cd_mem hw
  refine ⟨C, fun i => ?_⟩
  have he : weight (n := n) p i = recenter (-i * p) (weight p 0) :=
    funext fun x => by simpa only [add_neg_cancel] using! (weight_dy hp i (-i) x).symm
  rw [he]
  exact CdBall.recenter hC _

/-- Pastes two consecutive phases on a strip. They are full fields and will already
be periodic, so we do not transform either by a translation. -/
def blend (p : ℕ) (i : ℤ) (f : ℤ → V n → E) : V n → E :=
  f i + weight (n := n) p i • (f (i + 1) - f i)

def paste (p : ℕ) (f : ℤ → V n → E) : V n → E :=
  fun x => blend p ⌊slowTime p x⌋ f x

lemma blend_apply (i : ℤ) :
    blend p i f x = f i x + weight p i x • (f (i + 1) x - f i x) := rfl

lemma paste_local (hx : x ≠ 0) :
    paste p f =ᶠ[𝓝 x] blend p ⌊slowTime p x⌋ f := by
  set i := ⌊slowTime p x⌋
  have hs : (i : ℝ) ≤ slowTime p x ∧ slowTime p x < (i : ℝ) + 1 := Int.floor_eq_iff.mp rfl
  filter_upwards [eventually_ne_nhds hx,
    (time_cd (k := 0) hx).continuousAt.eventually
      (Ioo_mem_nhds ((sub_lt_self (i : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)).trans_le hs.1) hs.2)]
    with y hy h
  obtain ⟨hl, hu⟩ := h
  rcases le_or_gt (i : ℝ) (slowTime p y) with he|he
  · rw [paste, Int.floor_eq_iff.mpr ⟨he, hu⟩]
  · have he' : ⌊slowTime p y⌋ = i - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    simp only [paste, he', blend_apply, sub_add_cancel]
    rw [weight_one hy (by push_cast; linarith) (by push_cast; linarith),
      weight_zero hy (by linarith), one_smul, zero_smul, add_zero, add_sub_cancel]

lemma paste_const (p : ℕ) (g : V n → E) :
    paste p (fun _ => g) = g :=
  funext fun x => by rw [paste, blend_apply, sub_self, smul_zero, add_zero]

lemma paste_sub (p : ℕ) (f g : ℤ → V n → E) :
    paste p (f - g) = paste p f - paste p g :=
  funext fun x => by
    simp only [paste, blend_apply, Pi.sub_apply]
    rw [sub_sub_sub_comm, smul_sub, ← add_sub_add_comm]

lemma paste_zero (h : ∀ i, f i 0 = 0) : paste p f 0 = 0 := by
  rw [paste, blend_apply, h, h, sub_self, smul_zero, add_zero]

lemma paste_shift (hp : 0 < p) (hl : ∀ i, Loops p (f i)) (h : ∀ i, f i 0 = 0) (j : ℤ) :
    paste p (fun i => f (i + j)) = scroll (j * p) (paste p f) := by
  funext x
  by_cases hx : x = 0
  · rw [scroll_apply, hx, (dy_eq_zero _).mpr rfl, paste_zero h, paste_zero (fun i => h (i + j))]
  have he (i : ℤ) : f i (dy (j * p) x) = f i x := congrFun ((hl i).scroll_mul j) x
  rw [scroll_apply, paste, paste, time_dy hp hx, Int.floor_add_intCast, blend_apply, blend_apply,
    weight_dy hp, he, he, add_right_comm _ 1 j]

structure BoundedPaste (n p m : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  local_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : V n}
      (hx : x ≠ 0) {f : ℤ → V n → E} {r : ℝ} :
    cdGauge m (f ⌊slowTime p x⌋) r → cdGauge m (f (⌊slowTime p x⌋ + 1)) r →
    ContDiffAt ℝ m (paste p f) x ∧ cnorm m (paste p f) x ≤ C * r

lemma paste_bound (n : ℕ) (hp : 0 < p) (m : ℕ) : ∃ C, BoundedPaste n p m C := by
  obtain ⟨B, hw⟩ := weight_bound (n := n) hp m
  have hb := (hw 0).nonneg
  refine ⟨1 + 2 ^ m * B * 2, by positivity, ?_⟩
  intro E _ _ x hx f r h₁ h₂
  let i := ⌊slowTime p x⌋
  have hb' : CdBall m (blend p i f) ((1 + 2 ^ m * B * 2) * r) := by
    rw [add_mul, one_mul, mul_assoc _ 2 r, two_mul r]
    exact (cdGauge_valid _).add h₁ ((hw i).smul ((cdGauge_valid _).sub h₂ h₁))
  exact ⟨(hb'.isCd.contDiffAt hx).congr_of_eventuallyEq (paste_local hx),
    (cnorm_congr (paste_local hx)).trans_le (hb'.bound hx)⟩

variable {C : ℝ}

lemma BoundedPaste.bound (h : BoundedPaste n p m C)
    (hf : ∀ i, cdGauge m (f i) δ) : cdGauge m (paste p f) (C * δ) :=
  ⟨⟨paste_zero (fun i => (hf i).1.at_zero),
    fun hx => (h.local_bound hx (hf _) (hf _)).1⟩,
   mul_nonneg h.pos.le (hf 0).2, fun hx => (h.local_bound hx (hf _) (hf _)).2⟩

lemma BoundedPaste.delta (h : BoundedPaste n p m C) {f' : ℤ → V n → E}
    (hf : ∀ i, cdGauge m (f' i - f i) δ) :
    cdGauge m (paste p f' - paste p f) (C * δ) := by
  rw [← paste_sub]
  exact h.bound hf

lemma slow_dist (h : ∀ i, cdGauge m (f (i+1) - f i) δ) (i j : ℤ) :
    cdGauge m (f (i + j) - f j) (|(i : ℝ)| * δ) := by
  induction i using Int.induction_on with
  | zero =>
    simpa only [zero_add, sub_self, Int.cast_zero, abs_zero, zero_mul] using
      (cdGauge_valid (n := n) (E := E) m).zero
  | succ n ih =>
    have he := (cdGauge_valid _).add (h (n + j)) ih
    rw [sub_add_sub_cancel, add_right_comm (n : ℤ) j] at he
    push_cast at *
    rw [abs_of_nonneg (by positivity)] at he ⊢
    rwa [add_mul, one_mul, add_comm _ δ]
  | pred n ih =>
    have he := (cdGauge_valid _).add ((cdGauge_valid _).neg (h (-↑n - 1 + j))) ih
    rw [neg_sub, add_right_comm _ j 1, sub_add_cancel, sub_add_sub_cancel] at he
    push_cast at *
    rw [abs_neg, abs_of_nonneg (by positivity)] at he
    rw [show -(n : ℝ) - 1 = -(n + 1 : ℝ) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rwa [add_mul, one_mul, add_comm _ δ]

lemma BoundedPaste.shadow (hC : BoundedPaste n p m C) (hp : 0 < p)
    (hl : ∀ i, Loops p (f i)) (hz : ∀ i, f i 0 = 0)
    (hf : ∀ i, cdGauge m (f (i+1) - f i) δ) (j : ℤ) {R : ℝ} (hx : x ∈ band (-R) R) :
    cnorm m (scroll (j * p) (paste p f) - f j) x ≤ C * (|R| / Cyl.shift p + 1) * δ := by
  let A := |R| / Cyl.shift p
  let t := slowTime p x
  have ht : -A ≤ t ∧ t ≤ A := by
    rw [← abs_le]
    unfold t slowTime A
    rw [abs_div, abs_of_pos (step_pos hp)]
    exact div_le_div_of_nonneg_right ((abs_le.mpr hx.2).trans (le_abs_self _)) (step_pos hp).le
  let u := (fun i => f (i + j)) - (fun _ => f j)
  have he : scroll (j * p) (paste p f) - f j = paste p u := by
    rw [← paste_shift hp hl hz, paste_sub, paste_const]
  rw [he, mul_assoc]
  have hi (i : ℤ) (hi : -(A + 1) ≤ (i : ℝ) ∧ (i : ℝ) ≤ A + 1) :
      cdGauge m (u i) ((A + 1) * δ) :=
    (cdGauge_valid _).mono (slow_dist hf i j)
      (mul_le_mul_of_nonneg_right (abs_le.mpr hi) (hf 0).2)
  have hl : (⌊t⌋ : ℝ) ≤ t ∧ t < (⌊t⌋ : ℝ) + 1 := Int.floor_eq_iff.mp rfl
  exact (hC.local_bound hx.1 (hi ⌊t⌋ (by constructor <;> linarith))
    (hi (⌊t⌋ + 1) (by push_cast; constructor <;> linarith))).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Paste
