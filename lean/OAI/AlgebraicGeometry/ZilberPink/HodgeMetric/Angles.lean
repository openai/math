module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Angles for avoiding punctures
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace Trail
open Complex
open scoped ComplexConjugate

/-- A ray away from all listed punctures. -/
structure Away (s : Finset ℂ) (c : ℝ) (a : ℂ) : Prop where
  one : 1 ≤ c
  ne : a ≠ 0
  norm : ‖a‖ ≤ 1
  far {z} (hz : z ∈ s) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ ≤ c * ‖t * a - z‖

lemma Away.exp_im {s c a} (h : Away s c a) {z : ℂ} (hz : z ∈ s) (w : ℂ)
    (e : exp w * a = z) :
    1 ≤ c * |w.im| := by
  subst z
  have zw : 0 < ‖exp w * a‖ := norm_pos_iff.mpr (mul_ne_zero (exp_ne_zero _) h.ne)
  rw [← mul_le_mul_iff_left₀ zw, one_mul]
  refine (h.far hz (Real.exp_pos w.re).le).trans ?_
  have w' : (Real.exp w.re : ℂ) = exp (I * (-w.im : ℝ)) * exp w := by
    rw [ofReal_exp,← exp_add]
    congr 1
    apply Complex.ext <;> simp
  rw [w',mul_assoc,← sub_one_mul,norm_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ zw.le
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans h.one)
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by simp)

/-- Select a slope. -/
private lemma slope (s : Finset ℝ) (n : ℕ) (h : s.card ≤ n) :
    ∃ r : ℝ, |r| ≤ 1 ∧ ∀ t ∈ s, 1 ≤ 2*(n+1:ℝ)*|t-r| := by
  by_contra! bad
  let f (i : Fin (n+1)) := (i.val : ℝ)/(n+1)
  choose g hg lo using fun i => bad (f i) (by
    dsimp [f]
    rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
    exact_mod_cast i.isLt.le)
  have lt {i j : Fin (n+1)} (e : g i = g j) : j.val ≤ i.val := by
    have qi := lo i
    have qj := lo j
    rw [← abs_of_nonneg (show 0 ≤ 2*(n+1:ℝ) by positivity),← abs_mul, mul_sub,
      show ∀ k, 2*(n+1:ℝ)*f k = 2*k.val from fun k => by dsimp [f];field_simp, abs_lt] at qi qj
    rw [e] at qi
    by_contra! bad'
    have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast bad'
    linarith
  have inj : Function.Injective (fun i => (⟨g i,hg i⟩ : s)) := fun _ _ e =>
    Fin.ext (le_antisymm (lt (congrArg Subtype.val e).symm) (lt (congrArg Subtype.val e)))
  simpa using (Fintype.card_le_of_injective _ inj).trans
    (by simpa using h : Fintype.card s ≤ n)

private def peg (r : ℝ) : ℂ := ⟨1/2,r/2⟩

private def charge (n : ℕ) := 8 * (n+1:ℝ) + 2

private def test (z : ℂ) := z.im/z.re

private lemma away (s : Finset ℂ) (n : ℕ) (r : ℝ) (h : |r| ≤ 1)
    (gap : ∀ z ∈ s, 1 ≤ 2*(n+1:ℝ)*|test z - r|) :
    Away s (charge n) (peg r) := by
  have N : (0:ℝ) ≤ n := by positivity
  refine ⟨by unfold charge; linarith, ?_, ?_, ?_⟩
  · intro e; simpa [peg] using congrArg re e
  · apply (norm_le_abs_re_add_abs_im _).trans
    simp [peg,abs_div]; linarith
  intro z hz t _
  let a := (t:ℂ)*peg r - z
  have k (u : ℝ) : |u*r| ≤ |u| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  have d : |z.im-z.re*r| ≤ 2*‖a‖ := by
    rw [show z.im-z.re*r = a.re*r-a.im by simp [a,peg]; ring]
    apply (abs_sub _ _).trans
    linarith [abs_im_le_norm a, abs_re_le_norm a, k a.re]
  have v : |z.re| ≤ 2*(n+1:ℝ) * (2*‖a‖) := by
    by_cases e : z.re = 0
    · rw [e,abs_zero]; positivity
    apply (le_mul_of_one_le_left (abs_nonneg _) (gap z hz)).trans
    rw [mul_assoc,← abs_mul,(show (_ - _) * z.re = z.im-z.re*r by unfold test;field_simp)]
    gcongr
  change _ ≤ _ * ‖a‖
  unfold charge
  linarith [norm_le_abs_re_add_abs_im z, k z.re, abs_sub_abs_le_abs_sub z.im (z.re*r)]

theorem angles (n : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (s t : Finset ℂ), s.card + t.card ≤ n →
      ∃ a, Away s c a ∧ Away t c (1-a) := by
  classical
  refine ⟨charge n, by unfold charge; linarith [(show (0:ℝ) ≤ n by positivity)],?_⟩
  intro s t h
  obtain ⟨r,k,gap⟩ := slope (s.image test ∪ t.image (fun z => -test z)) n
    ((Finset.card_union_le ..).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans h))
  refine ⟨peg r, away _ _ _ k (fun z hz =>
    gap _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))), ?_⟩
  rw [show 1-peg r = peg (-r) by apply Complex.ext <;> simp [peg] <;> ring]
  apply away _ _ _ (by rwa [abs_neg])
  intro z hz
  rw [← abs_neg (_ - _),show -(test z - -r) = -test z-r by ring]
  exact gap _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))

end Trail
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
