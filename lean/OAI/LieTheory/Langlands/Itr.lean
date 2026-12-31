module

public import OAI.LieTheory.Langlands.Local
public import OAI.LieTheory.Langlands.Deriv
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Iterated invariant derivatives
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open LieAlg

variable (X : LieAlg G) (xs ys : List (LieAlg G)) (f : G → E)

lemma leftItr_nil : leftItr [] f = f := rfl

lemma leftItr_cons : leftItr (X :: xs) f = leftDeriv X (leftItr xs f) := rfl

lemma leftItr_append : leftItr (xs ++ ys) f = leftItr xs (leftItr ys f) :=
  List.foldr_append

lemma rightItr_nil : rightItr [] f = f := rfl

lemma rightItr_cons : rightItr (X :: xs) f = rightDeriv X (rightItr xs f) := rfl

lemma rightItr_append : rightItr (xs ++ ys) f = rightItr xs (rightItr ys f) :=
  List.foldr_append

lemma leftD_zero : leftD (0 : G → E) = 0 := by
  ext
  simp [leftD]

lemma leftDeriv_zero : leftDeriv X (0 : G → E) = 0 := by
  ext
  rw [leftDeriv, leftD_zero]
  rfl

variable [IsMatrixLie G]

/-! ### Inversion and right derivatives -/

lemma rightDeriv_eq_leftDeriv (g : G) :
    rightDeriv X f g = leftDeriv (Ad g⁻¹ X) f g := by
  let e := (Ad g⁻¹).toLinearEquiv.toContinuousLinearEquiv
  have h : (fun Y => f (exp Y * g)) = (fun Y => f (g * exp Y)) ∘ e := by
    ext Y
    change _ = f (_ * exp (Ad g⁻¹ Y))
    rw [exp_Ad, mul_assoc g⁻¹, mul_inv_cancel_left, inv_inv]
  rw [rightDeriv, rightD, h, e.comp_right_fderiv, map_zero]
  rfl

lemma rightD_eq_neg_leftD_comp_inv (g : G) :
    rightD f g = -leftD (fun x => f x⁻¹) g⁻¹ := by
  simpa only [rightD, leftD, mul_inv_rev, smul_zero, neg_one_smul, exp_neg, inv_inv] using
    (fderiv_comp_smul (f := fun Y => f (g⁻¹ * exp Y)⁻¹) (x := 0) (-1 : ℝ))

lemma rightDeriv_eq_leftDeriv_comp_inv (g : G) :
    rightDeriv X f g = leftDeriv (-X) (fun x => f x⁻¹) g⁻¹ := by
  rw [rightDeriv, leftDeriv, rightD_eq_neg_leftD_comp_inv, map_neg]
  rfl

lemma rightItr_eq_leftItr_comp_inv (g : G) :
    rightItr xs f g = leftItr (xs.map (-·)) (fun x => f x⁻¹) g⁻¹ := by
  induction xs generalizing g with
  | nil => simp [rightItr_nil, leftItr_nil]
  | cons X xs ih =>
    rw [rightItr_cons, List.map_cons, leftItr_cons, rightDeriv_eq_leftDeriv_comp_inv]
    simp only [ih, inv_inv]

/-! ### Smoothness -/

variable {g : G} {f}

lemma IsCAt.leftItr (h : IsCAt n f g) (xs : List (LieAlg G))
    (hn : m + xs.length ≤ n) : IsCAt m (Langlands.leftItr xs f) g := by
  induction xs generalizing m with
  | nil => exact h.of_le (by simpa using hn)
  | cons X xs ih =>
    rw [leftItr_cons]
    refine (ih (m := m + 1) ?_).leftDeriv le_rfl X
    rwa [add_assoc, add_comm 1, ← Nat.cast_succ]

lemma IsC.leftItr (h : IsC n f) (xs : List (LieAlg G)) (hn : m + xs.length ≤ n) :
    IsC m (Langlands.leftItr xs f) :=
  isC_iff_isCAt.mpr fun g => (h.isCAt g).leftItr xs hn

lemma IsCAt.rightD (h : IsCAt n f g) (hmn : m + 1 ≤ n) :
    IsCAt m (Langlands.rightD f) g := by
  rw [funext (rightD_eq_neg_leftD_comp_inv f)]
  have hg : IsCAt n (fun x => f x⁻¹) g⁻¹ := IsCAt.comp_inv (by simpa)
  exact (hg.leftD hmn).comp_inv.neg

lemma IsCAt.rightDeriv (h : IsCAt n f g) (hmn : m + 1 ≤ n) (X : LieAlg G) :
    IsCAt m (Langlands.rightDeriv X f) g :=
  (h.rightD hmn).clm_apply isCAt_const

lemma IsC.rightD (h : IsC n f) (hmn : m + 1 ≤ n) :
    IsC m (Langlands.rightD f) :=
  isC_iff_isCAt.mpr fun g => (h.isCAt g).rightD hmn

lemma IsC.rightDeriv (h : IsC n f) (hmn : m + 1 ≤ n) (X : LieAlg G) :
    IsC m (Langlands.rightDeriv X f) :=
  isC_iff_isCAt.mpr fun g => (h.isCAt g).rightDeriv hmn X

lemma IsCAt.hasDerivAt_right (h : IsCAt n f g) (hn : n ≠ 0) (X : LieAlg G) :
    HasDerivAt (fun t : ℝ => f (exp (t • X) * g)) (Langlands.rightDeriv X f g) 0 := by
  have hg : IsCAt n (fun x => f x⁻¹) g⁻¹ := IsCAt.comp_inv (by simpa)
  rw [rightDeriv_eq_leftDeriv_comp_inv]
  simpa only [mul_inv_rev, smul_neg, exp_neg, inv_inv] using hg.hasDerivAt hn (-X)

lemma IsCAt.rightItr (h : IsCAt n f g) (xs : List (LieAlg G))
    (hn : m + xs.length ≤ n) : IsCAt m (Langlands.rightItr xs f) g := by
  rw [funext (rightItr_eq_leftItr_comp_inv xs f)]
  have hg : IsCAt n (fun x => f x⁻¹) g⁻¹ := IsCAt.comp_inv (by simpa)
  exact (hg.leftItr _ (by simpa)).comp_inv

lemma IsC.rightItr (h : IsC n f) (xs : List (LieAlg G)) (hn : m + xs.length ≤ n) :
    IsC m (Langlands.rightItr xs f) :=
  isC_iff_isCAt.mpr fun g => (h.isCAt g).rightItr xs hn

lemma infty_add_natCast (n : ℕ) : ∞ + n = ∞ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, ih]; simp

lemma IsC.smooth_leftItr (h : Smooth f) : Smooth (Langlands.leftItr xs f) :=
  h.leftItr _ (infty_add_natCast _).le

lemma IsC.smooth_rightItr (h : Smooth f) : Smooth (Langlands.rightItr xs f) :=
  h.rightItr _ (infty_add_natCast _).le

lemma IsC.smooth_rightDeriv (h : Smooth f) : Smooth (Langlands.rightDeriv X f) :=
  h.rightDeriv (by simp) X

/-! ### Locality and support -/

lemma leftD_eq_of_eventuallyEq {k : G → E} (he : f =ᶠ[𝓝 g] k) :
    leftD f g = leftD k g :=
  EventuallyEq.fderiv_eq ((tendsto_coord _).eventually he)

variable (f)

lemma tsupport_leftD_subset : tsupport (leftD f) ⊆ tsupport f := by
  intro g hg
  contrapose hg
  rw [notMem_tsupport_iff_eventuallyEq] at hg ⊢
  filter_upwards [eventually_eventually_nhds.mpr hg] with x hx
  rw [leftD_eq_of_eventuallyEq hx, leftD_zero]

lemma tsupport_leftDeriv_subset : tsupport (leftDeriv X f) ⊆ tsupport f :=
  (tsupport_comp_subset (g := fun d : LieAlg G →L[ℝ] E => d X) (by rfl) (leftD f)).trans
    (tsupport_leftD_subset _)

lemma tsupport_rightD_subset : tsupport (rightD f) ⊆ tsupport f := by
  intro g hg
  contrapose hg
  rw [notMem_tsupport_iff_eventuallyEq] at hg ⊢
  filter_upwards [eventually_eventually_nhds.mpr hg] with x hx
  ext Y
  change rightDeriv Y f x = 0
  rw [rightDeriv_eq_leftDeriv, leftDeriv, leftD_eq_of_eventuallyEq hx, leftD_zero]
  rfl

lemma tsupport_rightDeriv_subset : tsupport (rightDeriv X f) ⊆ tsupport f :=
  (tsupport_comp_subset (g := fun d : LieAlg G →L[ℝ] E => d X) (by rfl) (rightD f)).trans
    (tsupport_rightD_subset _)

lemma tsupport_leftItr_subset : tsupport (leftItr xs f) ⊆ tsupport f := by
  induction xs with
  | nil => exact Set.Subset.rfl
  | cons X xs ih => exact (tsupport_leftDeriv_subset _ _).trans ih

lemma tsupport_rightItr_subset : tsupport (rightItr xs f) ⊆ tsupport f := by
  induction xs with
  | nil => exact Set.Subset.rfl
  | cons X xs ih => exact (tsupport_rightDeriv_subset _ _).trans ih

variable {f}

lemma _root_.OAI.LieTheory.Langlands.HasCompactSupport.leftD (hf : HasCompactSupport f) :
    HasCompactSupport (leftD f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_leftD_subset f)

lemma _root_.OAI.LieTheory.Langlands.HasCompactSupport.leftDeriv (hf : HasCompactSupport f) :
    HasCompactSupport (leftDeriv X f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_leftDeriv_subset X f)

lemma _root_.OAI.LieTheory.Langlands.HasCompactSupport.leftItr (hf : HasCompactSupport f) :
    HasCompactSupport (leftItr xs f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_leftItr_subset xs f)

lemma _root_.OAI.LieTheory.Langlands.HasCompactSupport.rightD (hf : HasCompactSupport f) :
    HasCompactSupport (rightD f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_rightD_subset f)

lemma _root_.OAI.LieTheory.Langlands.HasCompactSupport.rightDeriv (hf : HasCompactSupport f) :
    HasCompactSupport (rightDeriv X f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_rightDeriv_subset X f)

lemma _root_.OAI.LieTheory.Langlands.HasCompactSupport.rightItr (hf : HasCompactSupport f) :
    HasCompactSupport (rightItr xs f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_rightItr_subset xs f)

end OAI.LieTheory.Langlands
