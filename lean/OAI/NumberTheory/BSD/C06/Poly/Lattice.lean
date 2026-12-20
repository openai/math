module

public import OAI.NumberTheory.BSD.C06.Poly.Basic
public import OAI.NumberTheory.BSD.AG.Pos.PDD
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C06.Poly.Topology
import OAI.NumberTheory.BSD.AG.Widths.Density
import OAI.NumberTheory.BSD.AG.Widths.ProjectPull
import OAI.NumberTheory.BSD.C06.Poly.Grid

/-!
# Nonnegativity from a lattice test

It suffices to test on translated PSD good widths that are
positive definite on divided axes. We extend to real widths
by density on divided axes, and by separate affinity on
ordinary axes (the latter are discrete in good widths).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OAI.NumberTheory.BSD.EP.Poly

open scoped ComplexOrder
open Filter Topology FMat

variable {s : Scope} {P : EP.Poly} {U V W : Width}

private def TestPos (s : Scope) (P : EP.Poly) (W : Width) : Prop :=
  ∀ ⦃V⦄, GoodWidthIn s V → 0 ≤ V → 0 ≤ P (W + V)

private theorem TestPos.self (h : TestPos s P W) : 0 ≤ P W := by
  simpa using h .zero le_rfl

private theorem TestPos.add (h : TestPos s P W) (g : GoodWidthIn s V) (n : 0 ≤ V) :
    TestPos s P (W + V) := by
  intro U hu hn
  rw [add_assoc]
  exact h (g.add hu) (add_nonneg n hn)

private theorem slope {a b : ℝ} (h : ∀ n : ℕ, 0 ≤ a + (n * 2) * b) : 0 ≤ b := by
  by_contra! hn
  have hm := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) hn

  obtain ⟨n, hn⟩ := exists_nat_gt (a / (-(2 * b)))
  rw [div_lt_iff₀ (neg_pos.mpr hm), mul_neg, lt_neg_iff_add_neg, ← mul_assoc] at hn
  exact hn.not_ge (h n)

private theorem TestPos.ordinary (h : TestPos s P W) {i : Axis} (hi : i ∈ s)
    {r : ℝ} (hr : 0 ≤ r) : TestPos s P (W + r • i.sq) := by
  intro U hu hn
  rw [add_right_comm, P.add_smul_outer i.sqRow]
  refine add_nonneg (h hu hn) (mul_nonneg hr (slope (a := P (W+U)) (fun n => ?_)))
  have g : GoodWidthIn s (2 • i.sq) :=
    ⟨i.goodWidth_two_smul, (In.sq hi).smul _⟩
  rw [← P.add_smul_outer i.sqRow, mul_smul, Nat.cast_smul_eq_nsmul, two_smul ℝ,
    ← two_smul ℕ]
  exact h.add hu hn (g.nsmul n) (nsmul_nonneg (nsmul_nonneg i.sq_nonneg _) _)

private theorem TestPos.square (h : TestPos s P W)
    {c : Color} {x : MarkRow} (hx : RealRowIn s c x) :
    TestPos s P (W + outer x) := by
  intro U hu hn
  rw [add_right_comm, ← shift_apply]
  obtain ⟨y, g, ht⟩ := hx.exists_seq_good
  refine ge_of_tendsto' (tendsto_eval (l := atTop) (X := fun i => outer (y i)) tendsto_const_nhds
    (.outer hx.2) (Eventually.of_forall (fun i => In.outer (g i).2)) ?_) ?_
  · intro a _ b _
    simp only [outer_apply]
    exact (ht a).star.mul (ht b)
  · intro i
    rw [shift_apply]
    exact h.add hu hn (g i).outer (outer_nonneg _)

private theorem aux
    (h : TestPos s P W) (hv : RealWidthIn s V) (hn : 0 ≤ V) :
    0 ≤ P (W+V) := by
  refine (hv.psd_induction (P := fun V => ∀ ⦃W⦄, TestPos s P W → TestPos s P (W + V))
    hn ?_ ?_ ?_ ?_ h).self
  · simp
  · intro A B _ _ ha _ _ hb W h
    rw [← add_assoc]
    exact hb (ha h)
  · exact fun _ hi _ _ hr _ h => h.ordinary hi hr
  · exact fun _ _ hx _ h => h.square hx

private theorem of_pdd (h : ∀ ⦃V⦄, GoodWidthIn s V → PDD s V → 0 ≤ P (W + V)) :
    TestPos s P W := by
  intro V hv hn
  let d := projW (divPart s)
  let f (t : ℝ) := P (W + V + t • d)
  have cf : Continuous f := (P.isPolynomial _ _).continuous
  suffices hz : 0 ≤ f 0 by simpa only [f, zero_smul, add_zero] using hz

  refine ge_of_tendsto' ((cf.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat) ?_
  intro n
  dsimp only [Function.comp_apply, f]
  let r := 1 / (n + 1 : ℚ)
  rw [show (1 / (n + 1) : ℝ) = r by simp [r], Rat.cast_smul_eq_qsmul, add_assoc]
  have ad := allDiv_divPart s
  have g : GoodWidthIn s (r • d) :=
    ((GoodWidthIn.proj ad).qsmul ad r).mono (divPart_subset s)
  exact h (hv.add g) ⟨r, by unfold r; positivity, le_add_of_nonneg_left hn⟩

public section

theorem extend_nonneg (h : ∀ ⦃V⦄, GoodWidthIn s V → 0 ≤ V → 0 ≤ P (W + V))
    (hv : RealWidthIn s V) (hn : 0 ≤ V) : 0 ≤ P (W + V) :=
  aux h hv hn

theorem On.nonneg_of (hp : P.On s)
    (h : ∀ ⦃V⦄, GoodWidthIn s V → 0 ≤ V → 0 ≤ P (W + V)) :
    P.Nonneg W :=
  hp.nonneg (fun _ => extend_nonneg h)

theorem On.nonneg_of_pdd (hp : P.On s)
    (h : ∀ ⦃V⦄, GoodWidthIn s V → PDD s V → 0 ≤ P (W + V)) :
    P.Nonneg W :=
  hp.nonneg_of (of_pdd h)

theorem Nonneg.of_good (h : ∀ ⦃V⦄, GoodWidth V → 0 ≤ V → 0 ≤ P (W + V)) :
    P.Nonneg W := by
  intro V hv hn
  obtain ⟨_, hs⟩ := V.exists_in
  exact extend_nonneg (fun _ g => h g.1) ⟨hv, hs⟩ hn

theorem nonneg_of (P : EP.Poly) (h : ∀ ⦃V⦄, GoodWidth V → 0 ≤ V → 0 ≤ P V) :
    P.Nonneg 0 :=
  .of_good (by simpa only [zero_add] using h)

theorem extend_nonneg_all (h : ∀ V, GoodWidthIn s V → 0 ≤ P V)
    (hw : W.In s) : 0 ≤ P W := by
  rw [← P.project W]
  have hr : RealWidthIn s (projectWidth W) := ⟨realWidth_projectWidth _, hw.projectWidth⟩
  obtain ⟨V, hv, he⟩ := ((eventually_goodWidthIn s).and
    (eventually_ge_herm hr.neg.2 hr.neg.1.herm)).exists
  rw [← neg_add_cancel_left V (projectWidth W)]
  exact extend_nonneg (fun _ hu _ => h _ (hv.neg.add hu)) (hv.toRealWidthIn.add hr)
    (neg_le_iff_add_nonneg.mp he)

theorem const_of_nonneg_in (h : ∀ V, GoodWidthIn s V → 0 ≤ P V)
    (hw : W.In s) : P W = P 0 := by
  rw [← P.project W]
  refine (square_induction_in (p := fun V => V.In s ∧ P V = P 0) ⟨.zero, rfl⟩ ?_
    ⟨realWidth_projectWidth W, hw.projectWidth⟩).2
  intro V x r hx hs ih
  have hi (t : ℝ) := In.add ih.1 ((In.outer hs).smul t)
  have hl (t : ℝ) := extend_nonneg_all h (hi t)
  simp only [P.add_smul_outer hx] at hl
  have hp : 0 ≤ (u x • P) V := slope (fun n => hl _)
  have hm : 0 ≤ -(u x • P) V :=
    slope (a := P V) (fun n => by rw [mul_neg, ← neg_mul]; exact hl _)
  exact ⟨hi r, by rw [P.add_smul_outer hx, hp.antisymm' (neg_nonneg.mp hm),
    mul_zero, add_zero, ih.2]⟩

theorem On.const_of_nonneg (hp : P.On s) (h : ∀ V, GoodWidthIn s V → 0 ≤ P V)
    (W : Width) : P W = P 0 :=
  (hp W).symm.trans (const_of_nonneg_in h .restrict)

theorem const_of_nonneg (h : ∀ V, GoodWidth V → 0 ≤ P V)
    (W : Width) : P W = P 0 :=
  let ⟨_, hs⟩ := W.exists_in
  const_of_nonneg_in (fun V hv => h V hv.1) hs

end
end OAI.NumberTheory.BSD.EP.Poly
