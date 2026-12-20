module
public import OAI.NumberTheory.BSD.RADCOM.C09.Center.CenterLaw
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Deletion
public import OAI.NumberTheory.BSD.RADCOM.HMat.BlockBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Positive
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Saturation of deletion inequalities

Zero background unless specified. Saturation at an index means
full slope (given by deletion) for future increases of width.
We develop propagation along rank-one motions via a differential
inequality, and switching between indices via first variation.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology Classical


section Derivative
variable {f f' : ℝ → ℝ} {a b : ℝ}

theorem le_of_deriv_left_nonpos (h : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioc a b, HasDerivWithinAt f (f' x) (Set.Iic x) x)
    (hn : ∀ x ∈ Set.Ioc a b, f' x ≤ 0) :
    f b ≤ f a := by
  have mx x (hx : x ∈ Set.Ico (-b) (-a)) : -x ∈ Set.Ioc a b :=
    ⟨by linarith [hx.2], neg_le.mp hx.1⟩
  have hd' : ∀ x ∈ Set.Ico (-b) (-a),
      HasDerivWithinAt (fun t => - f (-t)) (f' (-x)) (Set.Ici x) x := by
    intro x hx
    simpa [Function.comp_def] using! ((hd _ (mx x hx)).scomp x
      ((hasDerivWithinAt_id x (Set.Ici x)).neg) (fun y hy => (neg_le_neg hy : -y ≤ -x))).neg
  have hc' : ContinuousOn (fun x => - f (-x)) (Set.Icc (-b) (-a)) :=
    (hc.comp continuous_neg.continuousOn (fun _ hx =>
      ⟨by linarith [hx.2], neg_le.mp hx.1⟩)).neg
  simpa using image_le_of_deriv_right_le_deriv_boundary (f' := fun x => f' (-x))
    (B := fun _ => - f b) (B' := fun _ => 0) hc' hd' (by simp) continuousOn_const
    (by intro x _; exact hasDerivWithinAt_const ..) (fun x hx => hn _ (mx x hx))
    (Set.right_mem_Icc.mpr (neg_le_neg h))

theorem eq_of_deriv_left_zero (h : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioc a b, HasDerivWithinAt f 0 (Set.Iic x) x) :
    f b = f a :=
  le_antisymm (le_of_deriv_left_nonpos (f' := fun _ => 0) h hc hd (fun _ _ => le_rfl))
    (neg_le_neg_iff.mp (le_of_deriv_left_nonpos (f := fun x => - f x) (f' := fun _ => -0) h hc.neg
      (fun x hx => (hd x hx).neg) (by simp)))

theorem nonpos_of_deriv_left_le (h : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioc a b, HasDerivWithinAt f (f' x) (Set.Iic x) x)
    (C : ℝ) (hn : ∀ x ∈ Set.Ioc a b, f' x ≤ C * f x)
    (ha : f a = 0) : f b ≤ 0 := by
  have le : Real.exp (-C * b) * f b ≤ Real.exp (-C * a) * f a := by
    refine le_of_deriv_left_nonpos (f := fun x => Real.exp (-C * x) * f x)
      (f' := fun x => Real.exp (-C * x) * (-C * 1) * f x + Real.exp (-C * x) * f' x)
      h (ContinuousOn.mul (by fun_prop) hc) ?_ ?_
    · intro x hx
      exact ((hasDerivWithinAt_id _ _).const_mul (-C)).exp.mul (hd x hx)
    · intro x hx
      linarith [mul_le_mul_of_nonneg_left (hn x hx) (Real.exp_pos (-C * x)).le]
  rw [ha, mul_zero] at le
  exact nonpos_of_mul_nonpos_right le (Real.exp_pos _)

end Derivative

namespace Sky

variable {G : QGroup} {a : ℕ}
variable (S : Sky G a)
variable {I J : Type} [Finite I] [Finite J]
variable {D : HMat I} {i : I} {s : ℝ}

/-- Deficit from full slope across a width interval. -/
def satGap (D : HMat I) (i : I) (s : ℝ) : ℝ :=
  s * S.without 0 D i -
    (S.center 0 (D + wdiag a (atOne i s)) - S.center 0 D)

/-- Saturated at an index (zero background). -/
def Sat (D : HMat I) (i : I) : Prop :=
  ∀ ⦃s⦄, 0 ≤ s → S.satGap D i s = 0

variable [S.CenterLaw]

theorem satGap_nonneg (D : HMat I) (i : I) (hs : 0 ≤ s) :
    0 ≤ S.satGap D i s :=
  sub_nonneg.mpr (S.center_secant 0 D i hs).2

theorem continuous_satGap (i : I) (s : ℝ) :
    Continuous (fun D => S.satGap D i s) :=
  (continuous_const.mul ((S.continuous_center _).comp
    (HMat.continuous_select _))).sub
      (((S.continuous_center _).comp (continuous_id.add continuous_const)).sub
        (S.continuous_center _))

theorem isClosed_sat (i : I) : IsClosed {D | S.Sat D i} := by
  simp only [Sat, Set.ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_eq (S.continuous_satGap i s) continuous_const

omit [S.CenterLaw] in
theorem sat_iff : S.Sat D i ↔ ∀ s, 0 ≤ s →
    s * S.without 0 D i =
      S.center 0 (D + wdiag a (atOne i s)) - S.center 0 D := by
  simp [Sat, satGap, sub_eq_zero]

theorem sat_select (D : HMat I) (e : J ≃ I) (j : J) :
    S.Sat (D.select e) j ↔ S.Sat D (e j) := by
  simp only [sat_iff]
  refine forall_congr' fun s => forall_congr' fun _ => ?_
  rw [← select_wdiag_atOne a e.injective j s, ← HMat.add_select]
  rw [← S.without_reindex 0 D e j, ← S.center_reindex 0 D e,
    ← S.center_reindex 0 (D + _) e]
  rfl

theorem sat_block_inl (h : S.Sat D i) (D' : HMat J) :
    S.Sat (D.block 0 D') (.inl i) := by
  rw [sat_iff]
  intro s hs
  rw [block_add_wdiag_inl, ← Edges.block_zero, S.without_block_inl,
    S.center_block, S.center_block, ← sub_mul, ← mul_assoc, S.sat_iff.mp h s hs]

theorem sat_aug_iff (D : HMat I) (x : QCol I) {t : ℝ} (ht : 0 ≤ t) :
    S.Sat (D.aug x (t/a)) (.inr ()) ↔ S.loss 0 D x t = S.rate 0 D x := by
  have h : S.Sat (D.aug x (t/a)) (.inr ()) ↔
      ∀ s, 0 ≤ s → S.loss 0 D x (t+s) = S.loss 0 D x t := by
    rw [sat_iff]
    apply forall_congr'; intro s
    apply forall_congr'; intro _
    rw [aug_add_wdiag_inr, ← add_div, ← Edges.aug_zero, S.without_aug_inr,
      loss, loss]
    constructor <;> intro h <;> linarith
  rw [h]
  constructor
  · intro hh
    refine tendsto_nhds_unique tendsto_const_nhds ((S.tendsto_loss 0 D x).congr' ?_)
    filter_upwards [eventually_ge_atTop t] with u hu
    simpa only [add_sub_cancel] using hh _ (sub_nonneg.mpr hu)
  · intro hh s hs
    apply le_antisymm
    · rw [hh]
      exact S.loss_le_rate _ _ _ (add_nonneg ht hs)
    · exact S.loss_mono_width _ _ _ ht (le_add_of_nonneg_right hs)

theorem center_aug_lower (D : HMat I) (x : QCol I) {t : ℝ} (ht : 0 ≤ t) :
    t * S.center 0 D - S.rate 0 D x ≤ S.center 0 (D.aug x (t/a)) := by
  have h := S.loss_le_rate 0 D x ht
  rw [loss, Edges.aug_zero] at h
  exact sub_le_comm.mp h

theorem center_aug_of_sat (D : HMat I) (x : QCol I) {t : ℝ} (ht : 0 ≤ t)
    (h : S.Sat (D.aug x (t/a)) (.inr ())) :
    S.center 0 (D.aug x (t/a)) = t * S.center 0 D - S.rate 0 D x := by
  rw [← (S.sat_aug_iff _ _ ht).mp h, loss, Edges.aug_zero, sub_sub_cancel]

/-! ## Derivative and propagation -/

abbrev cutMat (D : HMat I) (i : I) : HMat {j // j ≠ i} :=
  D.select Subtype.val

abbrev cutCol (x : QCol I) (i : I) : QCol {j // j ≠ i} :=
  QMat.select (Subtype.val : {j // j ≠ i} → I) * x

omit [S.CenterLaw] in
theorem without_eq (D : HMat I) (i : I) :
    S.without 0 D i = S.center 0 (cutMat D i) := rfl

def satGapRate (D : HMat I) (i : I) (s : ℝ) (x : QCol I) : ℝ :=
  s * S.rate 0 (cutMat D i) (cutCol x i) -
    (S.rate 0 (D + wdiag a (atOne i s)) x - S.rate 0 D x)

theorem deriv_satGap (D : HMat I) (i : I) (s : ℝ) (x : QCol I) (t : ℝ) :
    HasDerivWithinAt (fun u => S.satGap (D + u • x.cov) i s)
      (S.satGapRate (D + t • x.cov) i s x) (Set.Iic t) t := by
  have cut (u : ℝ) :
      cutMat (D + u • x.cov) i = cutMat D i + u • (cutCol x i).cov := by
    rw [cutMat, HMat.add_select, HMat.smul_select, cutCol, QMat.cov_mul]
    rfl
  simp only [satGap, without_eq, satGapRate, cut,
    add_right_comm _ _ (wdiag a (atOne i s))]
  exact ((S.deriv_center ..).const_mul s).sub
    ((S.deriv_center ..).sub (S.deriv_center ..))

theorem sat_propagate_of_bound (h : S.Sat D i) (x : QCol I) (C : ℝ)
    (hb : ∀ u ∈ Set.Ioc (0:ℝ) 1, ∀ s, 0 ≤ s →
      S.satGapRate (D + u • x.cov) i s x ≤ C * S.satGap (D + u • x.cov) i s) :
    S.Sat (D + x.cov) i := by
  intro s hs
  rw [← one_smul ℝ x.cov]
  refine le_antisymm ?_ (S.satGap_nonneg _ _ hs)
  exact nonpos_of_deriv_left_le (f := fun u => S.satGap (D + u • x.cov) i s)
    (f' := fun u => S.satGapRate (D + u • x.cov) i s x) zero_le_one
    ((S.continuous_satGap i s).comp (by fun_prop)).continuousOn
    (fun _ _ => S.deriv_satGap ..) C (fun u hu => hb u hu s hs)
    (by simpa using h hs)

theorem satGapRate_le (x : QCol I) (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t)
    (h : S.Sat ((cutMat D i).aug (cutCol x i) (t/a)) (.inr ())) :
    S.satGapRate D i s x ≤ t * S.satGap D i s := by
  let D' := D + wdiag a (atOne i s)
  rw [satGapRate, satGap, without_eq]
  refine le_of_tendsto ((tendsto_const_nhds (x := s * S.rate 0 (cutMat D i) (cutCol x i))).sub
    ((S.tendsto_loss 0 D' x).sub (S.tendsto_loss 0 D x))) ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  have he := S.center_proj 0 D x i hs ht hT
  change S.center _ (D'.aug x _) - _ ≤
    _ + s * S.center ((0 : Edges {j // j ≠ i} Packet).aug 0)
      ((cutMat D i).aug (cutCol x i) _) at he
  simp only [loss, D', Edges.aug_zero] at he ⊢
  rw [S.center_aug_of_sat _ _ ht h] at he
  linarith only [he]

theorem sat_propagate (h : S.Sat D i) (x : QCol I) {t : ℝ} (ht : 0 ≤ t)
    (hsat : ∀ u ∈ Set.Ioc (0:ℝ) 1,
      S.Sat ((cutMat (D + u • x.cov) i).aug (cutCol x i) (t/a)) (.inr ())) :
    S.Sat (D + x.cov) i :=
  S.sat_propagate_of_bound h x t fun u hu _ hs => S.satGapRate_le x hs ht (hsat u hu)

/-! ## Two indices -/

theorem center_subsingleton [Subsingleton I] (D : HMat I) (i : I) :
    S.center 0 D = max (widths a D i) 0 := by
  let : Unique I := uniqueOfSubsingleton i
  let := Fintype.ofFinite I
  conv =>
    lhs
    rw [show D = wdiag a (widths a D) by
      apply HMat.ext_apply
      intro j k
      rw [Subsingleton.elim k j, wdiag_diag, coe_widths_div (Basic.pos' S)]]
  rw [S.center_wdiag_zero, Fintype.prod_unique, Subsingleton.elim default i]

omit [Finite I] in
include S in
theorem widths_pos_of_pd (h : D.PosDef) (i) : 0 < widths a D i :=
  mul_pos (by exact_mod_cast Basic.pos' S) (h.diagonal_pos i)

private theorem satGapRate_two (h : D.PosDef)
    (x : QCol I) (hs : 0 ≤ s)
    {j : I} (hne : i ≠ j) (hcov : ∀ r, r = i ∨ r = j) :
    S.satGapRate D i s x ≤
      (S.rate 0 (cutMat D i) (cutCol x i) / widths a D j) * S.satGap D i s := by
  let : Subsingleton {r // r ≠ i} :=
    ⟨fun r v => Subtype.ext (((hcov r).resolve_left r.2).trans
      ((hcov v).resolve_left v.2).symm)⟩
  have he : S.center 0 (cutMat D i) = widths a D j := by
    rw [S.center_subsingleton _ ⟨j,hne.symm⟩, cutMat, widths_select]
    exact max_eq_left (S.widths_pos_of_pd h j).le
  let D' := D + wdiag a (atOne i s)
  have le : (S.center 0 D' - S.center 0 D) * S.rate 0 (cutMat D i) (cutCol x i) ≤
      widths a D j * (S.rate 0 D' x - S.rate 0 D x) := by
    refine le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul (S.tendsto_loss ..))
      (tendsto_const_nhds.mul ((S.tendsto_loss ..).sub (S.tendsto_loss ..))) ?_
    -- positive widths eventually
    filter_upwards [eventually_gt_atTop 0] with t ht
    have g := S.center_three D (S.widths_pos_of_pd h) x i j hne hcov hs ht
    change widths a D j * (S.center 0 (D'.aug x (t/a)) - _) ≤
      (S.center 0 D' - _) * S.center 0 ((cutMat D i).aug (cutCol x i) (t/a)) at g
    simp only [loss, he, Edges.aug_zero]
    linarith only [g]
  rw [satGapRate, satGap, without_eq, he,
    div_mul_eq_mul_div, le_div_iff₀ (S.widths_pos_of_pd h j)]
  dsimp only [D'] at le
  linarith only [le]

theorem sat_propagate_two (hpd : D.PosDef) (h : S.Sat D i) (x : QCol I)
    {j : I} (hne : i ≠ j) (hcov : ∀ r, r = i ∨ r = j) :
    S.Sat (D + x.cov) i := by
  refine S.sat_propagate_of_bound h x
    (S.rate 0 (cutMat (D + x.cov) i) (cutCol x i) / widths a D j)
    (fun u hu s hs => ?_)
  have hlo : D ≤ D + u • x.cov := le_add_of_nonneg_right (smul_nonneg hu.1.le x.cov_nonneg)
  have hhi : D + u • x.cov ≤ D + x.cov := by
    simpa using add_le_add_right (smul_le_smul_of_nonneg_right hu.2 x.cov_nonneg) D
  refine (S.satGapRate_two (hpd.of_le hlo) x hs hne hcov).trans ?_
  apply mul_le_mul_of_nonneg_right _ (S.satGap_nonneg _ _ hs)
  exact div_le_div₀ (S.rate_nonneg ..)
    (S.rate_mono _ (HMat.select_mono _ hhi) _) (S.widths_pos_of_pd hpd j)
    (mul_le_mul_of_nonneg_left (HMat.diagonal_mono hlo j) (by positivity))

/-! ## Switching indices -/

theorem satGapRate_eq_zero (h : D.PosDef) (hall : ∀ D' : HMat I, D'.PosDef → S.Sat D' i)
    (x : QCol I) (hs : 0 ≤ s) :
    S.satGapRate D i s x = 0 := by
  have hd := S.deriv_satGap D i s x 0
  rw [zero_smul, add_zero] at hd
  have he : ∀ᶠ u in 𝓝 (0:ℝ), S.satGap (D + u • x.cov) i s = 0 := by
    have c : Tendsto (fun u : ℝ => D + u • x.cov) (𝓝 0) (𝓝 D) := by
      simpa using (tendsto_const_nhds (x := D)).add
        ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) _).smul (tendsto_const_nhds (x := x.cov)))
    filter_upwards [c.eventually h.eventually] with u hu using hall _ hu hs
  exact (uniqueDiffWithinAt_Iic _).eq_deriv _ hd
    ((hasDerivWithinAt_const _ _ 0).congr_of_eventuallyEq
      (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds)

/-- Saturation claim through size n on positive definite matrices. -/
def Through (n : ℕ) : Prop :=
  ∀ ⦃K : Type⦄ [Finite K], Nat.card K ≤ n → ∀ D : HMat K, D.PosDef → ∀ i, S.Sat D i

theorem card_cut (i : I) : Nat.card {j // j ≠ i} + 1 = Nat.card I := by
  simpa using Nat.card_congr (eraseEquiv i)

variable {n : ℕ}

theorem sat_switch_aug (ih : S.Through n) (hn : Nat.card I ≤ n)
    (x : QCol I) {t : ℝ}
    (h : (D.aug x (t/a)).PosDef) (hsat : S.Sat (D.aug x (t/a)) (.inr ())) (i : I) :
    S.Sat (D.aug x (t/a)) (.inl i) := by
  have hd : D.PosDef := h.ul
  have ht : 0 ≤ t := by
    simpa [widths_aug (Basic.pos' S)] using (S.widths_pos_of_pd h (.inr ())).le
  have hcut : ((cutMat D i).aug (cutCol x i) (t/a)).PosDef := by
    let f := Sum.map (Subtype.val : {j // j ≠ i} → I) (id : Unit → Unit)
    have e : (D.aug x (t/a)).select f = (cutMat D i).aug (cutCol x i) (t/a) := by
      apply HMat.ext_apply
      rintro (_|_) (_|_) <;> simp [f, cutMat, cutCol]
    rw [← e]
    exact h.select (Subtype.val_injective.sumMap Function.injective_id)
  have hc := ih (by simpa [card_cut] using hn) _ hcut (.inr ())
  intro s hs
  apply le_antisymm _ (S.satGap_nonneg _ _ hs)
  have hw : S.without 0 (D.aug x (t/a)) (.inl i) =
      S.center 0 ((cutMat D i).aug (cutCol x i) (t/a)) := by
    simpa using S.without_aug_inl 0 0 D x (t/a) i
  rw [satGap, aug_add_wdiag_inl, hw, S.center_aug_of_sat _ _ ht hc,
    S.center_aug_of_sat _ _ ht hsat]
  have hr := S.satGapRate_eq_zero hd (fun D' h' => ih hn D' h' i) x hs
  have hv := ih hn D hd i hs
  rw [satGapRate] at hr
  rw [satGap, without_eq] at hv
  linarith only [hr, congrArg (t * ·) hv, S.center_aug_lower
    (D + wdiag a (atOne i s)) x ht]

omit [Finite I] in
include S in
theorem exists_aug (D : HMat (I ⊕ Unit)) :
    ∃ (A : HMat I) (x : QCol I) (t : ℝ), D = A.aug x (t/a) := by
  refine ⟨D.ul, D.ur, a * D.lr.tr, ?_⟩
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast (Basic.pos' S).ne'
  rw [mul_div_cancel_left₀ _ ha, HMat.aug, HMat.scalar_tr, HMat.block_parts]

theorem sat_switch (ih : S.Through n) (hn : Nat.card I ≤ n+1)
    (h : D.PosDef) (hsat : S.Sat D i) (j : I) :
    S.Sat D j := by
  by_cases hj : j = i
  · rwa [hj]
  obtain ⟨A, x, t, e⟩ := S.exists_aug (D.select (eraseEquiv i))
  apply (S.sat_select D (eraseEquiv i) (.inl ⟨j,hj⟩)).mp
  rw [e]
  refine S.sat_switch_aug ih (by have := card_cut i; omega) _ ?_ ?_ _
  · rw [← e]
    exact h.select (eraseEquiv i).injective
  · rwa [← e, sat_select]

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
