module

public import OAI.NumberTheory.Langlands.AR.Boxes
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AR.Hom.HomBasic

/-!
# Reading all between two floors
-/

public section

namespace OAI.NumberTheory.Langlands.AR.Boxes

open scoped Ac

variable {I V Ω : Type} {n : I → ℝ} {e : V → I} {R : AR n} {a t : V → ℝ} [Fintype V]

theorem dot_add (n : I → ℝ) (e : V → I) (a b : V → ℝ) :
    dot n e (fun v => a v + b v) = dot n e a + dot n e b := by
  simp only [dot, mul_add, Finset.sum_add_distrib]

theorem dot_sub (n : I → ℝ) (e : V → I) (a b : V → ℝ) :
    dot n e (fun v => a v - b v) = dot n e a - dot n e b := by
  simp only [dot, mul_sub, Finset.sum_sub_distrib]

theorem dot_mul (n : I → ℝ) (e : V → I) (a : V → ℝ) (x : ℝ) :
    dot n e (fun v => a v * x) = dot n e a * x := by
  simp only [dot, Finset.sum_mul, mul_assoc]

include R in
theorem dot_mono (h : a ≤ t) : dot n e a ≤ dot n e t :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (R.n_pos _).le

theorem score_top {X} (U : Sb (R.gen X)) (ht : a ≤ t) :
    score (⊤ : Stack e R X a t) U =
      -R.d X U + ((degree n e a * len _ (R.gen X) -
        degree n e t * (len _ (R.gen X) - rk U) : ℝ) : EReal) := by
  have : residue (⊤ : Stack e R X a t) U = fun v => (t v - a v) * (len _ (R.gen X) - rk U) := by
    funext v
    change gap ⊤ _ = _
    rw [gap, top_inf_eq, Sb.rk_top, R.len_win, R.rk_sp, max_eq_left (sub_nonneg.mpr (ht v)), mul_sub]
  rw [score, this, dot_mul, dot_sub]
  unfold degree
  exact congrArg (fun x : ℝ => -R.d X U + (x : EReal)) (by ring)

theorem iInf_score_top (h : R.Flat) (ht : a ≤ t) {X} :
    (⨅ U, score (⊤ : Stack e R X a t) U) =
      (((degree n e a - max (degree n e t) 0) * len _ (R.gen X) : ℝ) : EReal) := by
  rw [sub_mul]
  apply le_antisymm
  · rcases le_total 0 (degree n e t) with ht'|ht'
    · refine (iInf_le _ ⊥).trans ?_
      rw [score_top _ ht, max_eq_left ht', Sb.rk_bot, sub_zero, AR.d_bot, neg_zero, zero_add]
    · refine (iInf_le _ ⊤).trans ?_
      rw [score_top _ ht, max_eq_right ht', Sb.rk_top, sub_self, mul_zero, zero_mul,
        h.d_top, neg_zero, zero_add]
  · refine le_iInf fun U => ?_
    have hU : 0 ≤ len _ (R.gen X) - rk U := by
      rw [← Sb.rk_top]
      exact sub_nonneg.mpr (rk_mono le_top)
    rw [score_top _ ht]
    exact (EReal.coe_le_coe (sub_le_sub_left (mul_le_mul (le_max_left _ _)
      (sub_le_self _ (rk_nonneg _)) hU (le_max_right _ _)) _)).trans
      (le_add_of_nonneg_left (EReal.neg_nonneg.mpr (h.d_nonpos _ U)))

variable {Z : Ladder n Ω} {L : Panel.Law Ω} (h : Z.Good L) (i : ℕ)

include h in
theorem step_len X :
    len _ ((Z.R (i+1)).gen ((Z.step i).row X)) = len _ ((Z.R i).gen X) :=
  ((h.tower.valid i).toScales.gen_len X).trans (one_mul _)

include h in
theorem drill_top (N : ℕ) (ht : a ≤ t) {X} :
    drill Z N i X (⊤ : Stack e (Z.R i) X a t) =
      (((degree n e a - max (degree n e t) 0) * len _ ((Z.R i).gen X) : ℝ) : EReal) := by
  induction N generalizing i with
  | zero => rw [drill, iInf_score_top (h.flat i) ht]
  | succ N ih =>
    have : climb (Z.step i).toHom (⊤ : Stack e (Z.R i) X a t) = ⊤ :=
      funext fun _ => Hom.winSub_top ..
    rw [drill, this, ih, step_len h]

include h in
theorem price_top (ht : a ≤ t) {X} :
    price Z i (⊤ : Stack e (Z.R i) X a t) =
      (((degree n e a - max (degree n e t) 0) * len _ ((Z.R i).gen X) : ℝ) : EReal) := by
  simp [price, drill_top h i _ ht]

theorem price_le_score {X} (D : Stack e (Z.R i) X a t) (U) :
    price Z i D ≤ score D U :=
  (iInf_le _ 0).trans (by rw [drill]; exact iInf_le _ U)

end OAI.NumberTheory.Langlands.AR.Boxes

/-! Finite stacks of subobjects -/

namespace OAI.NumberTheory.Langlands.AR.Boxes

variable {C D : Ac} [Abel C] [Abel D] {X Y : C}
variable {ι : Type*}

theorem push_sup (f : Mor X Y) (s : Finset ι) (U : ι → Sb X) :
    f.push (s.sup U) = s.sup (fun i => f.push (U i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.sup_insert, Mor.push_sup, ih]

theorem sub_sup {F : AF C D} (h : F.Exact) (s : Finset ι) (U : ι → Sb X) :
    F.sub (s.sup U) = s.sup (fun i => F.sub (U i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.sup_insert, h.sub_sup, ih]

end OAI.NumberTheory.Langlands.AR.Boxes
