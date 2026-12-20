module

public import OAI.NumberTheory.BSD.AG.Widths.IntegralDiag
import OAI.NumberTheory.BSD.AG.FMat.PDLift
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Signed width induction and positive definite decomposition
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

set_option maxSynthPendingDepth 4

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}
variable {i j k : Axis}

open Filter

private lemma dominate (p : W.PD J) (hs : A.In J) (hh : star A = A) :
    ∃ n : ℕ, 0 < n ∧ A ≤ n • W := by
  simpa only [Nat.cast_smul_eq_nsmul] using
    ((eventually_gt_atTop (0 : ℕ)).and
      (tendsto_natCast_atTop_atTop.eventually (p.eventually_le_smul hs hh))).exists

lemma Width.exists_add_nsmul_proj_nonneg (hs : W.In J) (hh : star W = W) :
    ∃ n : ℕ, 0 ≤ W + n • (2 • projW J) := by
  have p : (2 • projW J).PD J := by rw [two_smul]; exact PD.proj.add .proj
  obtain ⟨n, _, h⟩ := dominate p hs.neg (by simp [hh])
  exact ⟨n, neg_le_iff_add_nonneg'.mp h⟩

lemma GoodWidthIn.diff_nonneg (hw : GoodWidthIn J W) :
    ∃ A B, GoodWidthIn J A ∧ 0 ≤ A ∧ GoodWidthIn J B ∧ 0 ≤ B ∧ W = A - B := by
  obtain ⟨n, hn⟩ := Width.exists_add_nsmul_proj_nonneg hw.2 hw.1.herm
  exact ⟨_, _, hw.add (.nsmul .two_smul_proj n), hn, .nsmul .two_smul_proj n,
    nsmul_nonneg (nsmul_nonneg (proj_nonneg _) _) _, (add_sub_cancel_right _ _).symm⟩

lemma RealWidthIn.diff_nonneg (hw : RealWidthIn J W) :
    ∃ A B, RealWidthIn J A ∧ 0 ≤ A ∧ RealWidthIn J B ∧ 0 ≤ B ∧ W = A - B := by
  obtain ⟨n, hn⟩ := Width.exists_add_nsmul_proj_nonneg hw.2 hw.1.herm
  exact ⟨_, _, hw.add (.nsmul (.nsmul .proj _) n), hn, .nsmul (.nsmul .proj _) n,
    nsmul_nonneg (nsmul_nonneg (proj_nonneg _) _) _, (add_sub_cancel_right _ _).symm⟩

lemma GoodWidthIn.induction_two (hw : GoodWidthIn J W) {P : Width → Prop}
    (zero : P 0)
    (add : ∀ ⦃A B⦄, GoodWidthIn J A → P A → GoodWidthIn J B → P B → P (A+B))
    (neg : ∀ ⦃A⦄, GoodWidthIn J A → P A → P (-A))
    (ordinary : ∀ i ∈ J, i.div = false → P (single i i 2))
    (outer : ∀ ⦃c x⦄, GoodRowIn J c x → P (2 • outer x)) : P W := by
  have step {A} (h : GoodWidthIn J A) (n : 0 ≤ A) : P A :=
    h.psd_induction_two n zero (fun _ _ a _ p b _ => add a p b) ordinary outer
  obtain ⟨A, B, h, hp, g, gp, rfl⟩ := hw.diff_nonneg
  rw [sub_eq_add_neg]
  exact add h (step h hp) g.neg (neg g (step g gp))

lemma GoodWidthIn.induction (hw : GoodWidthIn J W) {P : Width → Prop}
    (zero : P 0)
    (add : ∀ ⦃A B⦄, GoodWidthIn J A → P A → GoodWidthIn J B → P B → P (A+B))
    (neg : ∀ ⦃A⦄, GoodWidthIn J A → P A → P (-A))
    (ordinary : ∀ i ∈ J, i.div = false → P (single i i 2))
    (outer : ∀ ⦃c x⦄, GoodRowIn J c x → P (outer x)) : P W := by
  have step {A} (h : GoodWidthIn J A) (n : 0 ≤ A) : P A :=
    h.psd_induction n zero (fun _ _ a _ p b _ => add a p b) ordinary outer
  obtain ⟨A, B, h, hp, g, gp, rfl⟩ := hw.diff_nonneg
  rw [sub_eq_add_neg]
  exact add h (step h hp) g.neg (neg g (step g gp))

lemma RealWidthIn.induction (hw : RealWidthIn J W) {P : Width → Prop}
    (zero : P 0)
    (add : ∀ ⦃A B⦄, RealWidthIn J A → P A → RealWidthIn J B → P B → P (A+B))
    (neg : ∀ ⦃A⦄, RealWidthIn J A → P A → P (-A))
    (ordinary : ∀ i ∈ J, i.div = false → ∀ r : ℝ, 0 ≤ r → P (r • i.sq))
    (outer : ∀ ⦃c x⦄, RealRowIn J c x → P (outer x)) : P W := by
  have step {A} (h : RealWidthIn J A) (n : 0 ≤ A) : P A :=
    h.psd_induction n zero (fun _ _ a _ p b _ => add a p b) ordinary outer
  obtain ⟨A, B, h, hp, g, gp, rfl⟩ := hw.diff_nonneg
  rw [sub_eq_add_neg]
  exact add h (step h hp) g.neg (neg g (step g gp))

lemma RatBlock.exists_pd_multiple (hw : RatBlock W) (hp : W.PD J) :
    ∃ m : ℕ, 0 < m ∧ ∃ d : ℕ, 0 < d ∧ ∃ (n : ℕ) (x : Fin n → MarkRow),
      (∀ k, (∃ c, AGRow false c (x k)) ∧ (x k).support ⊆ J ∧
        (RealMatrix W → ∀ i, (x k i).im = 0)) ∧
      m • W = 2 • (d • projW J + ∑ k, outer (x k)) := by
  obtain ⟨l, hl, h⟩ := dominate hp In.proj (show (projW J).PD J from .proj).star_eq
  obtain ⟨d, hd, n, x, hx, e⟩ := ((hw.nsmul l).sub .proj).exists_multiple
    ((hp.1.smul l).sub .proj) (sub_nonneg.mpr h)
  refine ⟨2 * (d*l), by positivity, d, hd, n, x, fun k =>
    ⟨(hx k).1, (hx k).2.1, fun hr => (hx k).2.2 ((hr.nsmul _).sub .proj)⟩, ?_⟩
  rw [← e, smul_sub, add_sub_cancel, mul_smul, mul_smul]

end OAI.NumberTheory.BSD
