module

import OAI.NumberTheory.Langlands.Degree.HN
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Credit
public import OAI.NumberTheory.Langlands.Degree.Perturb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Focal
public import OAI.NumberTheory.Langlands.Degree.Capacity

/-!
# Market for customized charges

A fee paid on credit leaves a supermodular degree, hence also induces
a degree on a quotient. The latter can be used for perturbation
accounting at much lower cost.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Sample

variable {R : Arith} {P : PrimePlaces R} {G : Type} [MeasurableSpace G] (s : Sample P G)

/-- The quotient is where we do the accounting. -/
structure Market (A B : R.Bundle) where
  p : Mor A.gen B.gen
  sound : s.Sound
  epic : p.Epic
  rational : A.Rational p.ker
  d_pull (X : B.Cut) : A.d (p.pull X) = A.d p.ker + B.d X

variable {s} {A B : R.Bundle}

namespace Market

/-- An admissible fee: covered by some credit and free on kernel of market map. -/
def Admits (M : s.Market A B) (F : A.Cut → ℝ) : Prop :=
  F M.p.ker = 0 ∧ ∃ W, s.Credit A W F

variable (M : s.Market A B)

lemma gap_pull (X Y : B.Cut) : gap (M.p.pull X) (M.p.pull Y) = gap X Y :=
  (M.p.gap_pull ..).antisymm (by
    simpa [M.epic.push_pull] using M.p.gap_push (M.p.pull X) (M.p.pull Y))

lemma dist_pull (X Y : B.Cut) : dist (M.p.pull X) (M.p.pull Y) = dist X Y :=
  congrArg₂ (· + ·) (M.gap_pull X Y) (M.gap_pull Y X)

lemma ker_le_pull (X : B.Cut) : M.p.ker ≤ M.p.pull X :=
  M.p.pull_bot.symm.trans_le (M.p.pull_mono bot_le)

lemma rk_pull (X : B.Cut) : rk (M.p.pull X) = rk M.p.ker + rk X := by
  have h := M.gap_pull X ⊥
  rw [gap, M.p.pull_bot, inf_eq_right.mpr (M.ker_le_pull X), gap, inf_bot_eq, Sb.rk_bot,
    sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h

variable {M} {F : A.Cut → ℝ}

namespace Admits

lemma mono (h : M.Admits F) : Monotone F :=
  let ⟨_,hc⟩ := h.2
  hc.mono

variable [Arith.EvalRank] [Arith.Excess R] [Arith.Coherent R]

/-- Solvent degree induced on the quotient. -/
def degree (h : M.Admits F) : Degree B.Cut where
  toFun X := B.degree X + ↑(-F (M.p.pull X))
  bot := by rw [Degree.bot, Mor.pull_bot, h.1]; simp
  top_ne_bot := by simp
  bounded := by
    obtain ⟨_,hc⟩ := h.2
    obtain ⟨c,hc'⟩ := B.degree.bounded
    refine ⟨c,fun X => (add_le_of_nonpos_right ?_).trans (hc' _)⟩
    exact EReal.coe_nonpos.mpr (neg_nonpos.mpr (hc.nonneg _))
  usc := by
    obtain ⟨_,hc⟩ := h.2
    have hf : Continuous (fun X => (↑(-F (M.p.pull X)) : EReal)) :=
      continuous_coe_real_ereal.comp (hc.continuous.comp M.p.continuous_pull).neg
    exact B.degree.usc.add' hf.upperSemicontinuous fun X =>
      EReal.continuousAt_add (.inr (by simp)) (.inr (by simp))
  supermod := by
    obtain ⟨_,hc⟩ := h.2
    intro X Y
    have hh := hc.supermod M.sound (M.p.pull X) (M.p.pull Y)
    rw [← M.epic.pull_sup, ← M.p.pull_inf] at hh
    simp only [M.d_pull, add_assoc (A.d M.p.ker) (B.d _)] at hh
    rw [add_add_add_comm, add_add_add_comm (A.d M.p.ker) (B.d (X ⊔ Y) + _),
      ← M.rational.valD_eq, ← EReal.coe_add,
      (EReal.addLECancellable_coe _).add_le_add_iff_left] at hh
    exact hh

variable (h : M.Admits F)

lemma degree_apply (X : B.Cut) : h.degree X = B.d X + ↑(-F (M.p.pull X)) := rfl

lemma pull_rat {X : B.Cut} (hx : h.degree X ≠ ⊥) : A.Rational (M.p.pull X) := by
  by_contra hn
  have he := Arith.Bundle.d_eq_bot.mpr hn
  rw [M.d_pull, ← M.rational.valD_eq] at he
  rw [degree_apply] at hx
  simp at he
  simp [he] at hx

/-- Choose the discount tests on the original bundle, to control perturbation
of quotient degree. Can omit impact if discount is for a charge at kernel
itself. -/
lemma tests (D : Degree B.Cut) {ε b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) :
    ∃ S : Finset A.Cut, (∀ x ∈ S, A.Rational x) ∧
      ∀ {W Y f}, s.Billed A W b Y f → (∀ x ∈ S, rebate A b Y f x ≤ ε/2) →
      ∀ E : Degree B.Cut,
      (∀ x, E x = (h.degree + D) x + ↑(rebate A b Y f (M.p.pull x))) →
      ∀ {v}, (b^2 ≤ v ∨ (0 ≤ v ∧ Y = M.p.ker)) →
      (h.degree + D).PerturbBound E ε v := by
  classical
  obtain ⟨S,hS,hw⟩ := (h.degree + D).exists_perturb_tests _
    (h.degree + D).hn.ge_antitone (h.degree + D).net_hn_ge hε hb
  refine ⟨S.image M.p.pull, ?_, ?_⟩
  · intro x hx
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hx
    apply h.pull_rat
    exact fun he => hS X hX (by simp [he])
  intro W Y f hf hs E he v hv
  rcases hv with hv|⟨hv,rfl⟩
  · refine (hw E _ he ?_ ?_).bound.mono le_rfl hv
    · intro X Z
      have hle := hf.rebate_sub_le (M.p.pull X) (M.p.pull Z)
      rw [M.dist_pull] at hle
      exact sub_le_iff_le_add'.mp hle
    · intro X hX
      rw [abs_of_nonneg (hf.rebate_nonneg _)]
      exact hs _ (Finset.mem_image_of_mem _ hX)
  · rw [show E = h.degree + D from Degree.ext (fun X => by
      rw [he, rebate, hf.eq _ (M.ker_le_pull _), sub_self, EReal.coe_zero, add_zero])]
    exact (Degree.PerturbBound.refl _).mono hε.le hv

/-- Cashing out on quotient. A rational witness already exhibits a lower
bound on reward of its image in quotient, provided capacity vanishes on
the kernel. -/
lemma cash {Y : A.Cut} (hy : A.Rational Y) {t : ℝ} (ht : A.degree.capacity M.p.ker t = 0) :
    (↑(A.valD Y - F Y + t*rk Y) : EReal) ≤ h.degree.reward t (M.p.push Y) := by
  have hk := M.rational
  have hi := hy.inf hk
  have hs := hy.sup hk
  have hcap : A.valD (Y ⊓ M.p.ker) + t*rk (Y ⊓ M.p.ker) ≤ 0 := by
    rw [← ht, ← EReal.coe_le_coe_iff, EReal.coe_add, hi.valD_eq]
    exact A.degree.reward_le_capacity _ inf_le_right
  obtain ⟨_,hc⟩ := h.2
  have he := hc.supermod M.sound Y M.p.ker
  rw [h.1, ← hy.valD_eq, ← hk.valD_eq, ← hs.valD_eq, ← hi.valD_eq] at he
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at he
  have hr := congrArg (t * ·) (rk_sup_add_rk_inf Y M.p.ker)
  rw [← M.p.pull_push, M.rk_pull] at hr
  rw [Degree.reward, degree_apply,
    ← (EReal.addLECancellable_coe (A.valD M.p.ker)).add_le_add_iff_left,
    ← add_assoc _ _ (↑(t * _) : EReal), ← add_assoc _ (B.d _),
    hk.valD_eq, ← M.d_pull, M.p.pull_push, ← hs.valD_eq, ← hk.valD_eq]
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith only [he,hcap,hr,hc.nonneg (Y ⊓ M.p.ker)]

end Admits
end Market
end Sample
end OAI.NumberTheory.Langlands.ArithmeticIntersections
