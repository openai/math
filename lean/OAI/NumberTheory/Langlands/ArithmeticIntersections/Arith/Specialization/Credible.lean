module

public import OAI.Combinatorics.Langlands.Bump
public import OAI.NumberTheory.Langlands.PrismRead
import OAI.NumberTheory.Langlands.Prism.LossDiamond

/-!
# Credible charges

An angle inequality. Under this, the corrected addition loss is
monotone up to individual charges; and superadditive when like
coordinates have zero excess interaction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open Combinatorics.Langlands Langlands

variable {R : Arith} [R.Coherent] {v : R.Place}
    (s : Specialization v) (len : R.C → ℝ) (A : R.Bundle)
    {ι : Type*} [Fintype ι]

/-- Charge zero at bottom and pairwise gains covered by pair excess,
in a prism model. -/
def Credible (j : A.Cut → ℝ) : Prop :=
  j ⊥ = 0 ∧ ∃ (Z : Type) (_ : Lattice Z) (_ : Ranked Z) (_ : BT Z)
    (_ : RankCC Z) (o : Z) (P : Prism A.Cut o),
    s.PrismModel len A P ∧ ∀ u v, P.Acute u v →
      j u + j v - j (u ⊔ v) - j (u ⊓ v) ≤ P.excess u v

/-- Loss plus charge of total; when individual charges are zero this is
the rebased loss. -/
def credit (j : A.Cut → ℝ) (x : ι → A.Cut) :=
  s.lossAt len A x + j (⨆ i, x i)

variable {s len A} {j : A.Cut → ℝ} {x y : ι → A.Cut}

lemma Credible.bump (h : s.Credible len A j)
    (hy : s.ProperLoss len A y) {i} (hb : Bump i x y) :
    j (y i) - j (x i) ≤ s.credit len A j y - s.credit len A j x := by
  obtain ⟨_,_,_,_,_,_,_,P,m,g⟩ := h
  rw [m.proper] at hy
  have hg := g _ _ (hy.acute_bump hb)
  rw [hb.join, hy.indep.meet_single hb.le, ← hy.loss_bump hb] at hg
  rw [credit,credit,m.loss,m.loss]
  linarith only [hg]

lemma Credible.mono (h : s.Credible len A j)
    (hy : s.ProperLoss len A y) (hle : x ≤ y)
    (hh : ∀ i, j (x i) ≤ j (y i)) :
    s.credit len A j x ≤ s.credit len A j y := by
  refine Bump.walk hle (fun z => s.credit len A j x ≤ s.credit len A j z) le_rfl ?_
  intro i a b _ hb hc ha hb' _ ih
  have hp : s.ProperLoss len A b := by
    obtain ⟨_,_,_,_,_,_,_,_,m,_⟩ := h
    exact (m.proper b).mpr (((m.proper _).mp hy).mono (hb.right hle))
  exact ih.trans (sub_nonneg.mp ((sub_nonneg.mpr (by rw [ha,hb']; exact hh i)).trans (h.bump hp hc)))

lemma Credible.uncross (h : s.Credible len A j)
    (hp : s.ProperLoss len A (x ⊔ y))
    (hi : ∀ i, s.NoOverlap len A (x i) (y i)) :
    s.credit len A j x + s.credit len A j y ≤
      s.credit len A j (x ⊔ y) + s.credit len A j (x ⊓ y) := by
  obtain ⟨_,_,_,_,_,_,_,P,m,g⟩ := h
  rw [m.proper] at hp
  have hz i d := (m.noOverlap ..).mp (hi i) d
  obtain ⟨ha,he⟩ := hp.loss_uncross (fun i => Prism.acute_of_bound fun d => (hz i d).le)
  have hg := g _ _ ha
  have hv : ∑ i, P.excess (x i) (y i) = 0 := by simp [Prism.excess,hz]
  simp only [credit,m.loss,Pi.sup_apply,Pi.inf_apply,iSup_sup_eq]
  rw [← hp.indep.meet le_sup_left le_sup_right]
  linarith only [he,hv,hg]
lemma Credible.credit_bot (h : s.Credible len A j) :
    s.credit len A j (⊥ : ι → A.Cut) = 0 := by
  obtain ⟨hb,_,_,_,_,_,_,_,m,_⟩ := h
  simp [credit,m.loss,hb]

/-- Two pieces with trivial specialized intersection. -/
structure Separate (s : Specialization v) (len : R.C → ℝ) (A : R.Bundle)
    (u v : A.Cut) : Prop where
  inf_bot : u ⊓ v = ⊥
  no_overlap : s.NoOverlap len A u v

lemma Separate.mono (hp : s.Prismatic len) {u v a b : A.Cut}
    (h : s.Separate len A a b) (hu : u ≤ a) (hv : v ≤ b) :
    s.Separate len A u v := by
  have e : u ⊓ v = ⊥ := le_bot_iff.mp ((inf_le_inf hu hv).trans_eq h.inf_bot)
  obtain ⟨_,_,_,_,_,_,P,m⟩ := hp A
  refine ⟨e,(m.noOverlap ..).mpr fun d => ?_⟩
  apply le_antisymm _ (P.overlap_nonneg ..)
  rw [← (m.noOverlap ..).mp h.no_overlap d, Prism.overlap, Prism.overlap, e, h.inf_bot]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (rk_mono (inf_le_inf (P.rect_mono d hu) (P.rect_mono d hv))) _) d.prop.le

lemma Credible.sup (h : s.Credible len A j) (hp : s.ProperLoss len A (x ⊔ y))
    (hi : ∀ i, s.Separate len A (x i) (y i)) :
    s.credit len A j x + s.credit len A j y ≤ s.credit len A j (x ⊔ y) := by
  refine (h.uncross hp (fun i => (hi i).no_overlap)).trans ?_
  rw [show x ⊓ y = ⊥ from funext fun i => (hi i).inf_bot,h.credit_bot,add_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
