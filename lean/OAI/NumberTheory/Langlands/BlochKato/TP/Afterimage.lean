module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree

/-!
# Afterimage (H¹ price) for integral cuts

Two-sided inequality for join of cuts and a reversal lemma.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections Arith

variable {R : Arith} {X : R.C} (w : ℝ) (A B : Sb X)

/-- H¹ price — shortfall of Euler from capacity. -/
def afterimage (w : ℝ) (A : Sb X) : ℝ :=
  R.capacity w A.obj - R.chi w A.obj

namespace afterimage

lemma capacity_le {c : ℝ} (h : ∀ a ≤ A, R.chi w a.obj ≤ c) :
    R.capacity w A.obj ≤ c := by
  refine R.capacity_le fun s ↦ ?_
  rw [← R.chi_push_of_monic w A.incl_monic s]
  exact h _ (A.objSub s).property

variable [R.Coherent]

lemma le_capacity {a} (ha : a ≤ A) : R.chi w a.obj ≤ R.capacity w A.obj :=
  R.monic_le_capacity w (Sb.ofLE_monic ha)

lemma nonneg : 0 ≤ afterimage w A := sub_nonneg.mpr (R.chi_le_capacity ..)

lemma antitone (A : Sb X) : Antitone (afterimage · A) := by
  intro u v h
  unfold afterimage
  linarith only [R.chi_sub_chi v u A.obj, R.capacity_sub_le A.obj h]

lemma capacity_supermod :
    R.capacity w A.obj + R.capacity w B.obj ≤
      R.capacity w (A ⊔ B).obj + R.capacity w (A ⊓ B).obj := by
  rw [← le_sub_iff_add_le]
  refine capacity_le _ _ fun a ha ↦ ?_
  rw [le_sub_comm]
  refine capacity_le _ _ fun b hb ↦ ?_
  rw [le_sub_iff_add_le', ← R.chi_sup_add_chi_inf]
  exact add_le_add (le_capacity _ _ (sup_le_sup ha hb)) (le_capacity _ _ (inf_le_inf ha hb))

lemma supermod :
    afterimage w A + afterimage w B ≤
      afterimage w (A ⊔ B) + afterimage w (A ⊓ B) := by
  unfold afterimage
  linarith only [capacity_supermod w A B, R.chi_sup_add_chi_inf w A B]

lemma sup_le : afterimage w (A ⊔ B) ≤ afterimage w A + afterimage w B := by
  unfold afterimage
  rw [sub_le_iff_le_add]
  refine capacity_le _ _ fun c hc ↦ ?_
  have s := R.chi_sup_add_chi_inf w (c ⊔ A) B
  rw [sup_assoc, sup_eq_right.mpr hc] at s
  linarith only [s, R.chi_sup_add_chi_inf w c A,
    le_capacity w A (inf_le_right (a := c)), le_capacity w B (inf_le_right (a := c ⊔ A))]

lemma capacity_sup_le :
    R.capacity w (A ⊔ B).obj + R.chi w (A ⊓ B).obj ≤
      R.capacity w A.obj + R.capacity w B.obj := by
  have h := sup_le w A B
  unfold afterimage at h
  linarith only [h, R.chi_sup_add_chi_inf w A B]

lemma reverse {A B : Sb X} (h : A ≤ B) (hr : R.rk A.obj = R.rk B.obj) :
    afterimage w B ≤ afterimage w A := by
  unfold afterimage
  rw [sub_le_iff_le_add]
  refine capacity_le _ _ fun c hc ↦ ?_
  have h₁ := _root_.sup_le hc h
  have he := le_antisymm (R.rk_mono h₁) (hr.ge.trans (R.rk_mono le_sup_right))
  have hd : R.chi w (c ⊔ A).obj ≤ R.chi w B.obj :=
    add_le_add (R.deg_le_of_le h₁ he) (by rw [he])
  linarith only [hd, R.chi_sup_add_chi_inf w c A, le_capacity w A (inf_le_right (a := c))]

lemma step {L : Sb X} (h : L ≤ A ⊔ B) (hr : R.rk L.obj = R.rk (A ⊔ B).obj) :
    afterimage w A ≤ afterimage w (A ⊓ B) + afterimage w L := by
  linarith only [reverse w h hr, supermod w A B, nonneg w B]

end afterimage

end OAI.NumberTheory.Langlands.BlochKato.TP
