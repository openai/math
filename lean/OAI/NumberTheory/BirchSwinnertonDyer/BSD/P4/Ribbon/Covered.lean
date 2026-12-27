module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PadApi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open P2

variable (X : Ribbon)

/-- Spoke allowances, with specified upper bounds. -/
def Funds (δ σ : ℝ → ℝ) : Prop :=
  ∀ i ∈ X.leaves, ∃ a b, Allowance (-(X.star.spoke i).seam) a b ∧ a ≤ δ i ∧ b ≤ σ i

/-- Leaf widths enough to cover (after subtracting the spoke) with these
bounds on root allowance. -/
abbrev Covered (σ : ℝ → ℝ) : Prop :=
  X.Funds (fun i => X.width i - (X.star.spoke i).mass) σ

/-- Add to the leaf budgets. -/
def inflated (δ : ℝ → ℝ) (i : ℝ) : ℝ :=
  if i ∈ X.leaves then X.width i + δ i else X.width i

variable {δ : ℝ → ℝ} {i : ℝ}

lemma inflated_leaf (hi : i ∈ X.leaves) : X.inflated δ i = X.width i + δ i :=
  ite_eq_left hi

lemma inflated_off (hi : i ∉ X.leaves) : X.inflated δ i = X.width i :=
  ite_eq_right hi

@[simp] lemma inflated_root : X.inflated δ X.star.root = X.width X.star.root :=
  X.inflated_off (by simp [leaves])


lemma inflated_outside (i : ℝ) (hi : i ∉ X.star.face) :
    X.inflated δ i = X.width i :=
  X.inflated_off (fun h => hi (X.mem_leaves.mp h).1)

variable {X} {σ : ℝ → ℝ} {C : Context}

lemma Valid.inflate (hx : X.Valid C) (δ) (v) :
    (X.reset v (X.inflated δ)).Valid C :=
  hx.reset v _ X.inflated_outside

lemma Funds.left (h : X.Funds δ σ) (hi : i ∈ X.leaves) : 0 ≤ δ i := by
  obtain ⟨_,_,a,l,-⟩ := h i hi
  exact a.nonneg_left.trans l

lemma Funds.right (h : X.Funds δ σ) (hi : i ∈ X.leaves) : 0 ≤ σ i := by
  obtain ⟨_,_,a,-,l⟩ := h i hi
  exact a.nonneg_right.trans l

lemma Funds.sum_nonneg (h : X.Funds δ σ) : 0 ≤ ∑ i ∈ X.leaves, σ i :=
  Finset.sum_nonneg (fun _ => h.right)

lemma Covered.width (h : X.Covered σ) (hi : i ∈ X.leaves) : 0 ≤ X.width i :=
  (Spoke.mass_nonneg _).trans (sub_nonneg.mp (h.left hi))

lemma Covered.keep (h : X.Covered σ) (hx : X.Valid C) (s) :
    (X.keep s).Valid C :=
  hx.keep_of _ (fun _ hi _ => h.width hi)

lemma Funds.le_inflated (h : X.Funds δ σ) : X.width ≤ X.inflated δ := by
  intro i
  unfold inflated
  split
  · exact le_add_of_nonneg_right (h.left ‹_›)
  exact le_refl _


lemma Funds.inflate (h : X.Funds δ σ) (hc : X.Critical) (v) :
    (X.reset v (X.inflated δ)).Covered σ := by
  intro i hi
  simp only [width_reset, star_reset, inflated_leaf X hi, hc i hi, add_sub_cancel_left]
  exact h i hi

/-- Standard root bonus covers any fat leaf. -/
lemma Fat.covered (h : X.Fat) : X.Covered (fun i => (X.star.spoke i).bonus (X.width i)) :=
  fun i hi => Seam.credit_allowance _ _ (sub_pos.mpr (h i hi))

lemma Covered.high (h : X.Covered σ) {a}
    (e : X.ceil C + ∑ i ∈ X.leaves, σ i ≤ Wide.deg a) :
    (X.wide C).High a :=
  (le_add_of_nonneg_right h.sum_nonneg).trans e

lemma Covered.keep_high (h : X.Covered σ) (s) {a}
    (e : X.ceil C + ∑ i ∈ X.leaves, σ i ≤ Wide.deg a) :
    ((X.keep s).wide C).High a :=
  (X.ceil_keep_le ..).trans (h.high e)

open _root_.CategoryTheory CategoryTheory

/-- Qualitative consequence of simultaneous activation (all corners wide). -/
def CoveredLaw (C : Context) : Prop :=
  ∀ {X : Ribbon}, X.Valid C → ∀ {σ}, X.Covered σ → ∀ {a},
    X.ceil C + ∑ i ∈ X.leaves, σ i ≤ Wide.deg a →
    ∃ (i : (X.wide C).E a ⟶ ((X.keep ∅).wide C).E a)
      (p : ((X.keep ∅).wide C).E a ⟶ (X.wide C).E a), i ≫ p = 𝟙 _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
