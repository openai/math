module

public import OAI.NumberTheory.Langlands.AG.StalkDefs
public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import OAI.NumberTheory.Langlands.AG.Cy.Cycles
public import Mathlib.RingTheory.Length

/-!
# Stalk lengths and cycles
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X : Space k}

/-- Length of stalk module. -/
def stalkLength (M : QC X) (x : X.Pt) : ℕ∞ :=
  Module.length (stalk x) (M.obj (stalkPoint x))

/-- Length, as rational. -/
def qLength (M : QC X) (x : X.Pt) : ℚ :=
  (M.stalkLength x).toNat

lemma qLength_nonneg (M : QC X) (x : X.Pt) : 0 ≤ M.qLength x :=
  Nat.cast_nonneg _

/-- Coefficients of the top cycle in dimension i. -/
def coeff (M : QC X) (i : ℤ) (x : X.Pt) : ℚ :=
  if iDim x = i then M.qLength x else 0

open Classical in
/-- Cycle in dimension i, for a coherent module supported in dimension ≤ i. -/
def cycle (M : QC X) (i : ℤ) : Cy X :=
  if h : (Function.support (M.coeff i)).Finite then Finsupp.ofSupportFinite _ h else 0

lemma cycle_apply_of_finite {M : QC X} {i : ℤ} (h : (Function.support (M.coeff i)).Finite)
    (x : X.Pt) : M.cycle i x = M.coeff i x := by
  rw [cycle, dite_eq_left h]
  rfl

lemma cycle_nonneg (M : QC X) (i : ℤ) : 0 ≤ M.cycle i := by
  unfold cycle
  split
  · intro x
    change 0 ≤ M.coeff i x
    unfold coeff
    split
    · exact qLength_nonneg ..
    · exact le_rfl
  · exact le_rfl

lemma cycle_graded (M : QC X) (i : ℤ) : M.cycle i ∈ Cy.graded X i := by
  unfold cycle
  split
  · refine Cy.mem_graded.mpr fun x hx => ?_
    have : M.coeff i x ≠ 0 := Finsupp.mem_support_iff.mp hx
    unfold coeff at this
    split at this
    · assumption
    · contradiction
  · exact (Cy.graded X i).zero_mem

end QC
end OAI.NumberTheory.Langlands.AG
