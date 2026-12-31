module

public import OAI.NumberTheory.Langlands.AG.TopAPI
public import OAI.NumberTheory.Langlands.AG.EulerAt

/-! # Positivity for localized Euler classes of lines on charted spaces -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

section Euler
variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChartChow k]

/-- Coefficient normalization on perfect-QP schemes. -/
class ChartNormalization : Prop where
  coeff_class {X : Space k} (hx : PerfectQP X) {n : ℤ} (hd : DimLE X n)
    (x : X.Pt) (h : HasDim x n) {z : Cy X} (hz : z ∈ Cy.graded X n) :
      topCoeff X x (Cy.classMap X z) = z x

alias topCoeff_class := ChartNormalization.coeff_class

variable [Orientation k]

class ECyEulerAPI : Prop where
  effective {X Y : Space k} (hx : Charted X) (hy : Charted Y) {n : ℤ}
    (dx : DimLE X (n+1)) (dy : DimLE Y n)
    {f : Y ⟶ X} (hf : ClosedImm f) {E : QC X} (he : E.HasRank 1)
    (s : E.Sec) (hs : s.zeroSet ⊆ Set.range (ptMap f))
    {z : ECy X (n+1)} (hz : z.Effective) :
    (ECy.cap (eulerAt s f) n z).Effective

alias ECy.Effective.cap_eulerAt := ECyEulerAPI.effective

end Euler

variable {k : Type} [Field k]

section Dim

lemma HasDim.iDim_eq {X : Space k} {x : X.Pt} {n : ℤ} (h : HasDim x n) : iDim x = n := by
  lift n to ℕ using h.nonneg
  exact iDim_of_dimCl ((hasDim_natCast ..).mp h)

lemma DimLE.iDim_le {X : Space k} {n : ℤ} (h : DimLE X n) (x : X.Pt) : iDim x ≤ n := by
  have l := (dimCl_le_dim x).trans h
  cases n with
  | ofNat n =>
    exact Int.ofNat_le.mpr <| by
      simpa using ENat.toNat_le_toNat
        (show dimCl x ≤ (n : ℕ∞) from WithBot.coe_le_coe.mp l) (by simp)
  | negSucc =>
    exact (WithBot.coe_ne_bot (le_bot_iff.mp l)).elim

lemma DimLE.hasDim_iff {X : Space k} {n : ℤ} (h : DimLE X n) (x : X.Pt) (m : ℤ) :
    HasDim x m ↔ iDim x = m := by
  refine ⟨HasDim.iDim_eq, ?_⟩
  rintro rfl
  apply (hasDim_natCast ..).mpr
  have b : dimBound n < ⊤ := by
    cases n <;> simp [dimBound]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  exact (ENat.natCast_toNat (dimCl_ne_top_of_dim (ne_top_of_le_ne_top b.ne h) x)).symm

end Dim

end OAI.NumberTheory.Langlands.AG
