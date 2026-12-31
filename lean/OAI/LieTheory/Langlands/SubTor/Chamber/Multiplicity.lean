module

public import OAI.LieTheory.Langlands.SubTor.Chamber.Character
import OAI.NumberTheory.Langlands.UOpsInduction
import OAI.NumberTheory.Langlands.URep.Class.Terms

/-!
# Multiplicity formulas
-/

@[expose] public noncomputable section

namespace OAI.LieTheory.Langlands.SubTor.Chamber

open NumberTheory.Langlands

open AddMonoidAlgebra Classical Function _root_.MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
open Complex (I)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {T : SubTor G} (C : T.Chamber)


variable [IsCompactLie G] [ConnectedSpace G] [RootTheory.{u}] (hT : T.IsMax)
include hT

open URep.Class

lemma coeff_denChar_highest (x : URep.Class G) (σ : UDual G) :
    (C.denChar x).coeff (C.highest σ + C.rho) = x.mult σ := by
  induction x using URep.Class.induction with
  | zero => simp [denChar]
  | step τ x ih =>
    have e : C.denChar (τ.val + x) = C.denChar τ.val + C.denChar x := by
      simp [denChar, mul_add]
    rw [e, coeff_add, Finsupp.add_apply, ih,
      C.coeff_denChar_dominant hT τ (C.weyl_character hT σ).2.1.dominant,
      mult_add, mult_val]
    simp [(C.injective_highest hT).eq_iff]

lemma multiplicity_le_count (x : URep.Class G) (σ : UDual G) :
    x.mult σ ≤ (T.weights x).count (C.highest σ) := by
  induction x using URep.Class.induction with
  | zero => simp
  | step τ x ih =>
    rw [mult_add, T.weights_add, Multiset.count_add, mult_val]
    refine add_le_add ?_ ih
    split
    · subst τ
      exact (C.weyl_character hT σ).1.1.ge
    · exact Nat.zero_le _

lemma count_of_maximal (x : URep.Class G) (σ : UDual G)
    (h : ∀ n ∈ T.weights x, C.RootLE (C.highest σ) n → C.highest σ = n) :
    x.mult σ = (T.weights x).count (C.highest σ) := by
  apply Int.ofNat_inj.mp
  rw [← C.coeff_denChar_highest hT]
  exact C.coeff_denominator_mul_formalChar_of_maximal _ _ h

end OAI.LieTheory.Langlands.SubTor.Chamber
