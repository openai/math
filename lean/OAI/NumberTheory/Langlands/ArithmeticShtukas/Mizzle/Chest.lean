module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Rich.Deal
public import OAI.NumberTheory.Langlands.AssemblyDefs
public import OAI.NumberTheory.Langlands.AcToCategory
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Assembly riches
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications CategoryTheory
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
 {M : Type*} [GeneralizedBooleanAlgebra M]
 {s : C} {t : M → C} {b : ∀ m, M → Mor s (t m)}

lemma assembly_rich {P : M → Prop} {K : M → Sb s}
    (h : ∀ m, P m → ∃ μ, Assembly m K μ (b m) ∧ ∀ d ≤ m, ¬ P d → ∀ c ≤ d, μ c ≤ 0) :
    Rich P s t b where
  add {m} pm := (h m pm).choose_spec.1.add
  cut {m} pm c := by rw [inf_comm]; exact (h m pm).choose_spec.1.supp c
  null {m} pm d l n c l2 := by
    obtain ⟨_,r,cost⟩ := h m pm
    exact (len_faithful C).rk_eq_zero.mp
      (((r.beta_le c).trans (cost d l n _ (inf_le_right.trans l2))).antisymm
        ((len C).rk_nonneg _))
  epi pm _ _ _ w := (h _ pm).choose_spec.1.ext w
  send {m n} pm pn := by
    have g := (h m pm).choose_spec.1
    have f := (h n pn).choose_spec.1
    have call := g.extend (f.cut f.anti m m inf_le_right)
    exact ⟨_, fun c => (call c).trans (congrArg _ (inf_comm m c))⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
