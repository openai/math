module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Periods
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Algebraic independence for higher elliptic values
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Common BSDSpec

/-- Joint algebraic independence over the explicit period field
(see also the stronger statement with two coordinates per index). -/
theorem values_independent {b : ℕ} (hb : 2 ≤ b)
    {ι : Type*} (E : ι → EC ℚ) (m : ι → ℕ) (hm : ∀ i, b ≤ m i)
    (hd : Pairwise fun i j => m i = m j → ¬ (E i).toGS.Isogenous (E j).toGS) :
    AlgebraicIndependent (Periods.field b) (fun i => (E i).L (m i)) := by
  exact ai_mono (joint_values hb E m hm hd) (periodField_le hb)

theorem value_eq_iff (E F : EC ℚ) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    E.L m = F.L n ↔ m = n ∧ E.toGS.Isogenous F.toGS := by
  constructor
  · intro he
    by_contra h
    have ai := values_independent le_rfl
      (fun i : Bool => if i then E else F) (fun i => if i then m else n)
      (by rintro (_|_); exact hn; exact hm)
      (by
        rintro (_|_) (_|_) hd heq his
        · exact hd rfl
        · exact h ⟨heq.symm, his.symm⟩
        · exact h ⟨heq, his⟩
        · exact hd rfl)
    have : true = false := ai.injective he
    contradiction
  · rintro ⟨rfl,h⟩
    rw [AV.L,AV.L,h.euler_eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
