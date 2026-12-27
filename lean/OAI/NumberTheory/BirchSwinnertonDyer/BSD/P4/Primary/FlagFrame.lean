module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults

/-!

# Flag-adapted resolution of the identity

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
open Module Common Hodge

variable (V : Primary) (p : Nat.Primes)

/-- Flag-adapted basis, tagged at its pole grade. -/
theorem flag_basis : ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℚ_[p] (V.dR p)),
    ∀ i : ι, ∃ m ≤ V.height, b i ∈ V.flag p m ∧
      (0 < m → V.Silent p (m-1) (b.coord i)) := by
  obtain ⟨b,w,h⟩ := DR.exists_adapted (K := base p) (V := (V.obj.localRep p).V)
    (Fintype.card_fin _).symm
  refine ⟨_,inferInstance,b,fun i => ⟨min (w i).toNat V.height,min_le_right .., ?_,?_⟩⟩
  · rcases le_total V.height (w i).toNat with le|le
    · rw [min_eq_right le,V.flag_height p le_rfl]
      trivial
    · rw [min_eq_left le]
      refine (h _ _).mpr fun j lt => ?_
      have n : i ≠ j := by rintro rfl; omega
      simp [n]
  · intro pos v hv
    exact (h _ v).mp hv i (by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
