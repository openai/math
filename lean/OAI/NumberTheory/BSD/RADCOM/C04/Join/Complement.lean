module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.Order.ModularLattice

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter

section
variable {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L] {x y : L}

/-- If `x` is complemented, then it is complemented relative to any larger cut. -/
theorem relative_compl (hx : IsComplemented x) (hle : x ≤ y) :
    ∃ z, Disjoint x z ∧ x ⊔ z = y := by
  obtain ⟨z, hz⟩ := hx
  exact ⟨z ⊓ y, hz.disjoint.mono_right inf_le_left, by
    rw [← sup_inf_assoc_of_le z hle, hz.sup_eq_top, top_inf_eq]⟩

theorem complemented_of_disjoint_of_sup (hd : Disjoint x y)
    (hs : IsComplemented (x ⊔ y)) : IsComplemented x := by
  obtain ⟨z, hz⟩ := hs
  exact ⟨_, hd.isCompl_sup_right_of_isCompl_sup_left hz⟩

/-- If `x ⊔ y` and `x ⊓ y` are complemented, so is `x`. -/
theorem complemented_of_sup_inf (hs : IsComplemented (x ⊔ y))
    (hi : IsComplemented (x ⊓ y)) : IsComplemented x := by
  obtain ⟨z, hd, h⟩ := relative_compl hi inf_le_right
  have hzy : z ≤ y := le_sup_right.trans h.le
  refine complemented_of_disjoint_of_sup (y := z) (fun _ h₁ h₂ =>
    hd (le_inf h₁ (h₂.trans hzy)) h₂) ?_
  rwa [show x ⊔ z = x ⊔ y by rw [← h, ← sup_assoc, sup_inf_self]]

theorem shrink_complement {z : L} (hz : IsCompl x z)
    (hle : x ≤ y) (hy : IsComplemented y) :
    ∃ z', IsCompl y z' ∧ z' ≤ z := by
  have hyz : IsComplemented (y ⊓ z) := by
    refine complemented_of_disjoint_of_sup
      (hz.disjoint.mono_right inf_le_right).symm ?_
    rwa [sup_comm, inf_comm, ← sup_inf_assoc_of_le z hle, hz.sup_eq_top, top_inf_eq]
  obtain ⟨t, ht⟩ := hyz
  exact ⟨_, (hz.codisjoint.mono_left hle).isCompl_inf_right_of_isCompl_inf_left ht,
    inf_le_left⟩

end

variable {L : Type*} [RankLat L]

/-- Complementation passes to countable increasing suprema of cuts in a rank lattice. -/
theorem complemented_iSup_nat {x : ℕ → L} (hm : Monotone x)
    (hx : ∀ n, IsComplemented (x n)) : IsComplemented (⨆ n, x n) := by
  let C n := {z // IsCompl (x n) z}
  have step (n) (z : C n) : ∃ z' : C (n + 1), z'.val ≤ z.val := by
    obtain ⟨_, h, e⟩ := shrink_complement z.2 (hm (Nat.le_succ n)) (hx _)
    exact ⟨⟨_, h⟩, e⟩
  choose t ht using step
  obtain ⟨y₀, hy₀⟩ := hx 0
  let y : (n : ℕ) → C n := Nat.rec ⟨y₀, hy₀⟩ t
  have ya : Antitone (fun n => (y n).val) :=
    antitone_nat_of_succ_le fun n => ht n (y n)
  have xl := tendsto_atTop_iSup hm
  have yl := tendsto_atTop_iInf ya
  refine ⟨⨅ n, (y n).val, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (xl.inf_nhds yl) tendsto_const_nhds
      (Eventually.of_forall fun n => (y n).2.inf_eq_bot)
  · exact tendsto_nhds_unique_of_eventuallyEq (xl.sup_nhds yl) tendsto_const_nhds
      (Eventually.of_forall fun n => (y n).2.sup_eq_top)

end OAI.NumberTheory.BSD.RADCOM
