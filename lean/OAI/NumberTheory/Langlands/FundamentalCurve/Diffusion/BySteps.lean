module

public import Mathlib.Topology.UnitInterval

/-!
# Chaining local relations
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open Set Filter Topology
open scoped unitInterval

theorem by_steps (R : I → I → Prop)
    (refl : ∀ a, R a a)
    (trans : ∀ a b c, R a b → R b c → R a c)
    (step : ∀ r, ∀ᶠ p : I × I in 𝓝 (r,r), p.1 < p.2 → R p.1 p.2) :
    R 0 1 := by
  have nb (r : I) : ∃ U, IsOpen U ∧ r ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, a ≤ b → R a b := by
    obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (step r)
    refine ⟨interior (U ∩ V),isOpen_interior,mem_interior_iff_mem_nhds.mpr
      (inter_mem hU hV),fun a ha b hb e => ?_⟩
    rcases e.eq_or_lt with rfl|l
    · exact refl _
    · exact h (show (a,b) ∈ _ from ⟨(interior_subset ha).1,(interior_subset hb).2⟩) l
  choose U op mem sub using nb
  obtain ⟨t,z,m,⟨n,en⟩,st⟩ := exists_monotone_Icc_subset_open_cover_unitInterval op
    (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  suffices ∀ i, R 0 (t i) by rw [← en n le_rfl]; exact this n
  intro i
  induction i with
  | zero => rw [z]; exact refl 0
  | succ i ih =>
    obtain ⟨r,h⟩ := st i
    have l := m (Nat.le_succ i)
    exact trans _ _ _ ih (sub r _ (h ⟨le_rfl,l⟩) _ (h ⟨l,le_rfl⟩) l)

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
