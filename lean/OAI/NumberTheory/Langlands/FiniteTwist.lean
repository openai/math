module

import OAI.NumberTheory.Langlands.FRep.SimpleBase
public import OAI.NumberTheory.Langlands.ParamTwist
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.TimeBound
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.FRep.Fixed
import OAI.NumberTheory.Langlands.FRep.NoSmall
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Finite image up to twist on totally disconnected groups with time
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open HasTime

variable {G : Type*} [Group G] [TopologicalSpace G] [HasTime G] [IsTopologicalGroup G]

theorem HasTime.locallyCompactSpace : LocallyCompactSpace G :=
  (compact_time (-1) 1).locallyCompactSpace_of_mem_nhds_of_group
    (continuous_time.continuousAt (x := 1)
      (Icc_mem_nhds (by simp) (by simp)))

theorem HasTime.finiteIndex (S : Subgroup G) (hs : IsOpen (S : Set G))
    {g : G} (hg : g ∈ S) (hne : time g ≠ 0) : S.FiniteIndex := by
  have := QuotientGroup.discreteTopology hs
  have : Finite (G ⧸ S) := by
    refine Set.finite_univ_iff.mp
      (((compact_time 0 |time g|).image QuotientGroup.continuous_mk).finite_of_discrete.subset ?_)
    rintro ⟨x⟩ -
    obtain ⟨k, hk, n, rfl⟩ := cover g hne x
    exact ⟨k, hk, (QuotientGroup.mk_mul_of_mem k (S.zpow_mem hg n)).symm⟩
  exact ⟨Nat.card_pos.ne'⟩

namespace Param

variable [TotallyDisconnectedSpace G] {P : Param G}

theorem Simple.finiteIndex_ker (hs : P.Simple) {g : G} (hg : time g ≠ 0)
    (h : 1 ∈ P.roots g) : P.rep.ρ.ker.FiniteIndex := by
  have := HasTime.locallyCompactSpace (G := G)
  rw [← P.roots_rep, FRep.roots, FRep.charpoly,
    Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  let S : Subgroup G := {
    carrier := {x | P.rep.ρ x v = v}
    one_mem' := by simp
    mul_mem' := fun {x y} hx (hy : P.rep.ρ y v = v) =>
      show P.rep.ρ (x * y) v = v by rw [map_mul, Module.End.mul_apply, hy]; exact hx
    inv_mem' := fun {x} (hx : P.rep.ρ x v = v) => show P.rep.ρ x⁻¹ v = v by
      simpa [← Module.End.mul_apply, ← map_mul] using congr_arg (P.rep.ρ x⁻¹) hx.symm }
  have : S.FiniteIndex := finiteIndex S (isOpen_iff_mem_nhds.mpr fun x hx =>
    (P.isContinuous_rep.openKer.eventually_eq x).mono fun y hy =>
      show P.rep.ρ y v = v by rw [hy]; exact hx)
    (show P.rep.ρ g v = v by rw [hv.apply_eq_smul, one_smul]) hg
  have hs : P.rep.Simple := hs
  rcases hs.eq_bot_or_top (P.rep.fixedSubrep S.normalCore) with e | e
  · have hx : v ∈ P.rep.fixedSubrep S.normalCore :=
      (P.rep.mem_fixedSubmodule _ _).mpr fun _ hh => S.normalCore_le hh
    rw [e, Subrepresentation.mem_bot] at hx
    exact (hv.2 hx).elim
  · apply Subgroup.finiteIndex_of_le (H := S.normalCore)
    intro x hx
    apply LinearMap.ext
    intro u
    have hu : u ∈ P.rep.fixedSubrep S.normalCore := by rw [e]; trivial
    exact (P.rep.mem_fixedSubmodule _ _).mp hu x hx

omit [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
/-- Twisting a simple continuous parameter, one can arrange that 1 occurs at a given
nonzero-time element. On a totally disconnected group this entails finite image. -/
theorem Simple.exists_twist_root (hs : P.Simple) {g : G} (hg : time g ≠ 0) :
    ∃ s : ℂ, 1 ∈ (P.twist s).roots g := by
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (P.roots g).card by simpa using hs.dim_pos)
  have hn : z ≠ 0 := by rintro rfl; exact P.zero_notMem_roots _ hz
  refine ⟨-(Complex.log z) / ↑(time g), ?_⟩
  rw [roots_twist, div_mul_cancel₀ _ (by exact_mod_cast hg), Complex.exp_neg,
    Complex.exp_log hn]
  exact Multiset.mem_map.mpr ⟨z, hz, inv_mul_cancel₀ hn⟩

theorem Simple.exists_twist_finite (hs : P.Simple) :
    ∃ s : ℂ, (P.twist s).rep.ρ.ker.FiniteIndex := by
  obtain ⟨g, hg⟩ := exists_pos (G := G)
  obtain ⟨s, hs'⟩ := hs.exists_twist_root hg.ne'
  exact ⟨s, ((P.simple_twist s).mpr hs).finiteIndex_ker hg.ne' hs'⟩

end Param
end OAI.NumberTheory.Langlands
