module

public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Langlands.Antitone.IInter

/-!
# Shrinking and relative index of absolute upper groups

For `J` open on inertia. Does not use Herbrand.
-/
@[expose] public section
namespace OAI.NumberTheory.Langlands.AbsGal

open Langlands
open Filter

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma eventually_upper_subset {U : Set (AbsGal K)} (hU : U ∈ nhds 1) :
    ∀ᶠ r in atTop, (upper K r : Set (AbsGal K)) ⊆ U :=
  (upper_antitone K).eventually_subset_of_iInf_subgroup_eq_bot
    (upper_isClosed K) (iInf_upper K) hU

variable {J : Subgroup (AbsGal K)}
  (hj : IsOpen (J.subgroupOf (inertia K) : Set (inertia K)))

include hj

lemma eventually_upper_le : ∀ᶠ r in atTop, upper K r ≤ J := by
  obtain ⟨U, ho, hu⟩ := hj
  have : (1 : inertia K) ∈ Subtype.val ⁻¹' U := hu.symm ▸ J.one_mem
  filter_upwards [eventually_upper_subset K (ho.mem_nhds this)] with r hr g hg
  let x : inertia K := ⟨g, upper_le_inertia K r hg⟩
  change x ∈ (J.subgroupOf (inertia K) : Set (inertia K))
  rw [← hu]
  exact hr hg

lemma inertia_relIndex_pos : 0 < J.relIndex (inertia K) := by
  let H : OpenSubgroup (inertia K) := ⟨_, hj⟩
  change 0 < Nat.card (inertia K ⧸ H.toSubgroup)
  generalize H = H'
  exact Nat.card_pos

lemma upper_relIndex_pos (r : ℝ) : 0 < J.relIndex (upper K r) :=
  Nat.pos_of_ne_zero fun h => (inertia_relIndex_pos K hj).ne'
    (Subgroup.relIndex_eq_zero_of_le_right (upper_le_inertia K r) h)

lemma antitone_upper_relIndex : Antitone (fun r => J.relIndex (upper K r)) :=
  fun _ _ h => Subgroup.relIndex_le_of_le_right
    (upper_antitone K h) (upper_relIndex_pos K hj _).ne'

lemma eventually_upper_relIndex_one : ∀ᶠ r in atTop, J.relIndex (upper K r) = 1 := by
  filter_upwards [eventually_upper_le K hj] with r hr
  exact Subgroup.relIndex_eq_one.mpr hr

end OAI.NumberTheory.Langlands.AbsGal
