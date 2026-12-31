module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Spaces
public import OAI.NumberTheory.Langlands.AbelLength
public import Mathlib.Topology.Instances.Real.Lemmas
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Detect
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Homogenize
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Kernel lengths have a universal generic limit
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable [TorsionLaws]
variable {C : Ac} [Scalar C] [Abel C] [Measured C] {Y Z : C}

open Filter
open scoped Ac Scalar

theorem Cut.uniform_length {S : Param d → Sb Y} (h : Cut S) :
    ∃ a : ℝ, ∀ l : Ultrafilter (Param d), Uni l →
      Tendsto (fun c => (len C).sb (S c)) l (nhds a) := by
  obtain ⟨W, hw, Z, f, hf, rfl⟩ := h.at_width
  obtain ⟨m, hm⟩ := hf.nursery hw
  let v c := (len C).sb (f c).ker
  have ex (l : Ultrafilter (Param d)) : ∃ a, Tendsto v l (nhds a) := by
    have mem : Set.Icc 0 (len C Y) ∈ l.map v :=
      show ∀ᶠ c in (l : Filter _), v c ∈ Set.Icc 0 (len C Y) from
      Eventually.of_forall (fun _ => ⟨(len C).sb_nonneg _, (len C).sb_le _⟩)
    obtain ⟨a, _, e⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map v) mem
    exact ⟨a, e⟩
  choose a ha using ex
  suffices cmp : ∀ l k, Uni l → Uni k → a l ≤ a k by
    by_cases hx : ∃ l : Ultrafilter (Param d), Uni l
    · obtain ⟨l, u⟩ := hx
      refine ⟨a l, fun k uk => ?_⟩
      rw [le_antisymm (cmp l k u uk) (cmp k l uk u)]
      exact ha k
    · exact ⟨0, fun l u => (hx ⟨l, u⟩).elim⟩
  intro l k ul uk
  by_contra! bad
  obtain ⟨b, lo, hi⟩ := exists_between bad
  have hz : 0 < len C Z + 1 := add_pos_of_nonneg_of_pos ((len C).nonneg _) one_pos
  obtain ⟨δ, hδ, small⟩ := exists_between (div_pos (sub_pos.mpr lo) hz)
  have slo := (lt_div_iff₀ hz).mp small
  obtain ⟨n, sl⟩ := slow m.space hδ
  obtain ⟨O, P, _, he, h⟩ := m.harvest sl hm ul (fun c => b ≤ v c)
    ((ha l).eventually (le_mem_nhds hi))
  have ev := h (aid _) b (fun c hb => by rw [Mor.aid_push]; exact hb) k uk
  have e : b - δ * len C Z ≤ a k := by
    apply ge_of_tendsto (ha k)
    filter_upwards [ev] with c hc
    rw [Mor.seq_aid] at hc
    exact hc.trans ((len C).sb_mono (Mor.range_le_ker_iff.mpr (he c)))
  linarith only [e, slo, hδ]

end OAI.ArithmeticGeometry.Langlands.Script.Generic
