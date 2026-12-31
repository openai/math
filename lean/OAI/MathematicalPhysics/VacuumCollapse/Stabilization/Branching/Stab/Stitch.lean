module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Command
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Joining control arrays

Use disjointness of active keys to weld together the two settings of
controls. Also works on linearized adjuster knobs, if presets are zeroed.
-/

public section
set_option autoImplicit false

open SmoothBranching
open Set

lemma stitch {A B : Finset Hb.Knob} (h : Disjoint A B) (w e : Hb.Knob → ℝ) :
    ∃ k, (∀ i, i ∉ A ∪ B → k i = 0) ∧ EqOn w k ↑A ∧ EqOn e k ↑B := by
  refine ⟨(fun i => if i ∈ A then w i else if i ∈ B then e i else 0), ?_,
    fun _ hi => (ite_eq_left (Finset.mem_coe.mp hi)).symm, ?_⟩
  · intro i hi
    dsimp only
    rw [ite_eq_right (fun ha => hi (Finset.mem_union_left _ ha)),
      ite_eq_right (fun hb => hi (Finset.mem_union_right _ hb))]
  · intro i hi
    dsimp only
    replace hi := Finset.mem_coe.mp hi
    rw [ite_eq_right (Finset.disjoint_right.mp h hi), ite_eq_left hi]

lemma stitch_adjust {c : Cmd} (h : Disjoint c.job.keys c.device.keys) (w e : Hb.Knob → ℝ)
    (hw : ∀ i ∈ c.job.presets, w i = 0) :
    ∃ k, (∀ i, i ∉ c.adjust → k i = 0) ∧ EqOn w k ↑c.job.keys ∧ EqOn e k ↑c.device.keys := by
  obtain ⟨k, hk, he, he'⟩ := stitch h w e
  refine ⟨k, fun i hi => ?_, he, he'⟩
  by_cases ha : i ∈ c.active
  · rw [c.active_eq, Finset.mem_union] at ha
    have hp := ha.resolve_right hi
    exact (he (Finset.mem_union_left _ hp)).symm.trans (hw i hp)
  · exact hk i ha

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
