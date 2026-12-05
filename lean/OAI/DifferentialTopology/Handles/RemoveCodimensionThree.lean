module

public import OAI.DifferentialTopology.Handles.TrivialTransport
public import OAI.DifferentialTopology.Handles.ExtendTransport
public import OAI.DifferentialTopology.AvoidancePaths

namespace OAI

@[expose] public section

/-! Removing codimension three. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

lemma exists_path_avoiding {n m : ℕ} {R : Set X} {p : timeParameter → X}
  (d : HasDimension X m) (v : IsOpen U)
  (f : CountablyParametrized n R) (i : 1+n<m)
  (b : ContinuousInto p U)
  (j : p 0 ∉ R) (l : p 1 ∉ R) :
  ∃ q, ContinuousInto q (U\R) ∧ q 0 = p 0 ∧ q 1 = p 1 ∧ TransportEquivalent U q p := by
  have c : ContinuousOn (p ∘ clampT) timeInterval := (b.continuous.comp continuous_projIcc).continuousOn
  have x (t : timeParameter) : clampT t.val = t := by simp [clampT]
  have w : MapsTo (p ∘ clampT) timeInterval U := fun _ _ => b.mapsInto _
  obtain ⟨u, ⟨r, a, t, z⟩, e⟩ := ((exists_smooth_path_avoiding f d i v c w (by simpa [clampT]) (by simpa[clampT])).and_eventually
       (eventually_interpolateMaps isCompact_Icc (I := timeInterval) isCompact_Icc c v w)).exists
  have m : ContinuousOn u timeInterval := fun _ p => (r _ p).continuousAt.continuousWithinAt
  let q := fun y : timeParameter => u y.val
  refine ⟨q, ⟨m.comp_continuous continuous_subtype_val (fun y => y.prop), fun y => z y.prop⟩,
    a.trans (congr_arg p (x 0)), t.trans (congr_arg p (x 1)),?_⟩
  intro G _ F h
  have k := h.squareLaw (ContinuousInto.comp (show ContinuousInto (fun y : timeParameter×timeParameter => (y.2.val, y.1.val)) (timeInterval ×ˢ timeInterval) from
      ⟨by fun_prop, fun y => ⟨y.2.prop, y.1.prop⟩⟩) (e m).1 (e m).2)
  simp only[comp_apply, show ((0 : timeParameter).val : ℝ) = 0 from rfl, show ((1 : timeParameter).val : ℝ) = 1 from rfl,
     interpolateMaps_zero, interpolateMaps_one, x, interpolateMaps_eq a.symm, interpolateMaps_eq t.symm,
     h.const _ (b.mapsInto _), mul_one, one_mul] at k
  exact k.symm

variable {R : Set X} {n m : ℕ}
lemma parametrizedDimension_transportExtensionDomain (d : HasDimension X m) (w : IsOpen U)
   (f : CountablyParametrized n R) (i : 1+n<m) :
   TransportExtensionDomain (U\R) U := by
   refine ⟨sdiff_subset,?_, fun p b j l => exists_path_avoiding d w f i b j.2 l.2⟩
   intro x u
   obtain ⟨z, j, l⟩ := f.point d (by omega) (w.pathComponentIn x)
         ⟨x, JoinedIn.refl u⟩
   have r : JoinedIn U x z := j
   exact ⟨_, ⟨r.somePath.continuous, r.somePath_mem⟩,
     r.somePath.source, r.somePath.target.symm ▸ (show z ∈ U\R from ⟨r.target_mem, l⟩)⟩

theorem extend_transport_across_thin_set
 (d : HasDimension X m) (f : CountablyParametrized n R) (i : 2+n<m)
 (w : IsOpen U) (s : IsOpen (U\R)) (h : IsPathTransport (U\R) H) :
 ∃ J, IsPathTransport U J ∧ ExtendsTransport (U\R) H J := by
   apply (parametrizedDimension_transportExtensionDomain d w f (by omega)).extend h
   constructor
   intro p b e a
   refine mem_singleton_iff.mp (loop_value_generated_by_meridians h (R :=∅)
         ⟨s, w, sdiff_subset, fun _ _ j => j.elim, n,
          f.subset (fun _ j => not_not.mp fun x => j.1.2 ⟨j.1.1, x⟩),
          fun x _ => (d x).symm ▸ i⟩
       singleton_one (fun j => j.1.elim) b rfl e.symm a)

end DifferentialTopology.Handles

end

end

end OAI
