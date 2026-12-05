module

public import OAI.DifferentialTopology.Handles.Traces

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z W : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]

variable {i : Y → W} {j : Z → W}

def homeomorphTrace (e : X ≃ₜ Y) : Trace X Y :=
    (ContinuousInjection.of_homeomorph e).trace (.identity Y)

lemma homeomorphTrace_symm (e : X ≃ₜ Y) : homeomorphTrace e =
    (ContinuousInjection.identity X).trace (ContinuousInjection.of_homeomorph e.symm) :=
  trace_iff.mpr ⟨e.symm, e.symm_apply_apply, fun _ => rfl⟩

@[simp] lemma reverse_homeomorphTrace (e : X ≃ₜ Y) : (homeomorphTrace e).reverse = homeomorphTrace e.symm := by
  rw [homeomorphTrace_symm, reverse_trace]; rfl

omit [CompactSpace X] [T2Space X] [CompactSpace Z] [T2Space Z] in
lemma homeomorphTrace_left (e : X ≃ₜ Y) (a : ContinuousInjection i) (b : ContinuousInjection j) :
    homeomorphTrace e •• a.trace b = ((ContinuousInjection.of_homeomorph e).join a).trace b := by
  unfold homeomorphTrace
  rw [compose_via_pushout (CompactPushout.trivial a).swap]

omit [CompactSpace Y] [T2Space Y] in
lemma homeomorphTrace_right (e : Z ≃ₜ X) (a : ContinuousInjection i) (b : ContinuousInjection j) :
    a.trace b •• homeomorphTrace e = a.trace ((ContinuousInjection.of_homeomorph e.symm).join b) := by
  rw [homeomorphTrace_symm, compose_via_pushout (CompactPushout.trivial b)]

omit [CompactSpace X] [T2Space X] in
lemma homeomorphTrace_mul (e : X ≃ₜ Y) (f : Y ≃ₜ Z) :
    homeomorphTrace e •• homeomorphTrace f = homeomorphTrace (e.trans f) :=
  homeomorphTrace_left e (.of_homeomorph f) (.identity _)

def identityTrace (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] : Trace X X :=
  homeomorphTrace (.refl X)

@[simp] lemma homeomorphTrace_id (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
     homeomorphTrace (.refl X) = identityTrace X := rfl

omit [CompactSpace Y] [T2Space Y] in
@[simp] lemma one_left (s : Trace X Y) : identityTrace X •• s = s := by
  obtain ⟨_, _, _, a, b, rfl⟩ := exists_representative s
  exact homeomorphTrace_left (.refl X) a b

omit [CompactSpace X] [T2Space X] in
@[simp] lemma one_right (s : Trace X Y) : s •• identityTrace Y = s := by
  obtain ⟨_, _, _, a, b, rfl⟩ := exists_representative s
  exact homeomorphTrace_right (.refl Y) a b

@[simp] lemma homeomorphTrace_pair (e : X ≃ₜ Y) : homeomorphTrace e •• homeomorphTrace e.symm = identityTrace X := by
  rw [homeomorphTrace_mul, Homeomorph.self_trans_symm, homeomorphTrace_id]

@[simp] lemma homeomorphTrace_pair' (e : X ≃ₜ Y) : homeomorphTrace e.symm •• homeomorphTrace e = identityTrace Y :=
  homeomorphTrace_pair e.symm

omit [CompactSpace Z] [T2Space Z] in
lemma homeomorphTrace_then {e : X ≃ₜ Y} {s : Trace X Z} {t : Trace Y Z} :
    homeomorphTrace e •• t = s ↔ homeomorphTrace e.symm •• s = t := by
  constructor <;> rintro rfl <;> simp [← trace_assoc]

omit [CompactSpace Z] [T2Space Z] in
lemma then_homeomorphTrace {e : X ≃ₜ Y} {s : Trace Z X} {t : Trace Z Y} :
    s •• homeomorphTrace e = t ↔ t •• homeomorphTrace e.symm = s := by
  constructor <;> rintro rfl <;> simp [trace_assoc]
end DifferentialTopology.Handles

end

end

end OAI
