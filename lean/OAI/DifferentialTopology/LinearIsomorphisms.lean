module

public import OAI.DifferentialTopology.Families

namespace OAI

@[expose] public section

/-! The open set of isomorphisms. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Isomorphisms. -/
def isomorphismLocus (E F : Type)
    [NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F] :
    Set (E→L[ℝ] F):={f|f.IsInvertible}

section
variable {M:E→L[ℝ] F}
omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
@[simp] lemma mem_isomorphismLocus : M ∈ isomorphismLocus E F ↔ M.IsInvertible := .rfl

omit [FiniteDimensional ℝ F] in
lemma make_iso (i : Bijective M) : M.IsInvertible :=
    ⟨(LinearEquiv.ofBijective _ i).toContinuousLinearEquiv, rfl⟩

lemma LocalDiffeoAt.of_iso {f : E → F} {x : E} (s : SmoothAt f x)
    (i : (differential f x).IsInvertible) : LocalDiffeoAt f x :=
 ⟨⟨s, InjectiveDifferential.iff_injective_of_vectorSource.2 i.injective⟩, SurjectiveDifferential.iff_surjective_of_vectorTarget.2 i.surjective⟩
lemma LocalDiffeoAt.iso {f : E → F} {x : E} (a : LocalDiffeoAt f x) :
    (differential f x).IsInvertible :=
 make_iso ⟨InjectiveDifferential.iff_injective_of_vectorSource.1 a.injectiveDifferential, SurjectiveDifferential.iff_surjective_of_vectorTarget.1 a.surjectiveDifferential⟩

variable {L:E→L[ℝ] E}
lemma iso_inj (h : Injective L) : L.IsInvertible :=
 make_iso ⟨h,(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp h⟩
lemma iso_surj (h : Surjective L) : L.IsInvertible :=
 iso_inj ((LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mpr h)
lemma iso_unit : L.IsInvertible ↔ IsUnit L :=
 ContinuousLinearMap.isUnit_iff_bijective.trans ⟨make_iso, fun h => h.bijective⟩ |>.symm
lemma iso_det : L.IsInvertible ↔ L.det ≠ 0 := by
 rw [iso_unit, ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap,
   LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

omit [FiniteDimensional ℝ E] in
lemma iso_one (E : Type) [NormedAddCommGroup E][NormedSpace ℝ E] :
    (1:E→L[ℝ] E).IsInvertible:=⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩

lemma same_isomorphismLocus : IsOpen (isomorphismLocus E E) :=
 show IsOpen {l:E→L[ℝ] E | l.IsInvertible} from by
   simp_rw [iso_det]; exact isOpen_ne.preimage ContinuousLinearMap.continuous_det

omit [FiniteDimensional ℝ E] in
lemma isomorphismLocus_open : IsOpen (isomorphismLocus E F) := by
 rw [isOpen_iff_mem_nhds]
 rintro _ ⟨m, rfl⟩
 have t : Continuous (fun a:E→L[ℝ] F=>a ∘L m.symm.toContinuousLinearMap):=by fun_prop
 filter_upwards [t.continuousAt (x := m.toContinuousLinearMap) (same_isomorphismLocus.mem_nhds
     (show (_ ∘L _) ∈ isomorphismLocus F F from ContinuousLinearMap.isInvertible_equiv.comp
       ContinuousLinearMap.isInvertible_equiv))]
 intro _ h
 exact ContinuousLinearMap.isInvertible_comp_equiv.mp h
lemma smoothAt_inv_iso (h : M.IsInvertible) :
   SmoothAt (fun a:E→L[ℝ] F=>a.inverse) M:=
 smoothAt_iff.2 <| Eventually.mono (isomorphismLocus_open.mem_nhds h) fun _ t => (mem_isomorphismLocus.mp t).contDiffAt_map_inverse
end

end DifferentialTopology

end

end

end OAI
