module
public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Graph

/-!
# Distance on arrows

For parallel arrows this is length of the difference (see followup).
Across endpoints the distance is at least 1; no further API promised.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Filter OAI.NumberTheory.HeckeWeil.AR Set Topology

variable {C : Sheet} [C.Length] {X Y : C.Ob}

namespace Arr
variable {f g : C.Arr}

open scoped Classical

instance : PseudoMetricSpace C.Arr where
  dist f g := dist f.graph g.graph / 2 + if f.Par g then 0 else 1
  dist_self f := by simp
  dist_comm f g := by
    rw [dist_comm]
    congr 1
    simp [eq_comm]
  dist_triangle f g h := by
    rw [add_add_add_comm]
    apply add_le_add
    · rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (by norm_num)
    · by_cases a : f.Par g <;> by_cases b : g.Par h
      · rw [ite_eq_left a, ite_eq_left b, ite_eq_left (a.trans b), add_zero]
      all_goals split_ifs <;> norm_num

private lemma dist_def (f g : C.Arr) :
    dist f g = dist f.graph g.graph / 2 + if f.Par g then 0 else 1 := rfl

lemma par_of_dist_lt (h : dist f g < 1) : f.Par g := by
  by_contra hn
  rw [dist_def, ite_eq_right hn] at h
  exact h.not_ge (le_add_of_nonneg_left (by positivity))

lemma dist_eq_graph (h : f.Par g) : dist f g = dist f.graph g.graph / 2 := by
  rw [dist_def, ite_eq_left h, add_zero]

lemma lipschitz_graph : LipschitzWith 2 (graph : C.Arr → _) :=
  .of_dist_le_mul fun x y ↦ by
    rw [dist_def, NNReal.coe_ofNat]
    split <;> linarith

@[fun_prop] lemma continuous_graph : Continuous (graph : C.Arr → _) :=
  lipschitz_graph.continuous

instance [C.Ranked] : MetricSpace C.Arr where
  eq_of_dist_eq_zero {f g} h := by
    have p := par_of_dist_lt (h.trans_lt zero_lt_one)
    rw [dist_eq_graph p] at h
    exact (graph_inj p).mp (dist_eq_zero.mp (by linarith))

lemma eventually_par (f : C.Arr) : ∀ᶠ g in 𝓝 f, g.Par f :=
  (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun _ h ↦ par_of_dist_lt h⟩)

lemma On.eventually (h : f :ₒ X ⟶ Y) : ∀ᶠ g in 𝓝 f, g :ₒ X ⟶ Y :=
  (eventually_par f).mono fun _ e ↦ ⟨e.src.trans h.src, e.tgt.trans h.tgt⟩

lemma isOpen_on (X Y : C.Ob) : IsOpen {f | f :ₒ X ⟶ Y} :=
  isOpen_iff_mem_nhds.mpr fun _ h ↦ On.eventually h

lemma isClosed_on (X Y : C.Ob) : IsClosed {f | f :ₒ X ⟶ Y} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro f hf
  change ∀ᶠ g in 𝓝 f, ¬ g :ₒ X ⟶ Y
  filter_upwards [eventually_par f] with g hg e
  exact hf ⟨hg.symm.src.trans e.src, hg.symm.tgt.trans e.tgt⟩

end Arr

namespace Ob.Hom

instance : PseudoMetricSpace (X.Hom Y) := .induced arr inferInstance

lemma dist_eq_arr (f g : X.Hom Y) : dist f g = dist f.arr g.arr := rfl

lemma isometry_arr : Isometry (arr : X.Hom Y → _) := fun _ _ ↦ rfl

@[fun_prop] lemma continuous_arr : Continuous (arr : X.Hom Y → _) :=
  isometry_arr.continuous

instance [C.Ranked] : MetricSpace (X.Hom Y) where
  eq_of_dist_eq_zero h := ext (dist_eq_zero.mp h)

omit [C.Length] in
lemma range_arr : range (arr : X.Hom Y → _) = {f | f :ₒ X ⟶ Y} := by
  ext
  exact ⟨by rintro ⟨f, rfl⟩; exact f.on, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

lemma isClosedEmbedding_arr : IsClosedEmbedding (arr : X.Hom Y → _) where
  toIsInducing := ⟨rfl⟩
  injective := arr_injective
  isClosed_range := by rw [range_arr]; exact Arr.isClosed_on ..

end Ob.Hom
end OAI.NumberTheory.BSD.RADCOM.Sheet
