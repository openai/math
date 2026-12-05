module

public import OAI.GeometricTopology.BallPair.Faces

namespace OAI

@[expose] public section

/-! Evaluation and images of a compact graph on its source. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

namespace CompactGraph

variable {X Y : Type}[TopologicalSpace X][TopologicalSpace Y] {U : Set X} {V : Set Y}

open scoped Classical

variable [Nonempty Y]
def extension (p : CompactGraph U V) (x : X) : Y :=
    if h : x ∈ U then (p.source_iff.mpr h).choose else Classical.choice ‹_›
variable (p : CompactGraph U V) {x : X} {y : Y}
lemma graph_extension (a : x ∈ U) : p.rel x
    (p.extension x) := by rw [extension, dite_eq_left a]; exact (p.source_iff.mpr a).choose_spec
lemma extension_eq (t : p.rel x y) : p.extension x = y :=
    p.unique_right (p.graph_extension (p.mem_source t)) t
lemma mapsTo_extension : MapsTo p.extension U V := fun _ a => p.mem_target (p.graph_extension a)

lemma run_cont [T2Space X][T2Space Y] : ContinuousOn p.extension U := by
 rw [continuousOn_iff_continuous_domRestrict]
 exact (continuous_subtype_val.comp p.map.continuous).congr
   fun x => p.map_eq (x := x) (p.graph_extension x.prop)
lemma run_inj : InjOn p.extension U := fun _ a _ b => (p.injective_iff (p.graph_extension a) (p.graph_extension b)).mpr

lemma run_matches {A : Set X} (h : A ⊆ U) : p.Matches A (p.extension '' A) :=
 fun _ _ t => (p.extension_eq t) ▸ (p.run_inj.mem_image_iff h (p.mem_source t)).symm
lemma run_image {A : Set X} {B : Set Y} (h : A ⊆ U) (b : B ⊆ V) (t : p.Matches A B) :
    p.extension '' A = B := by
 ext; constructor
 · rintro ⟨x, a, rfl⟩
   exact (t (p.graph_extension (h a))).mp a
 intro u
 obtain ⟨_, v⟩ := p.target_iff.mpr (b u)
 exact ⟨_, (t v).mpr u, p.extension_eq v⟩

lemma run_total : p.extension '' U = V := p.run_image Subset.rfl Subset.rfl p.matches_all

end CompactGraph

end GeometricTopology

end

end

end OAI
