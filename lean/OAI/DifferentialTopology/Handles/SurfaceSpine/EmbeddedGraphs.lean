module

public import OAI.DifferentialTopology.Handles.SurfaceSpine.RelativeHomotopies

/-! Finite embedded graphs in an open set with trivial loop transport. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.SurfaceSpine
open GeometricTopology.EmbeddedArc GeometricTopology.SmoothEmbedding
open scoped ContDiff unitInterval

variable {E : Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][Nontrivial E]
variable {U K N S T : Set E} {x y a : E} {f : ℝ → E}

structure EmbeddedArcUnion (U N : Set E) (a : E) (K : Set E) : Prop where
  shape : MovableSet U a K
  contained : K ⊆ N
  preconnected : IsPreconnected K

structure InessentialOpenSet (U N : Set E) : Prop where
   inessential : InessentialIn U N
   subset : N ⊆ U
   openSet : IsOpen N
   preconnected : IsPreconnected N

variable (w : InessentialOpenSet U N)
include w
omit [Nontrivial E] in
lemma EmbeddedArcUnion.append_arc
    (r : EmbeddedArcUnion U N a K)
    (c : SmoothArc f) (s : MapsTo f parameterInterval N) (t : f 0 ∈ K) :
     EmbeddedArcUnion U N a (K ∪ arcImage f) := by
 let P := parameterInterval ∩ f ⁻¹' K
 have p : IsCompact P := isCompact_Icc.of_isClosed_subset
    (c.cont.preimage_isClosed_of_isClosed isClosed_Icc r.shape.compact.isClosed) inter_subset_left
 have u : MovableSet U a (K ∪ arcImage f) := MovableSet.tip P p inter_subset_left r.shape c
    (fun x m y => m.2 ⟨m.1, y⟩)
    (fun _ o e => extend_graph w.inessential w.subset c.cont s w.openSet o (subset_inter r.contained e)
       r.shape.compact r.preconnected t)

 exact ⟨u, union_subset r.contained (mapsTo_iff_image_subset.mp s),
    r.preconnected.union _ t (mem_image_of_mem _ start_tick)
     (isPreconnected_Icc.image _ c.cont)⟩

omit w [Nontrivial E] [FiniteDimensional ℝ E] in
lemma embeddedArc_lineMap (v : x ≠ y) : SmoothArc (AffineMap.lineMap (k := ℝ) x y) := by
 refine ⟨fun _ _ => SmoothNear.of ?_, fun r _ =>?_, (AffineMap.lineMap_injective _ v).injOn⟩
 · change ContDiff ℝ ∞ (fun x : ℝ => _)
   simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
   fun_prop
 change deriv (fun r : ℝ => _) _ ≠ 0
 simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
 rw[(((hasDerivAt_id' r).smul_const (y-x)).add_const _).deriv]
 rw[one_smul]
 exact sub_ne_zero.mpr v.symm

omit w in
abbrev ExtendsThrough (U N : Set E) (a : E) (x y : E) : Prop :=
   ∀(K),EmbeddedArcUnion U N a K → x∈K→ ∃L,EmbeddedArcUnion U N a L ∧ K⊆L∧y∈L
omit [Nontrivial E] in
lemma extends_along_segment (h : MapsTo (AffineMap.lineMap (k := ℝ) x y) parameterInterval N) :
    ExtendsThrough U N a x y := by
 intro K r c
 by_cases e : x = y
 · subst y; exact ⟨K, r,.rfl, c⟩
 exact ⟨_, r.append_arc w (embeddedArc_lineMap e) h (by simpa), subset_union_left, Or.inr
     ⟨_, show 1 ∈ parameterInterval by norm_num[parameterInterval], AffineMap.lineMap_apply_one ..⟩⟩

omit [Nontrivial E] in
lemma EmbeddedArcUnion.extend_to_point (r:EmbeddedArcUnion U N a K)(e:y∈N):
    ∃L,EmbeddedArcUnion U N a L ∧ K⊆L ∧ y∈L:=by
 have v (x) (c:x∈N): ∀ᶠy in 𝓝[N] x, ExtendsThrough U N a x y ∧ ExtendsThrough U N a y x:=by
    obtain ⟨δ, p, b⟩ := Metric.isOpen_iff.mp w.openSet x c
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x p)]
       with y t using ⟨extends_along_segment w (((convex_ball x δ).mapsTo_lineMap (mem_ball_self p) t).mono_right b),
           extends_along_segment w (((convex_ball x δ).mapsTo_lineMap t (mem_ball_self p)).mono_right b)⟩

 exact w.preconnected.induction₂' (ExtendsThrough U N a) v
    (fun x y z _ _ _ u t K r m =>
      let ⟨L, f, c, k⟩ := u K r m
      let ⟨A, l, s, a⟩ := t L f k
      ⟨_, l, c.trans s, a⟩)
    (r.contained r.shape.mem) e _ r r.shape.mem

omit w
/-- Every embedded union of arcs in the neighborhood can be extended to contain S. -/
def ExtendsArcs (U N S : Set E) : Prop :=
 ∀{a:E}{K},EmbeddedArcUnion U N a K → ∃L,EmbeddedArcUnion U N a L ∧ K∪S ⊆L

omit [Nontrivial E] in
lemma extendsArcs_one (w : InessentialOpenSet U N) {y : E} (t : y ∈ N) : ExtendsArcs U N {y} := by
 intro a K r
 obtain ⟨L, h, k, b⟩ := r.extend_to_point w t
 exact ⟨_, h, union_subset k (singleton_subset_iff.mpr b)⟩

omit [Nontrivial E] in
lemma extendsArcs_arc (w : InessentialOpenSet U N) (c : SmoothArc f)
    (v : MapsTo f parameterInterval N) : ExtendsArcs U N (arcImage f) := by
 intro a K r
 obtain ⟨L, h, k, b⟩ := r.extend_to_point w (v start_tick)
 exact ⟨_, h.append_arc w c v b, union_subset_union k .rfl⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma ExtendsArcs.mono (t : ExtendsArcs U N S) (q : T ⊆ S) : ExtendsArcs U N T := by
 intro a k y; obtain ⟨L, h, b⟩ := t y
 exact ⟨_, h, (union_subset_union .rfl q).trans b⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma ExtendsArcs.union (t : ExtendsArcs U N S) (q : ExtendsArcs U N T) : ExtendsArcs U N
    (S ∪ T) := by
 intro a k y
 obtain ⟨L, h, b⟩ := t y
 obtain ⟨R, j, w⟩ := q h
 exact ⟨_, j, (union_assoc k S T) ▸ (union_subset_union b (Subset.rfl (s := T))).trans w⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma ExtendsArcs.biUnion {ι : Type} {L : Set ι} {S : ι → Set E}
    (f:L.Finite)(v:∀i∈L,ExtendsArcs U N (S i)):ExtendsArcs U N (⋃ i∈L, S i):=by
 induction L, f using Finite.induction_on with
 | empty =>
    intro a k y; exact ⟨k, y, by simp⟩
 | @insert i L _ _ ih =>
    rw [biUnion_insert]; exact ExtendsArcs.union (v i (mem_insert ..))
        (ih fun _ h => v _ (mem_insert_of_mem _ h))

/-- HasGraphNeighborhood supports inclusion into a movable graph. -/
def HasGraphNeighborhood (S : Set E) : Prop :=
   ∀ {U N : Set E}, InessentialOpenSet U N → S ⊆ N → ExtendsArcs U N S
omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma HasGraphNeighborhood.union (h : HasGraphNeighborhood S) (d : HasGraphNeighborhood T) :
    HasGraphNeighborhood (S ∪ T) :=
  fun z k => ExtendsArcs.union (h z (subset_union_left.trans k)) (d z (subset_union_right.trans k))
omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma HasGraphNeighborhood.iUnion {ι : Type}[Finite ι] {S : ι → Set E}
   (v :∀ i, HasGraphNeighborhood (S i)) : HasGraphNeighborhood (⋃i, S i) := fun k r =>
     by rw [←biUnion_univ]; exact ExtendsArcs.biUnion finite_univ (fun i _ => v i k ((subset_iUnion _ _).trans r))

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem HasGraphNeighborhood.exists_arc_cover (h : HasGraphNeighborhood S)
    (w : InessentialOpenSet U N) (a : x ∈ N) (v : S ⊆ N) :
   ∃L, MovableSet U x L ∧ S⊆L∧ L⊆N:=by
 obtain ⟨L, g, r⟩ := h w v (EmbeddedArcUnion.mk (.peg (w.subset a)) (singleton_subset_iff.mpr a) isPreconnected_singleton)
 exact ⟨_, g.shape, subset_union_right.trans r, g.contained⟩

end DifferentialTopology.Handles.SurfaceSpine

end

end

end OAI
