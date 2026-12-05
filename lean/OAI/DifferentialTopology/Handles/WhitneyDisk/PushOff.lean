module

public import OAI.DifferentialTopology.TopologicalEmbeddings
public import OAI.DifferentialTopology.Handles.WhitneyDisk.Bigon
public import OAI.DifferentialTopology.Handles.DisjointRegions

namespace OAI

@[expose] public section

/-! Push off across finitely many bigons. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

variable {N : Type}

def CompatibleCharts (A B D : Set M) (J : complexTwoSpace → M) (x : complexTwoSpace) : Prop :=
    (J x ∈ A ↔ OnUpperSheet x) ∧ (J x ∈ B ↔ OnLowerSheet x) ∧ J x ∉ D
structure SheetNeighborhood (A B D : Set M) (J : N → complexTwoSpace → M)
    (U : Set complexTwoSpace) : Prop where
 homeoOn :∀ i, HomeoOn (J i) U
 agreesNear:∀i,∀ᶠx in 𝓝ˢ U,CompatibleCharts A B D (J i) x
 disjoint : Pairwise (Disjoint on fun i => J i '' U)
 coversIntersections : A ∩ B ⊆ D ∪ ⋃i, (range ((J i) ∘ cornerPoint))

structure WhitneyNeighborhood (A B D : Set M) (J : N → complexTwoSpace → M) : Prop where
 joint : SheetNeighborhood A B D J (inFirstPlane bigonBoundary)
 smoothBoundary :∀ i, DiffeoOn (J i) (inFirstPlane bigonBoundary)

variable {A B D : Set M} {J : N → complexTwoSpace → M} {K L : Set complexTwoSpace}
omit [SmoothRetract M] in lemma SheetNeighborhood.mono (c : SheetNeighborhood A B D J K) (v : L ⊆ K) : SheetNeighborhood A B D J L :=
  ⟨fun _ => (c.homeoOn _).mono v,
    fun _ => (c.agreesNear _).filter_mono (nhdsSet_mono v),
    fun _ _ n => (c.disjoint n).mono (image_mono v) (image_mono v), c.coversIntersections⟩

variable [Finite N]
lemma SheetNeighborhood.exists_open_sheetNeighborhood (c : SheetNeighborhood A B D J K)
    (k : IsCompact K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ SheetNeighborhood A B D J U := by
 obtain ⟨O, m, a⟩ := exists_disjoint_neighborhoods (fun i => k.image_of_continuousOn (c.homeoOn i).cont) c.disjoint
 choose V o v g using fun i => (c.homeoOn i).exists_open_extension k

 have h:∀ᶠx in 𝓝ˢ K,∀i, CompatibleCharts A B D (J i) x ∧ J i x∈O i ∧ x∈V i:= by
   rw[eventually_all]
   intro i
   refine (c.agreesNear i).and (Eventually.and ?_ ((o i).mem_nhdsSet.mpr (v i)))
   exact eventually_nhdsSet_iff_forall.mpr fun x s =>
     ((c.homeoOn i).localHomeoAt _ s).cont.eventually ((m i).1.eventually_mem <| (m i).2 (mem_image_of_mem _ s))
 obtain ⟨U, z, w, r⟩ := mem_nhdsSet_iff_exists.mp h
 exact ⟨U, z, w, fun i => (g i).mono (fun _ e => (r e i).2.2),
    fun i => mem_of_superset (z.mem_nhdsSet.mpr Subset.rfl) (fun _ e => (r e i).1),
    fun _ _ t => (a t).mono (image_subset_iff.mpr (fun _ e => (r e _).2.1))
       (image_subset_iff.mpr (fun _ e => (r e _).2.1)),
    c.coversIntersections⟩

def SeparatesSheets (A B D:Set M)(k:M≃ₜM):Prop:=
   ⇑k =ᶠ[𝓝ˢ D] id ∧ A∩k '' B⊆D

lemma SheetNeighborhood.exists_separation [CompactSpace M]
    (c : SheetNeighborhood A B D J (inFirstPlane closedBigon)) :
    ∃ k, SeparatesSheets A B D k := by
 obtain ⟨U, o, b, g⟩ := c.exists_open_sheetNeighborhood isCompact_planarBigon
 obtain ⟨ε, v, (p : 0<ε), l⟩ :=
   ((pushRegion_small (o.mem_nhdsSet.mpr b)).filter_mono nhdsWithin_le_nhds
     |>.and ((show ∀ᶠt in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and
      ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
 obtain ⟨h, f, z⟩ := homeoOn_push (h := fun _ => pushMap ε)
   (fun _ => o) g.homeoOn g.disjoint (fun _ => isCompact_pushRegion l) (fun _ => v)
   (fun _ => continuous_pushMap p) (fun _ => pushMap_bij p) (fun _ _ => pushMap_fixed p)

 have safe : ∀ᶠx in 𝓝ˢ D,x∉⋃i,J i '' pushRegion ε:=by
   have m : IsClosed (⋃i, J i '' pushRegion ε) := (isCompact_iUnion fun i => (isCompact_pushRegion l).image_of_continuousOn
     ((g.homeoOn i).cont.mono v)).isClosed
   apply m.isOpen_compl.mem_nhdsSet.mpr
   intro x a r
   obtain ⟨i, y, t, rfl⟩ := mem_iUnion.mp r
   exact ((g.agreesNear i).self_of_nhdsSet _ (v t)).2.2 a
 refine ⟨h, safe.mono f,?_⟩
 rintro _ ⟨m, y, r, rfl⟩
 by_cases u : y ∈⋃i, J i '' U
 · obtain ⟨i, x, a, rfl⟩ := mem_iUnion.mp u
   have l : MapsTo (pushMap ε) U U := fun x m => by_contra fun j =>
      j (Eq.rec m (Eq.symm ((pushMap_bij p).1 <| pushMap_fixed p <|fun w => j (v w))))
   rw[z i x a] at m
   exact (avoids_opposite_sheet p (((g.agreesNear i).self_of_nhdsSet _ a).2.1.mp r)
       (((g.agreesNear i).self_of_nhdsSet _ (l a)).1.mp m)).elim

 rw[f y (fun z => u (iUnion_mono (fun _ => image_mono v) z))] at m ⊢
 exact Or.resolve_right (c.coversIntersections ⟨m, r⟩) fun w => by
   obtain ⟨i, s, rfl⟩ := mem_iUnion.mp w
   exact u <| mem_iUnion.mpr ⟨i, _, b (boundary_subset_bigon (corner_mem_both_sheets s).1), rfl⟩

lemma WhitneyNeighborhood.exists_open_sheetNeighborhood
   (c : WhitneyNeighborhood A B D J) :
    ∃ U, IsOpen U ∧ inFirstPlane bigonBoundary ⊆ U ∧ SheetNeighborhood A B D J U ∧∀ i, DiffeoOn (J i) U := by
 obtain ⟨V, o, d, t⟩ := c.joint.exists_open_sheetNeighborhood isCompact_planarBoundary
 choose W p e r using fun i => (c.smoothBoundary i).extends_to_open isCompact_planarBoundary
 exact ⟨_, o.inter (isOpen_iInter_of_finite p), subset_inter d (subset_iInter e),
    t.mono inter_subset_left, fun i => (r i).mono (inter_subset_right.trans <| iInter_subset W i)⟩

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
