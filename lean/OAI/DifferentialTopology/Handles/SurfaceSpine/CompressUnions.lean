module

public import OAI.DifferentialTopology.Handles.SurfaceSpine.EmbeddedGraphs
public import OAI.GeometricTopology.EmbeddedArc.Displacement

/-! Simultaneous compression onto a union of graphs. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.SurfaceSpine
open GeometricTopology.EmbeddedArc GeometricTopology.SmoothEmbedding
open scoped ContDiff unitInterval

variable {E : Type}[NormedAddCommGroup E][NormedSpace ℝ E]
variable {U A S B L R : Set E}

/-- Compression of A toward S supported arbitrarily close to the displaced portion. -/
structure Compression (A S : Set E) : Prop where
 compactSource : IsCompact A
 compactTarget : IsCompact S
 contained : S ⊆ A
 compresses {O W : Set E} (o : IsOpen O) (w : IsOpen W) (h : S ⊆ W) (j : A\S ⊆ O) :
   ∃ q : SmoothHomeomorph E, q.SupportedIn O ∧ MapsTo q A W

lemma Compression.refl (k : IsCompact A) : Compression A A :=
 ⟨k, k,.rfl, fun _ _ h _ => ⟨_, SmoothHomeomorph.supported_identity, h⟩⟩

lemma Compression.union_of_intermediate (a : Compression A L) (b : Compression B R)
   (S : Set E) (s : IsCompact S) (p : S ⊆ L)
   (e : A ∩ B ⊆ L)
   (l : L ⊆ S ∪ B)
   (v : S ∩ B ⊆ R) :
    Compression (A ∪ B) (S ∪ R) := by
 refine ⟨a.compactSource.union b.compactSource, s.union b.compactTarget, union_subset_union (p.trans a.contained) b.contained,?_⟩
 intro O W o w h j

 have u : B\R ⊆ O\S := fun x d =>
    let k : x ∉ S := fun r => d.2 (v ⟨r, d.1⟩)
    ⟨j ⟨Or.inr d.1, fun h => d.2 (h.resolve_left k)⟩, k⟩
 obtain ⟨z, y, f⟩ := b.compresses (o.sdiff s.isClosed) w (subset_union_right.trans h) u
 have m : L ⊆ z ⁻¹' W := l.trans (union_subset
     (fun x t => show z x ∈ W by rw[y.apply_of_notMem _ (fun h => h.2 t)]; exact h (Or.inl t))
     f)
 have d : A\L ⊆ O\B := fun x r =>
    let t : x ∉ B := fun g => r.2 (e ⟨r.1, g⟩)
    ⟨j ⟨Or.inl r.1, fun h => r.2 (p (h.resolve_right (mt (fun e => b.contained e) t)))⟩, t⟩
 obtain ⟨g, n, k⟩ := a.compresses (o.sdiff b.compactSource.isClosed) (w.preimage z.homeomorph.continuous) m d
 refine ⟨_, (n.mono sdiff_subset).compose (y.mono sdiff_subset), MapsTo.union k
     (fun x j => show z (g x) ∈ W by rw[n.apply_of_notMem _ (fun h => h.2 j)]; exact f j) ⟩

lemma Compression.union_of_overlap (a : Compression A L) (b : Compression B R) (e : A ∩ B ⊆ L)
    (f : A ∩ B ⊆ R) :
   Compression (A ∪ B) (L ∪ R) :=
   a.union_of_intermediate b L a.compactTarget .rfl e subset_union_left ((inter_subset_inter_left _ a.contained).trans f)

lemma Compression.iUnion_of_overlaps {ι : Type}[Finite ι] {S T : ι → Set E}
   (a :∀ i, Compression (S i) (T i))
   (d :∀ i j, i ≠ j → S i ∩ S j ⊆ T i) :
    Compression (⋃i, S i) (⋃i, T i) := by
 suffices q :∀ F : Set ι, F.Finite → Compression (⋃i ∈ F, S i) (⋃i ∈ F, T i) by simpa using q univ finite_univ
 intro F f; induction F, f using Finite.induction_on with
 | empty => simpa using Compression.refl (isCompact_empty (X := E))
 | @insert i F u _ w =>
   rw[biUnion_insert, biUnion_insert]
   apply (a i).union_of_overlap w
   · intro x k
     obtain ⟨j, s, v⟩ := mem_iUnion₂.mp k.2
     exact d i j (fun x => u (x ▸ s)) ⟨k.1, v⟩
   intro x k
   obtain ⟨j, s, v⟩ := mem_iUnion₂.mp k.2
   exact mem_iUnion₂.mpr ⟨j, s, d j i (fun x => u (x ▸ s)) ⟨v, k.1⟩⟩

theorem inessential_of_compression [FiniteDimensional ℝ E][Nontrivial E]
    (p : Compression A S) (b : HasGraphNeighborhood S)
    (h : HasInessentialNeighborhood U A) (n : IsConnected A) : Displaceable U A := by
   obtain ⟨W, o, t, v, q⟩ := h
   refine ⟨p.compactSource, t.trans v,?_⟩
   intro V m k
   obtain ⟨x, a⟩ := n.1
   have y := n.2.subset_connectedComponentIn a (subset_inter t k)
   have l : InessentialOpenSet U (connectedComponentIn (W ∩ V) x) :=
      ⟨q.restrict .rfl ((connectedComponentIn_subset _ _).trans inter_subset_left),
        (connectedComponentIn_subset _ _).trans (inter_subset_left.trans v),
        (o.inter m).connectedComponentIn, isPreconnected_connectedComponentIn⟩
   obtain ⟨L, c, z, s⟩ := b.exists_arc_cover l (y a) (p.contained.trans y)
   exact ⟨_, _, c, s.trans ((connectedComponentIn_subset _ _).trans inter_subset_right),
      fun _ w h => p.compresses m w (z.trans h) (sdiff_subset.trans k)⟩

end DifferentialTopology.Handles.SurfaceSpine

end

end

end OAI
