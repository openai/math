module

public import OAI.DifferentialTopology.Handles.AttachmentCharts

/-! Choosing pairwise disjoint open neighborhoods of compact meridian supports. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma exists_disjoint_neighborhoods {X : Type}[TopologicalSpace X][T2Space X]
    {I : Type} [Finite I]
    {K : I → Set X}
    (c :∀ i, IsCompact (K i))
    (a : Pairwise (Disjoint on K)) :
    ∃ O : I → Set X, (∀ i, IsOpen (O i) ∧ K i ⊆ O i) ∧ Pairwise (Disjoint on O) := by
 have b : univ.PairwiseDisjoint (fun i => 𝓝ˢ (K i)) := fun _ _ _ _ n =>
    (SeparatedNhds.of_isCompact_isCompact (c _) (c _) (a n)).disjoint_nhdsSet
 obtain ⟨_, t, s⟩ := b.exists_mem_filter_basis finite_univ (fun _ => hasBasis_nhdsSet _)
 exact ⟨_, t, pairwise_univ.mp s⟩

variable {V W Y : Set complexTwoSpace} {S : Set (Set complexTwoSpace)}
variable {I : Type}

/-- A family of disjoint neighborhoods with compatible meridian supports and marked points. -/
structure SupportedFamily (V W : Set complexTwoSpace) (S : Set (Set complexTwoSpace))
    (L : I → Set complexTwoSpace)
     (x : I → complexTwoSpace) (Y : Set complexTwoSpace) (K O : I → Set complexTwoSpace) : Prop where
  obstacle_mem : Y ∈ S
  supports :∀ i, MeridianSupport V W (x i) (K i)
  regionSubset :∀ i, L i ⊆ O i
  supportSubset :∀ i, K i ⊆ O i
  regionsOpen :∀ i, IsOpen (O i)
  inessentialRegions :∀ i, HasInessentialNeighborhood V (O i)
  avoidsObstacles :∀ i, Disjoint (O i) Y
  disjointRegions : Pairwise (Disjoint on O)

variable {L : I → Set complexTwoSpace} {x : I → complexTwoSpace}
lemma HasFiniteDisjointSupports.exists_support_family [Finite I] (h : SupportConditions V W S)
    (p : HasFiniteDisjointSupports V W S (regularLocus W))
    (f:∀i,x i∈regularLocus W ∧ x i∈L i ∧ IsCompact (L i) ∧ HasInessentialNeighborhood V (L i) ∧ L i⊆W)
    (a : Pairwise (Disjoint on L)) :
    ∃ Y K O, SupportedFamily V W S L x Y K O := by
 obtain ⟨Y, s, K, b⟩ := p _ (finite_range x) (range_subset_iff.mpr fun i => (f i).1)
 have t i := b.supports (x i) (mem_range_self _)
 let F i:=L i ∪ K (x i)
 have r (i) : HasInessentialNeighborhood V (F i) := (t i).union_inessential (f i).2.2.2.2 (f i).2.2.1 (f i).2.2.2.1
 have d : Pairwise (fun i j => Disjoint (K (x i)) (L j)) := by
   refine fun i j n => disjoint_left.mpr fun _ g l => disjoint_left.mp (a n) (f i).2.1 ?_
   have w := mem_singleton_iff.mp ((t i).intersectionSubset ⟨g, (f j).2.2.2.2 l⟩)
   exact w ▸ l
 have u := h.complementsOpen _ s
 have l i : F i ⊆ V\Y := subset_sdiff.mpr ⟨(r i).subset_ambient, disjoint_union_left.mpr
    ⟨(h.disjoint _ s).mono_left (f i).2.2.2.2, b.avoids _ (mem_range_self _)⟩⟩
 obtain ⟨N, g, y⟩ := exists_disjoint_neighborhoods (K := F) (fun i => (f i).2.2.1.union (t i).compact)
     (fun {i j} n => disjoint_union_left.mpr
       ⟨disjoint_union_right.mpr ⟨a n, (d (Ne.symm n)).symm⟩,
        disjoint_union_right.mpr ⟨d n, b.disjoint (mem_range_self _) (mem_range_self _)
         (fun w => disjoint_left.mp (a n) (w ▸ (f i).2.1) (f j).2.1)⟩⟩)
 choose O c z k v q using fun i : I => (r i).local ((g i).1.inter u) (subset_inter (g i).2 (l i))
 exact ⟨Y, _, O, s, t, fun _ => subset_union_left.trans (k _), fun _ => subset_union_right.trans (k _), z,
    (fun i => ⟨_, z i, Subset.rfl, v i, q i⟩), (fun i => disjoint_left.mpr fun _ h => (c _ h).2.2),
    fun {_ _} n => (y n).mono ((c _).trans inter_subset_left) ((c _).trans inter_subset_left)⟩

namespace TowerFamily

variable {G : TowerFamily I V} {d : G.Terminal → ambientSelfMap}

/-- A family of disjoint meridian supports keeping a marked point on each collar. -/
structure CrossingResolution (G : TowerFamily I V) (d : G.Terminal → ambientSelfMap)
    (Y : Set complexTwoSpace) where
  charts :∀ b : G.Crossing d, CrossingChart G d b.val
  shifts : G.Crossing d → ℝ
  admissible :∀ b, (charts b).AdmissibleShift (shifts b)
  regions : G.Crossing d → Set complexTwoSpace
  supports : G.Crossing d → Set complexTwoSpace
  supportAt :∀ b, MeridianSupport V (G.cappedSupport d) ((charts b).chart (transversePoint (shifts b))) (supports b)
  segmentSubset :∀ b, (charts b).segment (shifts b) ⊆ regions b
  supportSubset :∀ b, supports b ⊆ regions b
  regionsOpen :∀ b, IsOpen (regions b)
  inessentialRegions :∀ b, HasInessentialNeighborhood V (regions b)
  avoidsObstacles :∀ b, Disjoint (regions b) Y
  disjointRegions : Pairwise (Disjoint on regions)
  retained : ∀ i : I, ∃ x ∈ (G i).collar.interiorSupport, ∃ T, MeridianSupport V (G.cappedSupport d) x T ∧
            (∀ b, Disjoint T (regions b)) ∧ Disjoint T Y

lemma TerminalDisks.exists_meridian_family [Finite I] (m : G.TerminalDisks d)
    (h : SupportConditions V (G.cappedSupport d) S)
    (p : HasFiniteDisjointSupports V (G.cappedSupport d) S (regularLocus (G.cappedSupport d))) :
    ∃ Y ∈ S, Nonempty (CrossingResolution G d Y) := by
 have : Finite (G.Crossing d) := m.fin.to_subtype
 let C (b : G.Crossing d) := Classical.choice (m.exists_crossingChart h.ambientOpen b)
 obtain ⟨U, u, a⟩ := exists_disjoint_neighborhoods (I := G.Crossing d) (K := fun b => {b.val}) (fun _ => isCompact_singleton)
    (fun _ _ j => disjoint_singleton.mpr (mt Subtype.ext j))

 choose s z v using fun b => (C b).exists_short_segment ((u b).1.mem_nhds ((u b).2 rfl))
    (h.ambientOpen.mem_nhds b.property.2.1)
 choose y w using fun i => ((G i).collar.outer 1).exists
 have e i : y i ∈ (G i).support := (G i).collarAgreement (w i).1
 let x := Sum.elim y (fun b => (C b).chart (transversePoint (s b)))
 let L := Sum.elim (fun i => ({y i} : Set _)) (fun b => (C b).segment (s b))
 have f(j):x j∈regularLocus (G.cappedSupport d) ∧ x j∈L j ∧ IsCompact (L j) ∧ HasInessentialNeighborhood V (L j) ∧ L j⊆G.cappedSupport d:=by
    cases j with
    | inl i => exact ⟨m.propagates.collar_subset_regularLocus i (w i), rfl, isCompact_singleton,
          inessentialNeighborhood_singleton h.ambientOpen ((G i).support_subset_ambient (e i)), singleton_subset_iff.mpr (Or.inl (G.wall _ (e i)))⟩
    | inr b => exact ⟨(z b).regularLocus, (C b).endpoint_mem_segment _, (z b).compact_segment, (z b).hasInessentialNeighborhood, (z b).segment_subset⟩
 have g i : L (.inl i) ⊆ (G i).support := singleton_subset_iff.mpr (e _)
 have d : Pairwise (Disjoint on L) := by
   rintro (i|i) (j|j) n
   · exact (m.disjoint (mt (congr_arg Sum.inl) n)).mono (g _) (g _)
   · exact (z j).segment_disjoint.symm.mono_left ((g i).trans (G.wall i))
   · exact (z i).segment_disjoint.mono_right ((g j).trans (G.wall j))
   exact (a (mt (congr_arg Sum.inr) n)).mono (v _) (v _)
 obtain ⟨Y, K, O, r⟩ := p.exists_support_family h f d
 refine ⟨Y, r.obstacle_mem, ⟨⟨C, s, z, O ∘ Sum.inr, K ∘ Sum.inr,
    fun i => r.supports (.inr i), fun i => r.regionSubset (.inr i), fun _ => r.supportSubset _, fun _ => r.regionsOpen _,
    fun _ => r.inessentialRegions _, fun _ => r.avoidsObstacles _, fun {_ _} n => r.disjointRegions (mt Sum.inr.inj n),?_⟩⟩⟩
 intro i
 exact ⟨y i, w i, _, r.supports (.inl i),
    fun j => (r.disjointRegions (show Sum.inl i ≠ Sum.inr j from nofun)).mono_left (r.supportSubset _),
    (r.avoidsObstacles _).mono_left (r.supportSubset _)⟩

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
