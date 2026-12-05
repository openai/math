module

public import OAI.AlgebraicTopology.AugmentedSingular.UnionInduction
public import OAI.AlgebraicTopology.PathDescent.LocalSections

/-! Transport in the local system of primitives extends a prescribed value over a simply connected space. -/

namespace OAI

@[expose] public section

/-!
# Connect pointwise torsors over a simply connected manifold

Locus of comparing two elements is open by representative/support control. No assumption about
orientability.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.LocalHomology
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex Suspension PathDescent
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X] [T2Space X]
 {K L M Ω U' : Set X} {n m : ℕ} {z : ChainGroup k X n}
 {x : X} {P : EuclideanAtlas X m}

abbrev toLocalHomology (hx : x ∈ K) : PrimitiveTorsor K z → PrimitiveTorsor {x} z :=
    restrictClass (singleton_subset_iff.mpr hx) _
omit [T2Space X] in
lemma toStalk_restrictClass {hx : x ∈ K} (p : K ⊆ L) (v : PrimitiveTorsor L z) :
    toLocalHomology hx (restrictClass p z v) = toLocalHomology (p hx) v := restrictClass_comp ..
omit [T2Space X] in
lemma toStalk_primitiveClass {hx : x ∈ K} {a} (h : IsPrimitive K z a) : toLocalHomology hx
    (primitiveClass h) = primitiveClass (h.trim (singleton_subset_iff.mpr hx)) := rfl

namespace OrientationPatch
variable (s : OrientationPatch k n K) (p : (chain k X).Cycle z)
include s p

def primitiveEquiv : k ≃ PrimitiveTorsor K z := by
 have Q : ∃ x, IsPrimitive K z x := relativeBoundary_iff_exists_primitive.mp (s.local_rank_one.vanishes_elsewhere n (by omega) ( (awayFrom k K).quotientMap.f z) (RelativeCycle.of p))
 exact ((primitiveEquivHomology Q.choose_spec).trans (Nonempty.some s.local_rank_one.rank_one).toEquiv).symm
omit [T2Space X] in
lemma bijective_toStalk (h : x ∈ K) : Bijective (toLocalHomology (z := z) h) := by
 obtain ⟨a, ha, r⟩ := exists_primitiveClass (s.primitiveEquiv p 0); exact bijective_restrictClass ha (singleton_subset_iff.mpr h) ((s.stalk_iso x h) _)
end OrientationPatch

lemma open_agreement {p : Ω ⊆ K} {q : U' ⊆ L} (o : IsOpen Ω) (v : IsOpen U')
    (a : PrimitiveTorsor K z) (b : PrimitiveTorsor L z) : IsOpen
    {x | ∃ (u : x ∈ Ω) (w : x ∈ U'), toLocalHomology (p u) a = toLocalHomology (q w) b} := by
  obtain ⟨a, ha, rfl⟩ := exists_primitiveClass a; obtain ⟨b, hb, rfl⟩ := exists_primitiveClass b
  apply isOpen_iff_mem_nhds.mpr; rintro x ⟨u, w, e⟩
  obtain ⟨M, H, D, Z⟩ := relativeBoundary_on_nhds (show (awayFrom k {x}).RelativeBoundary (a-b) from (primitiveClass_eq_iff (ha.trim (singleton_subset_iff.mpr (p u))) (hb.trim (singleton_subset_iff.mpr (q w)))).mp e)
  refine mem_of_superset (inter_mem (H.mem_nhds (D (mem_singleton _))) (inter_mem (o.mem_nhds u) (v.mem_nhds w))) ?_
  rintro x ⟨r, i, j⟩; exact ⟨i, j, (primitiveClass_eq_iff ..).mpr (Z.mono (complement_inclusion (singleton_subset_iff.mpr r)))⟩

-- choose *one* site per point
namespace EuclideanAtlas
variable (p : EuclideanAtlas X m)
def chart (x : X) := (p x).choose -- f
omit [T2Space X] in
lemma isOpenEmbedding_chart (x) : IsOpenEmbedding (chart p x) := (p x).choose_spec.1
def center (x) := ((p x).choose_spec.2).choose
omit [T2Space X] in
lemma chart_center (x : X) : chart p x (center p x) = x := ((p x).choose_spec.2).choose_spec
abbrev openPatch (x) := chart p x '' ball (center p x) 1
abbrev closedPatch (x) := chart p x '' closedBall (center p x) 1
omit [T2Space X] in
lemma mem_openPatch (x) : x ∈ openPatch p x :=
    ⟨center p x, mem_ball_self zero_lt_one, chart_center p x⟩
omit [T2Space X] in
lemma patch_subset (x : X) : openPatch p x ⊆ closedPatch p x := image_mono ball_subset_closedBall
lemma orientationPatch (x) : OrientationPatch k m (closedPatch p x) :=
    Frame.orientationPatch_image (p.isOpenEmbedding_chart _) (convex_closedBall ..) (isCompact_closedBall ..) ⟨_, mem_closedBall_self zero_le_one⟩
omit [T2Space X] in
lemma isOpen_patch (x) : IsOpen (openPatch p x) := (isOpenEmbedding_chart p x).isOpenMap _ isOpen_ball
variable (z' : ChainGroup k X m) (h : (chain k X).Cycle z')
def sectionGerms : LocalTrivializations (fun x => PrimitiveTorsor {x} z') k (openPatch p) where
 isOpen := isOpen_patch p
 isPathConnected x := (isPathConnected_ball (x := center p x) (by norm_num : (0 : ℝ)<1)).image (p.isOpenEmbedding_chart x).continuous
 cover x := ⟨x, p.mem_openPatch x⟩
 branch i x := ((p.orientationPatch i).primitiveEquiv h).trans (Equiv.ofBijective _ ((p.orientationPatch i).bijective_toStalk h (p.patch_subset i x.2)))
 isOpen_agreement i j a b := open_agreement (p := patch_subset p i) (q := patch_subset p j) (isOpen_patch p i) (isOpen_patch p j) ((p.orientationPatch i).primitiveEquiv h a) ((p.orientationPatch j).primitiveEquiv h b)
lemma sectionGerms_apply (i : X) (x : openPatch p i) (a) :
    (sectionGerms p z' h).branch i x a = toLocalHomology (p.patch_subset i x.2)
    ((p.orientationPatch i).primitiveEquiv h a) := rfl
end EuclideanAtlas

namespace Section
-- section patch from compact union
variable (u : ∀ x : X, PrimitiveTorsor {x} z)
abbrev RepresentableOn (L : Set X) :=
    ∃ a : PrimitiveTorsor L z, ∀ x (h : x ∈ L), u x = toLocalHomology h a
omit [T2Space X] in
lemma RepresentableOn.onSub {u : ∀ x : X, PrimitiveTorsor {x} z} (e : RepresentableOn u L)
    (p : K ⊆ L) : RepresentableOn u K :=
    ⟨restrictClass p _ e.choose, fun x h => (e.choose_spec x (p h)).trans (toStalk_restrictClass (hx := h) _ _).symm⟩
omit [T2Space X] in
lemma represented_empty : RepresentableOn u ∅ := by
  let Q : IsPrimitive (∅: Set X) z 0 := supported_compl_of_singletons (by simp)
  exact ⟨primitiveClass Q, fun _ h => False.elim h⟩
lemma union (A : IsCompact K) (B : IsCompact L) (p : LocallyDetectsBoundaries k n (K ∩ L))
    (a : RepresentableOn u K) (b : RepresentableOn u L) : RepresentableOn u (K ∪ L) := by
 obtain ⟨a, e⟩ := a; obtain ⟨b, w⟩ := b; obtain ⟨a, ha, rfl⟩ := exists_primitiveClass a; obtain ⟨b, hb, rfl⟩ := exists_primitiveClass b
 obtain ⟨c, hc, P, Q⟩ := glue_primitives A.isClosed B.isClosed ha hb (p _ (by omega) (fun x ⟨K, L⟩ =>
   (primitiveClass_eq_iff (ha.trim (singleton_subset_iff.mpr K)) (hb.trim (singleton_subset_iff.mpr L))).1 ((e x K).symm.trans (w x L))))
 refine ⟨primitiveClass hc, fun x h => ?_⟩
 rcases h with h|h
 · rw [e x h]; exact (primitiveClass_eq_iff .. |>.2 (P.mono (complement_inclusion (singleton_subset_iff.mpr h)))).symm
 rw [w x h]; exact (primitiveClass_eq_iff .. |>.2 (Q.mono (complement_inclusion (singleton_subset_iff.mpr h)))).symm

variable (P' : EuclideanAtlas X n)
-- use compactness globally; build section effective for only globally
lemma represented_globally [CompactSpace X]
    (h : ∀ x, RepresentableOn u (EuclideanAtlas.openPatch P' x)) : RepresentableOn u Set.univ := by
 classical
 choose f H R using fun x => P' x
 choose y s pos eq p using fun x => Frame.exists_patch_subset (H x) (R x) ((EuclideanAtlas.isOpen_patch P' x).mem_nhds (P'.mem_openPatch x))
 let V x := f x '' closedBall (y x) (s x)
 obtain ⟨r, hr⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (V x)) (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, (show x ∈ interior (V x) from mem_of_eq_of_mem (eq x).symm (Frame.center_mem_interior (H x) (pos x)))⟩)
 have W : ⋃ x ∈ r, V x = Set.univ := eq_univ_of_univ_subset (Subset.trans hr (iUnion₂_mono (fun i _ => interior_subset)))
 suffices h' : ∀ t : Finset X, RepresentableOn u (⋃ x ∈ t, V x) by rw [←W]; exact h' _
 have R (x : X) : IsCompact (V x) := (isCompact_closedBall ..).image (f x).continuous
 intro t; induction t using Finset.induction with
 | empty => simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]; exact represented_empty _
 | insert i t Q ih =>
    rw [Finset.set_biUnion_insert]; let o : IsCompact (⋃ x ∈ t, V x) := t.isCompact_biUnion (fun x _ => R x)
    exact union _ (R i) o (detects_compact P' ((R i).inter o)) ((h i).onSub (p i)) ih
end Section

lemma extends_stalk [SimplyConnectedSpace X] [CompactSpace X] (P : EuclideanAtlas X n)
    (h : (chain k X).Cycle z) (b : X) (w : PrimitiveTorsor {b} z) : ∃ a :
    PrimitiveTorsor Set.univ z, toLocalHomology (Set.mem_univ b) a = w := by
 obtain ⟨s, e, F⟩ := (EuclideanAtlas.sectionGerms P z h).exists_section b w
 have Q : Section.RepresentableOn s Set.univ := Section.represented_globally s P (fun x => by
   obtain ⟨c, P'⟩ := F x
   refine ⟨restrictClass (P.patch_subset _) _ ((P.orientationPatch x).primitiveEquiv h c), fun y hy => ?_⟩
   exact (P' ⟨y, hy⟩).trans (toStalk_restrictClass (hx := hy) _ _).symm)
 exact ⟨Q.choose, (Q.choose_spec b (Set.mem_univ b)).symm.trans e⟩
end AlgebraicTopology.AugmentedSingular.LocalHomology

end

end

end OAI
