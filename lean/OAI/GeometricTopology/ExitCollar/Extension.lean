module

public import OAI.GeometricTopology.TorusReplacement.Markings

/-! Extend a boundary identification over collars of the child tori. -/

namespace OAI

@[expose] public section

/-! Collars around the exits cover the annuli between the original and restricted model tori. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology
open TorusSubdivision TorusEmbedding TorusCompression _root_.OAI.GeometricTopology.Shrinking
variable {ι : Type} [Finite ι] {p : TorusParametrization}

abbrev cutAttachingMaps (a : Cut p ι) : AttachingMaps ι ComplexPlanePair where
  boundarySet := a.boundary
  outerMap x y := radialPoint p x y 1
  innerMaps i x y := radialPoint (a.childEmbeddings i) x y 1

abbrev upperHalfInterval := Icc ((1 : ℝ)/2) 1

structure ExitCollar (a : Cut p ι) where
  collarBase : Set ComplexPlanePair
  boundary_subset : a.boundary ⊆ collarBase
  ledge i : attachingImage (a.childEmbeddings i) ⊆ collarBase
  shade i : Disjoint ((a.childEmbeddings i) '' TorusEmbedding.openFiberTorus) a.boundary
  collarMap : ComplexPlanePair×ℝ → ComplexPlanePair
  continuousOn : ContinuousOn collarMap (collarBase ×ˢ upperHalfInterval)
  injOn : InjOn collarMap (collarBase ×ˢ upperHalfInterval)
  mapsInto : MapsTo collarMap (collarBase ×ˢ upperHalfInterval) a.K
  identity_at_one :∀ b ∈ collarBase, collarMap (b, 1) = b
  wing i :∀ t ∈ collarBase ×ˢ upperHalfInterval, collarMap t ∈ attachingImage (a.childEmbeddings i) → t.2 = 1
  radial_on_attachment :∀ x y t, t ∈ upperHalfInterval → collarMap (radialPoint p x y 1, t) = radialPoint p x y t
  attachment_preimage :∀ v ∈ collarBase ×ˢ upperHalfInterval, collarMap v ∈ attachingImage p → ∃ x y, v.1 = radialPoint p x y 1

namespace ExitCollar
variable {a : Cut p ι} (k : ExitCollar a)
abbrev circleCoordinates (w : SquareBoundary) := circleCoord (circleEquiv w)

lemma noon_us {x} (u : x ∈ upperHalfInterval) : x ∈ Ioc 0 1 := ⟨lt_of_lt_of_le (by norm_num) u.1, u.2⟩
lemma noon_one : (1 : ℝ) ∈ upperHalfInterval := ⟨by norm_num, le_rfl⟩

@[fun_prop] lemma continuous_circleCoordinates : Continuous circleCoordinates :=
 continuous_subtype_val.comp circleEquiv.continuous
lemma tick_inj : Injective circleCoordinates := Subtype.val_injective.comp circleEquiv.injective

variable {r t b e : ℝ}
attribute [local simp] circleCoord_norm

lemma mem_attachingSet (x y : SquareBoundary) (u : r ∈ upperHalfInterval) : polarPoint
    (circleEquiv x) (circleEquiv y) r ∈ TorusEmbedding.solidTorus 1 := by
 simp [polarPoint, abs_of_pos (noon_us u).1, u.2]

lemma radialPoint_mem_attachment (p : TorusParametrization) (x y : SquareBoundary)
    (u : r ∈ upperHalfInterval) : radialPoint p x y r ∈ attachingImage p :=
 ⟨_, mem_attachingSet x y u, rfl⟩

lemma coordinates_injective {q : TorusParametrization} {x y z w : SquareBoundary}
    (v : r ∈ upperHalfInterval) (u : t ∈ upperHalfInterval)
     (d : radialPoint q x y r = radialPoint q z w t) : x = z ∧ y = w ∧ r = t := by
 obtain ⟨h, g⟩ := Prod.ext_iff.mp (q.smooth_embedding.inj (mem_attachingSet x y v) (mem_attachingSet z w u) d)
 change r • circleCoord (circleEquiv y) = t • circleCoord (circleEquiv w) at g
 have j := congrArg Norm.norm g
 rw[norm_smul_of_nonneg (noon_us v).1.le, norm_smul_of_nonneg (noon_us u).1.le,
     circleCoord_norm, circleCoord_norm, mul_one, mul_one] at j
 subst t
 exact ⟨tick_inj h, tick_inj (smul_right_injective _ (noon_us v).1.ne' g), rfl⟩

lemma mem_boundaryTorus (x y : SquareBoundary) :
    (circlePoint x, y) ∈ TorusSubdivision.boundaryTorus := (TorusSubdivision.mem_boundaryTorus _).mpr (norm_ring x)

-- b radial mixing param from marker inwards
abbrev left (r b : ℝ) := 1-b*(1-r)
abbrev right (r b : ℝ) := 1-(1-b)*(1-r)

abbrev unitHeight := Icc (0 : ℝ) 1
lemma mem_heightInterval (v : r ∈ upperHalfInterval) (u : b ∈ unitHeight) :
    left r b ∈ upperHalfInterval := by
 unfold left
 constructor <;> nlinarith[v.1, v.2, u.1, u.2]
lemma mem_heightInterval' (v : r ∈ upperHalfInterval) (u : b ∈ unitHeight) :
    right r b ∈ upperHalfInterval := by
 exact mem_heightInterval v (b := 1-b) ⟨by linarith[u.2], by linarith[u.1]⟩

abbrev annularRadius (b : ℝ) := 1-b/2
lemma annularRadius_mem (u : b ∈ unitHeight) : annularRadius b ∈ upperHalfInterval :=
    ⟨by dsimp[annularRadius]; linarith[u.2], by dsimp[annularRadius]; linarith[u.1]⟩

abbrev annularMap (x y : SquareBoundary) (b : ℝ) : OpenSolidTorus :=
    (annularRadius b • circlePoint x, y)
lemma annularMap_len (x y) (d : b ∈ unitHeight) : ‖(annularMap x y b).1‖= annularRadius b := by
 dsimp only [annularMap]; rw[norm_smul_of_nonneg (noon_us (annularRadius_mem d)).1.le, norm_ring, mul_one]
lemma annularMap_flap (x y) (d : b ∈ unitHeight) :
    annularMap x y b ∈ TorusReplacement.annularCollar :=
    (TorusReplacement.mem_annularCollar _).mpr ((annularMap_len x y d).symm ▸ annularRadius_mem d)
-- unfolding hem b rewriting wrong
lemma annularMap_inj {x y z w : SquareBoundary} (a : b ∈ unitHeight) (d : t ∈ unitHeight)
    (v : annularMap x y b = annularMap z w t) : x = z ∧ y = w ∧ b = t := by
 obtain ⟨f, s⟩ := Prod.ext_iff.mp v
 have q := annularMap_len x y a
 rw[v, annularMap_len _ _ d] at q
 obtain rfl : b = t := by unfold annularRadius at q; linarith
 exact ⟨injective_circlePoint (smul_right_injective _ (noon_us (annularRadius_mem a)).1.ne' f), s, rfl⟩

abbrev CollarCoordinates := SquareBoundary×SquareBoundary×ℝ
abbrev coordinateDomain : Set CollarCoordinates := univ ×ˢ univ ×ˢ unitHeight
abbrev annularChart (z : CollarCoordinates) := annularMap z.1 z.2.1 z.2.2
lemma annularMap_pack : annularChart '' coordinateDomain = TorusReplacement.annularCollar := by
 apply Subset.antisymm
 · rintro _ ⟨⟨x, y, b⟩, ⟨-, -, d⟩, rfl⟩
   exact annularMap_flap x y d
 rintro ⟨m, y⟩ u
 have v : ‖m‖ ∈ upperHalfInterval := (TorusReplacement.mem_annularCollar _).mp u
 let w := norm_pos_iff.mp (noon_us v).1
 let x := boundaryEquivSphere.symm (RadialCoordinates.direction w)
 have pa : m =‖m‖ • circlePoint x := RadialCoordinates.show_dir w
 let t := 2*(1-‖m‖)
 exact ⟨(x, y, t), ⟨mem_univ _, mem_univ _,
    ⟨by dsimp[t]; linarith[v.2], by dsimp[t]; linarith[v.1]⟩⟩,
   Prod.ext
    (Eq.trans (congrArg (· • circlePoint x) (show annularRadius t = ‖m‖ by dsimp [annularRadius, t]; ring)) pa.symm) rfl⟩

@[fun_prop] lemma continuous_annularChart : Continuous annularChart := by unfold annularChart annularMap annularRadius; fun_prop

-- before h
abbrev collarPoint (i : ι) (x y : SquareBoundary) (b r : ℝ) : ComplexPlanePair×ℝ :=
     (radialPoint (a.childEmbeddings i) x y (left r b), right r b)
-- issue a explicit
abbrev ambientChart (a : Cut p ι) (i : ι) (z : CollarCoordinates×ℝ) : ComplexPlanePair×ℝ :=
   collarPoint (a := a) i z.1.1 z.1.2.1 z.1.2.2 z.2

omit [Finite ι] in
lemma ambientChart_cont (i : ι) : ContinuousOn (ambientChart a i)
    (coordinateDomain ×ˢ upperHalfInterval) := by
 apply ContinuousOn.prodMk
 · apply (a.childEmbeddings i).smooth_embedding.cont.comp'
   · change ContinuousOn (fun z : CollarCoordinates×ℝ => (circleCoordinates z.1.1, left z.2 z.1.2.2 • circleCoordinates z.1.2.1)) _
     unfold left; fun_prop
   intro z u; exact mem_attachingSet _ _ (mem_heightInterval u.2 u.1.2.2)
 unfold right; fun_prop

variable (i : ι)
omit [Finite ι] in
lemma collarPoint_mem (x y) (d : b ∈ unitHeight) (t : r ∈ upperHalfInterval) :
    (collarPoint (a := a) i x y b r).1 ∈ attachingImage (a.childEmbeddings i) :=
 radialPoint_mem_attachment (a.childEmbeddings i) x y (mem_heightInterval t d)
omit [Finite ι] in
lemma mapsTo_collar : MapsTo (ambientChart a i) (coordinateDomain ×ˢ upperHalfInterval) (k.collarBase ×ˢ upperHalfInterval) := fun _ u =>
   ⟨k.ledge _ (collarPoint_mem _ _ _ u.1.2.2 u.2), mem_heightInterval' u.2 u.1.2.2⟩

omit [Finite ι] in
lemma ambientChart_inj {B : Set ℝ} (d : B ⊆ Ico (1/2) 1) :
  InjOn (ambientChart a i) (coordinateDomain ×ˢ B) := by
 rintro ⟨⟨x, y, b⟩, r⟩ ⟨⟨-, -, l⟩, m⟩ ⟨⟨z, w, t⟩, s⟩ ⟨⟨-, -, u⟩, n⟩ eq
 obtain ⟨j, g⟩ := Prod.ext_iff.mp eq
 obtain ⟨rfl, rfl, f⟩ := coordinates_injective (mem_heightInterval (Ico_subset_Icc_self (d m)) l)
                            (mem_heightInterval (Ico_subset_Icc_self (d n)) u) j
 change right r b = right s t at g
 unfold left at f; unfold right at g
 obtain rfl : r = s := by linarith
 obtain rfl : b = t := by nlinarith [(d n).2]
 rfl

variable (C : TorusReplacement ι)

section stitching
variable {B : Set ℝ} (d : B ⊆ Ico (1/2) 1) (u : IsCompact B)
lemma subset_heightInterval (d : B ⊆ Ico (1/2) 1) : B ⊆ upperHalfInterval :=
    d.trans Ico_subset_Icc_self

abbrev restrictedCoordinates := coordinateDomain ×ˢ B
lemma wide_compact : IsCompact coordinateDomain :=
 isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)

lemma annularChart_inj : InjOn annularChart coordinateDomain := by
 rintro ⟨x, y, b⟩ ⟨-, -, l⟩ ⟨z, w, t⟩ ⟨-, -, u⟩ v
 obtain ⟨rfl, rfl, rfl⟩ := annularMap_inj l u v
 rfl

abbrev source (i : ι) : CollarCoordinates×ℝ → OpenSolidTorus×ℝ := Prod.map (C.e i ∘ annularChart) id

lemma annularChart_solid : MapsTo annularChart coordinateDomain solid :=
 mapsTo_iff_image_subset.mpr (by rw [annularMap_pack]; exact TorusReplacement.collar_sub)

def localGraph : CompactGraph ((C.e i '' TorusReplacement.annularCollar) ×ˢ B)
    (ambientChart a i '' (coordinateDomain ×ˢ B)) := CompactGraph.ofImages
 (wide_compact.prod u)
 (source C i) (ambientChart a i)
 ((C.cont i).comp continuous_annularChart.continuousOn annularChart_solid |>.prodMap continuous_id.continuousOn)
 ((ambientChart_cont i).mono (Set.prod_mono_right (subset_heightInterval d)))
 (by rw[source, prodMap_image_prod, image_comp, annularMap_pack, image_id])
 rfl
 (fun _ v _ w =>
   (((C.inj i).comp annularChart_inj annularChart_solid).prodMap (injOn_id B)).eq_iff v w |>.trans
     (((ambientChart_inj _ d).eq_iff v w)).symm)

variable (a)
omit [Finite ι] in
lemma mem_child_attachment (z : CollarCoordinates×ℝ)
    (h : z ∈ coordinateDomain ×ˢ upperHalfInterval) : (ambientChart a i z).1 ∈ attachingImage
    (a.childEmbeddings i) :=
 collarPoint_mem _ _ _ h.1.2.2 h.2

omit [Finite ι] in
lemma tabs_ok (j : ι) :
    CompactGraph.Agrees (localGraph (a := a) i C d u) (localGraph (a := a) j C d u) := by
 by_cases n : i = j
 · subst j; intro; intros; exact (localGraph i C d u).injective_iff (by assumption) (by assumption)

 rintro _ _ _ _ ⟨m, b, rfl, rfl⟩ ⟨v, e, rfl, rfl⟩
 constructor
 · intro t; exact (n (C.jointly_injective i (annularChart_solid b.1) (annularChart_solid e.1) (Prod.ext_iff.mp t).1).1).elim
 intro t
 exact (disjoint_left.mp (a.disjoint_roots n)
     (congrArg Prod.fst t ▸ mem_child_attachment a i _ ⟨b.1, subset_heightInterval d b.2⟩)
     (mem_child_attachment a j _ ⟨e.1, subset_heightInterval d e.2⟩)).elim

abbrev collarImages (a : Cut p ι) (B : Set ℝ) :=⋃i, ambientChart a i '' (coordinateDomain ×ˢ B)

def collarGraphs : CompactGraph ((⋃i, C.e i '' TorusReplacement.annularCollar) ×ˢ B)
    (collarImages a B) :=
 (CompactGraph.glueFamily finite_univ (fun i => localGraph (a := a) i C d u) (fun i _ j _ => tabs_ok ..)).cast
   (by simp [iUnion_prod_const]) (by simp [collarImages])

variable {a C}
abbrev initialIdentification (P : CompactGraph C.drilledTorus a.boundary) :=
      P.prod (CompactGraph.refl u)

variable (P : CompactGraph C.drilledTorus a.boundary)
  (q :∀ (i : ι) (x y : SquareBoundary), P.rel (C.e i (circlePoint x, y)) (radialPoint (a.childEmbeddings i) x y 1))

@[simp] lemma annularMap_zero (x y) : annularMap x y 0 = (circlePoint x, y) := by simp [annularMap, annularRadius]
lemma annularMap_one (x y) : annularMap x y 1 = ((1/2 : ℝ) • circlePoint x, y) :=
  Prod.ext (congrArg (· • circlePoint x) (show annularRadius 1 = 1/2 by dsimp[annularRadius]; norm_num)) rfl
omit [Finite ι] in
@[simp] lemma fold_zero (x y r) :
    collarPoint (a := a) i x y 0 r = (radialPoint (a.childEmbeddings i) x y 1, r) := by simp [collarPoint, left, right]
omit [Finite ι] in
lemma fold_one (x y r) :
    collarPoint (a := a) i x y 1 r = (radialPoint (a.childEmbeddings i) x y r, 1) := by simp[collarPoint, left, right]

include q k in
lemma compatible_identifications :
   (initialIdentification u P).Agrees (collarGraphs a C d u) := by
 rintro m l _ _ e ⟨j,-, ⟨⟨x, y, b⟩, r⟩, ⟨⟨-, -, v⟩, t⟩, rfl, rfl⟩
 change _ = (C.e j (annularMap x y b), r) ↔ _ = collarPoint j x y b r
 have g (h : b = 0) : (initialIdentification u P).rel (C.e j (annularMap x y b), r) (collarPoint (a := a) j x y b r) := by
   rw[h, annularMap_zero, fold_zero]
   exact ⟨q .., CompactGraph.refl_iff.mpr ⟨t, rfl⟩⟩

 by_cases h : b = 0
 · exact (initialIdentification u P).injective_iff e (g h)
 constructor
 · rintro rfl
   have m := (C.mem_drilledTorus_iff j (TorusReplacement.collar_sub (annularMap_flap x y v))).mp ((initialIdentification u P).mem_source e).1
   apply False.elim ∘ h
   have t := (annularMap_len x y v).symm.trans ((TorusSubdivision.mem_boundaryTorus _).mp m)
   unfold annularRadius at t; linarith

 rintro rfl
 have w : left r b<1 := sub_lt_self _ (mul_pos (lt_of_le_of_ne v.1 (Ne.symm h)) (by linarith[(d t).2]))
 exact (disjoint_left.mp (k.shade j)
      (mem_image_of_mem _ (solidTorus_needle ⟨(noon_us (mem_heightInterval (subset_heightInterval d t) v)).1, w⟩))
      ((initialIdentification u P).mem_target e).1).elim

abbrev collaredBoundary (a : Cut p ι) (B : Set ℝ) := a.boundary ×ˢ B ∪ collarImages a B
include d in
omit [Finite ι] in
lemma collaredBoundary_subset : collaredBoundary a B ⊆ k.collarBase ×ˢ upperHalfInterval := by
 apply union_subset (prod_mono k.boundary_subset (subset_heightInterval d))
 apply iUnion_subset
 rintro i _ ⟨_, b, rfl⟩
 exact k.mapsTo_collar _ ⟨b.1, subset_heightInterval d b.2⟩

def extendedGraph (q :∀ (i : ι) (x y : SquareBoundary), P.rel (C.e i (circlePoint x, y)) (radialPoint (a.childEmbeddings i) x y 1)) :
    CompactGraph (C.restrictedTori.drilledTorus ×ˢ B) (collaredBoundary a B) :=
  ((initialIdentification u P).glueUnion _ (compatible_identifications k d u P q)).cast (by rw[C.narrow_drilledTorus, union_prod]) rfl

include d
omit [Finite ι] in
lemma exists_radialPoint {x : ComplexPlanePair} (t : x ∈ k.collarMap '' collaredBoundary a B)
    (h : x ∈ attachingImage p) :
    ∃ s ∈ B,∃ b y, x = radialPoint p b y s := by
 obtain ⟨v, w, rfl⟩ := t
 obtain ⟨x, y, r⟩ := k.attachment_preimage v (k.collaredBoundary_subset d w) h
 have lot : v.2 ∈ B := by
   rcases w with m|m
   · exact m.2
   obtain ⟨j, q, e, rfl⟩ := mem_iUnion.mp m
   exact (disjoint_left.mp (a.flavor j)
       (r.symm ▸ radialPoint_mem_attachment p x y noon_one) (mem_child_attachment _ _ _ ⟨e.1, subset_heightInterval d e.2⟩)).elim
 refine ⟨_, lot, x, y,?_⟩
 refine Eq.trans ?_ (k.radial_on_attachment x y _ (subset_heightInterval d lot))
 exact congrArg k.collarMap (Prod.ext r rfl)

omit [Finite ι] in
lemma exists_radialPoint' (i : ι) {x : ComplexPlanePair}
    (t : x ∈ k.collarMap '' collaredBoundary a B) (h : x ∈ attachingImage (a.childEmbeddings i)) :
    ∃ s ∈ B,∃ b y, x = radialPoint (a.childEmbeddings i) b y s := by
 obtain ⟨⟨v, q⟩, w, rfl⟩ := t
 obtain rfl : q = 1 := k.wing i _ (k.collaredBoundary_subset d w) h
 rw[k.identity_at_one _ (k.collaredBoundary_subset d w).1] at h ⊢
 rcases w with m|m
 · exact (lt_irrefl _ (d m.2).2).elim
 obtain ⟨j, ⟨⟨x, y, b⟩, s⟩, ⟨f, g⟩, r⟩ := mem_iUnion.mp m

 obtain rfl : i = j := Classical.byContradiction fun n => disjoint_left.mp (a.disjoint_roots n) h
     (congrArg Prod.fst r ▸ mem_child_attachment a j _ ⟨f, subset_heightInterval d g⟩)
 obtain rfl : b = 1 := by
   have l : right s b = 1 := congrArg Prod.snd r
   unfold right at l
   nlinarith [(d g).2, f.2.2.2]

 exact ⟨s, g, x, y, congrArg Prod.fst (r.symm.trans (fold_one _ _ _ _))⟩

end stitching

section Score
variable {C} {T : HeightInterval} (d : RadiusProfile T)
variable (q : ExactReplacement (cutAttachingMaps a) C) (v : 1/2 ≤ d.r T.a)
include q k v in
lemma exists_realization :∃ x :
    Cut.Realization C.restrictedTori d a, x.patch = k.collarMap '' collaredBoundary a
    (d.r '' T.closedInterval) := by
 obtain ⟨P, w, e⟩ := q.exists_marked_correspondence
 change ∀ i x y, P.rel (C.e i (circlePoint x, y)) (radialPoint (a.childEmbeddings i) x y 1) at e
 let B := d.r '' T.closedInterval
 have u : IsCompact B := isCompact_Icc.image_of_continuousOn d.continuousOn
 have t : B ⊆ Ico (1/2) 1 := by
   rintro _ ⟨s, r, rfl⟩
   exact ⟨v.trans (d.strictMonoOn.monotoneOn T.low r r.1), (d.strictMonoOn.monotoneOn r T.high r.2).trans_lt d.bound⟩

 let climb : CompactGraph (C.restrictedTori.drilledTorus ×ˢ T.closedInterval) (C.restrictedTori.drilledTorus ×ˢ B) :=
     (CompactGraph.refl C.restrictedTori.floor_compact).prod
       (CompactGraph.ofInjection isCompact_Icc d.r d.continuousOn rfl d.strictMonoOn.injOn)
 let s := k.extendedGraph t u P e
 let down : CompactGraph (collaredBoundary a B) (k.collarMap '' collaredBoundary a B) :=
    CompactGraph.ofInjection s.ran_compact k.collarMap (k.continuousOn.mono (k.collaredBoundary_subset t)) rfl (k.injOn.mono (k.collaredBoundary_subset t))

 refine ⟨⟨_, mapsTo_iff_image_subset.mp (k.mapsInto.mono_left (k.collaredBoundary_subset t)),
       climb.trans (s.trans down),?_,?_,?_,?_⟩, rfl⟩
 · intro x y r b
   have i : d.r r ∈ B := mem_image_of_mem _ b
   have g : s.rel ((circlePoint x, y), d.r r) (radialPoint p x y 1, d.r r) :=
       Or.inl ⟨w x y, CompactGraph.refl_iff.mpr ⟨i, rfl⟩⟩
   exact ⟨(_, d.r r), ⟨CompactGraph.refl_iff.mpr ⟨(s.mem_source g).1, rfl⟩, CompactGraph.ofInjection_iff.mpr ⟨b, rfl⟩⟩, _,
         g, CompactGraph.ofInjection_iff.mpr ⟨s.mem_target g, k.radial_on_attachment _ _ _ (subset_heightInterval t i)⟩⟩
 · intro j x y r b
   have i : d.r r ∈ B := mem_image_of_mem _ b
   have g : s.rel ((C.restrictedTori.charts j).e (circlePoint x, y), d.r r)
                 (radialPoint (a.childEmbeddings j) x y (d.r r), 1) :=
      Or.inr ⟨j, mem_univ j, ((x, y, 1), d.r r),
        ⟨⟨mem_univ _, mem_univ _, ⟨zero_le_one, le_rfl⟩⟩, i⟩,
        Prod.ext ((congrArg _ (annularMap_one x y)).trans (C.restrictedChart_apply _ _ (boundaryTorus_sub (mem_boundaryTorus _ _))).symm) rfl,
        fold_one _ _ _ _⟩
   exact ⟨(_, d.r r), ⟨CompactGraph.refl_iff.mpr ⟨(s.mem_source g).1, rfl⟩, CompactGraph.ofInjection_iff.mpr ⟨b, rfl⟩⟩, _,
         g, CompactGraph.ofInjection_iff.mpr ⟨s.mem_target g, k.identity_at_one _ ((k.collaredBoundary_subset t (s.mem_target g)).1)⟩⟩

 · intro y h
   obtain ⟨_, ⟨r, m, rfl⟩, z, b, e'⟩ := k.exists_radialPoint t h.1 h.2
   exact ⟨_, _, _, m, e'⟩
 intro i y h
 obtain ⟨_, ⟨r, m, rfl⟩, z, b, e'⟩ := k.exists_radialPoint' t i h.1 h.2
 exact ⟨_, _, _, m, e'⟩
end Score

-- tending uniformly at r=1
lemma eventually_mapsTo {X : Type}[TopologicalSpace X]
  {W : Set X} {g : X×ℝ → ComplexPlanePair} {V : Set ComplexPlanePair}
  (u : IsCompact W) (h : ContinuousOn g (W ×ˢ upperHalfInterval)) (o : IsOpen V)
  (d :∀ x ∈ W, g (x, 1) ∈ V) :
  ∀ᶠ t in 𝓝[<] 1, MapsTo g (W×ˢIco t 1) V:=by
 obtain ⟨n, m, l⟩ := _root_.continuousOn_iff'.mp h _ o
 have b : W ×ˢ ({1} : Set ℝ) ⊆ n := by
   rintro ⟨x, _⟩ ⟨p, q⟩; obtain rfl := mem_singleton_iff.mp q
   exact (l.le (show (x, 1) ∈ _ from ⟨d x p, p, noon_one⟩)).1
 obtain ⟨_, y,-, i, w, F, H⟩ := generalized_tube_lemma u isCompact_singleton m b
 obtain ⟨L, z, j⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (mem_nhdsWithin_of_mem_nhds (i.mem_nhds (F (mem_singleton _))))
 filter_upwards [Ico_mem_nhdsLT z, Ico_mem_nhdsLT (by norm_num : (1 : ℝ)/2<1)] with e E G
 exact fun a c => (l.ge ⟨H ⟨w c.1, j ⟨E.1.trans c.2.1, c.2.2⟩⟩,
    c.1, G.1.trans c.2.1, c.2.2.le⟩).1

include k in
theorem realizable (q : ExactReplacement (cutAttachingMaps a) C) : a.Realizable C.restrictedTori := by
 intro V o d
 have J := eventually_mapsTo a.compact_boundary (k.continuousOn.mono (prod_mono_left k.boundary_subset))
    o (by intro x m; rw[k.identity_at_one x (k.boundary_subset m)]; exact d m)
 have G (i:ι):∀ᶠ t in 𝓝[<] 1, MapsTo (k.collarMap ∘ ambientChart a i) (coordinateDomain×ˢIco t 1) V:=by
    refine eventually_mapsTo wide_compact (k.continuousOn.comp (ambientChart_cont i) (k.mapsTo_collar i)) o ?_
    rintro ⟨x, y, b⟩ u
    have w := d (q.exists_marked_correspondence.choose.mem_target (q.exists_marked_correspondence.choose_spec.2 i x y))
    rw[comp_apply]
    simpa only [ambientChart, collarPoint, right, left, sub_self, mul_zero, sub_zero, k.identity_at_one _ (k.ledge i (radialPoint_mem_attachment _ x y noon_one))] using w

 filter_upwards [J, eventually_all.mpr G, Ico_mem_nhdsLT (by norm_num : (1 : ℝ)/2<1)]
     with ε r w t
 intro T h l
 obtain ⟨x, e⟩ := k.exists_realization h q (t.1.trans l.le)
 refine ⟨x, e ▸ ?_⟩

 have Z : h.r '' T.closedInterval ⊆ Ico ε 1 := by
   rintro _ ⟨s, f, rfl⟩
   exact ⟨l.le.trans (h.strictMonoOn.monotoneOn T.low f f.1), (h.strictMonoOn.monotoneOn f T.high f.2).trans_lt h.bound⟩
 rintro _ ⟨_, b, rfl⟩
 rcases b with j|j
 · exact r ⟨j.1, Z j.2⟩
 obtain ⟨i, _, u, rfl⟩ := mem_iUnion.mp j
 exact w i ⟨u.1, Z u.2⟩

include k in
theorem realize_and_control {u} (j : TiltData (cutAttachingMaps a) u) :
    (∃ C, a.Realizable C ∧ (u → HasPlugs C)) ∧ (u → AdmitsAngularControl a) := by
 constructor
 · obtain ⟨C, q, r⟩ := j.exists_exactReplacement
   exact ⟨_, k.realizable _ q, r⟩
 intro b t l m n ε d
 obtain ⟨C, q, r⟩ := j.tilt b t l m n ε d
 exact ⟨_, k.realizable _ q, r⟩

end ExitCollar

omit [Finite ι] in
theorem TiltData.transfer {X : Type} [TopologicalSpace X] [T2Space X]
    {L : AttachingMaps ι X} {A : AttachingMaps ι ComplexPlanePair} (b : CompactGraph L.boundarySet A.boundarySet)
    (f :∀ x y, b.rel (L.outerMap x y) (A.outerMap x y))
    (g :∀ i x y, b.rel (L.innerMaps i x y) (A.innerMaps i x y))
    {u : Prop} (j : TiltData L u) : TiltData A u := by
 have t {C : TorusReplacement ι} (q : ExactReplacement L C) : ExactReplacement A C := by
   obtain ⟨p, w, e⟩ := q.exists_marked_correspondence
   exact ⟨p.trans b, fun x y => ⟨_, w x y, f x y⟩, fun i x y => ⟨_, e i x y, g i x y⟩⟩
 refine ⟨j.exists_exactReplacement.imp fun _ ⟨p, e⟩ => ⟨t p, e⟩, fun w a c l r ε n =>
    (j.tilt w a c l r ε n).imp fun _ ⟨p, e⟩ => ⟨t p, e⟩⟩

end GeometricTopology

end

end

end OAI
