module

public import OAI.DifferentialTopology.Handles.ResolvedStage
public import OAI.DifferentialTopology.Handles.GlueStages

namespace OAI

@[expose] public section

/-! Assembly preliminaries. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]

/-- Carry prescribed values via a chart. -/
def MatchesGerms {X Y Z : Type} [TopologicalSpace X]
   (j : X → Y) (K : Set X) (f : X → Z) (w : Y → Z) : Prop :=
   ∀x∈K,w∘j=ᶠ[𝓝 x] f
namespace MatchesGerms
variable {j : X → Y} {K : Set X} {f : X → Z} {w r : Y → Z}
omit [TopologicalSpace Z][SmoothRetract Z] in
lemma exists_matching_germs [Nonempty X] (s : DiffeoOn j K) (k : IsCompact K)
   (f : X → Z) :∃ w, MatchesGerms j K f w := by
 obtain ⟨q, p⟩ := s.embeddingOn.exists_leftInverseGerms k
 exact ⟨f ∘ q, fun _ i => (p _ i).leftInverseNear.mono fun _ e => congrArg _ e⟩

omit [SmoothRetract X][TopologicalSpace Y][SmoothRetract Y][TopologicalSpace Z][SmoothRetract Z] in
lemma image_eq (h : MatchesGerms j K f w) : w '' (j '' K) = f '' K := by
 rw[←image_comp]
 exact EqOn.image_eq fun _ i => (h _ i).eq_of_nhds

lemma diffeoOn (h : MatchesGerms j K f w) (s : DiffeoOn j K) (u : DiffeoOn f K) :
   DiffeoOn w (j '' K) := by
 constructor
 · rintro _ ⟨x, i, rfl⟩
   exact ((u.localDiffeoAt _ i).congrNear (h _ i)).of_comp_localDiffeoAt (s.localDiffeoAt _ i)
 rintro _ ⟨x, i, rfl⟩ _ ⟨y, k, rfl⟩ e
 exact congrArg j (u.injOn i k (((h _ i).eq_of_nhds.symm.trans e).trans (h _ k).eq_of_nhds))

omit [TopologicalSpace Z] [SmoothRetract Z] in
lemma of_eventuallyEq (h : MatchesGerms j K f w) (s : DiffeoOn j K)
   (a:r =ᶠ[𝓝ˢ (j '' K)] w):MatchesGerms j K f r:=by
 intro x i
 apply EventuallyEq.trans _ (h _ i)
 exact a.comp_tendsto ((s.localDiffeoAt _ i).smoothAt.continuousAt.tendsto.mono_right
   (nhds_le_nhdsSet (mem_image_of_mem _ i)))

end MatchesGerms

omit [TopologicalSpace Z][SmoothRetract Z] in
lemma _root_.OAI.DifferentialTopology.LocalDiffeoAt.eventuallyEq_of_comp_localDiffeoAt
   {w r:Y→Z}{j:X→Y}{x:X}(a:LocalDiffeoAt j x)(h:w∘j =ᶠ[𝓝 x] r∘j):
   w=ᶠ[𝓝 (j x)]r:=by
 filter_upwards[a.image_mem_nhds h]
 rintro _ ⟨x, e, rfl⟩; exact e

lemma diffeoOn_clusters {I : Type} {J : Set I} {A : Set X} {B : I → Set X}
   {M : I → Set Y}
   {w : X → Y}
   (k : DiffeoOn w A)
   (b : ∀ i ∈ J, DiffeoOn w (B i))
   (h :∀ i ∈ J, MapsTo w (B i \ A) (M i))
   (p : J.PairwiseDisjoint M)
   (d :∀ i ∈ J, Disjoint (w '' A) (M i)) :
   DiffeoOn w (A ∪⋃i ∈ J, B i) := by
 constructor
 · rintro x (a|s)
   · exact k.localDiffeoAt x a
   obtain ⟨i, u, m⟩ := mem_iUnion₂.mp s; exact (b _ u).localDiffeoAt _ m
 intro x u y v e

 have n {x} (u : x ∈ A ∪⋃i ∈ J, B i) (z : x ∉ A) :∃ i ∈ J, x ∈ B i :=
   let ⟨i, r, t⟩ := mem_iUnion₂.mp ((mem_union ..).mp u |>.resolve_left z)
   ⟨i, r, t⟩

 by_cases a : x ∈ A
 · by_cases c : y ∈ A
   · exact k.injOn a c e
   obtain ⟨i, j, t⟩ := n v c
   exact (disjoint_left.mp (d _ j) ⟨_, a, e⟩ (h i j ⟨t, c⟩)).elim
 obtain ⟨i, j, t⟩ := n u a

 by_cases c : y ∈ A
 · exact (disjoint_left.mp (d _ j) ⟨_, c, e.symm⟩ (h i j ⟨t, a⟩)).elim
 obtain ⟨l, r, g⟩ := n v c
 by_cases q : i = l
 · exact (b _ j).injOn t (q.symm ▸ g) e
 exact (disjoint_left.mp (p j r q) (h _ j ⟨t, a⟩) (e.symm ▸ h _ r ⟨g, c⟩)).elim

namespace ScaledDisk

def extendNormal (p : ScaledDisk) : ambientSelfMap := Prod.map p.parametrize id
lemma diffeoOn_extendNormal (p : ScaledDisk) (K) : DiffeoOn p.extendNormal K :=
 ⟨fun x _ => ((p.inverseGerms x.1).prodMap (InverseGerms.identity x.2)).localDiffeoAt,
 fun _ _ _ _ e => Prod.ext (p.injective_parametrize (congr_arg Prod.fst e)) (show (p.extendNormal _).2 = (p.extendNormal _).2 from congr_arg Prod.snd e)⟩

lemma mapsTo_puncturedDisk_slice {T : HandleSites} {p} (i : p ∈ T.sites) :
    MapsTo p.extendNormal attachingCircle (zeroSlice T.puncturedDisk) := by
 rintro _ ⟨v, rfl⟩
 exact ⟨T.circle_mem_puncturedDisk i v.prop, rfl⟩

end ScaledDisk
namespace HandleSites
variable (T : HandleSites) (a : ScaledDisk → HandleSites) {p q : ScaledDisk}

def thickenedInclusion (p : ScaledDisk) : (a p).ambientSurface × ℂ →
    (T.assemble a).ambientSurface × ℂ :=
   Prod.map (T.insertSurface a p) id

lemma thickenedInclusion_diffeoOn (i : p ∈ T.sites) : DiffeoOn (T.thickenedInclusion a p)
    (a p).zeroSection :=
   ((T.compatible_assembledSites a i).diffeoOn_surface.prodMap (DiffeoOn.id _))

lemma thickenedInclusion_agrees_on_base (i : p ∈ T.sites) {x : complexTwoSpace}
    (k : x ∈ zeroSlice (a p).puncturedDisk) :
   (T.thickenedInclusion a p) ∘ (a p).thickenedBase=ᶠ[𝓝 x] (T.assemble a).thickenedBase ∘ p.extendNormal:=by
 filter_upwards[(continuousAt_fst (p := x)).eventually ((T.compatible_assembledSites a i).inclusion_agrees_near_base k.1)]
 with y w
 exact Prod.ext w rfl

lemma diffeoOn_assembledBase : DiffeoOn (T.assemble a).thickenedBase (zeroSlice T.puncturedDisk) :=
    (T.assemble a).thickenedBase_diffeoOn.mono (zeroSlice_mono (T.puncturedDisk_subset_assembled a))

def baseRegion := (T.assemble a).thickenedBase '' zeroSlice T.puncturedDisk
def handleRegion (p : ScaledDisk) := T.thickenedInclusion a p '' (a p).zeroSection

lemma isCompact_baseRegion : IsCompact (T.baseRegion a) :=
    (T.isCompact_puncturedDisk.prod (isCompact_singleton (x := (0 : ℂ)))).image_of_continuousOn (T.diffeoOn_assembledBase a).cont
lemma isCompact_handleRegion (i : p ∈ T.sites) : IsCompact (T.handleRegion a p) :=
 (a p).isCompact_zeroSection.image_of_continuousOn (T.thickenedInclusion_diffeoOn a i).cont

lemma exists_attachingCircle_preimage {y} (i : p ∈ T.sites) (u : y ∈ T.baseRegion a)
    (d : y ∈ T.handleRegion a p) :
   ∃ x ∈ attachingCircle, (T.assemble a).thickenedBase (p.extendNormal x) = y := by
 obtain ⟨⟨x, _⟩, ⟨k, rfl⟩, rfl⟩ := u
 obtain ⟨⟨z, _⟩, ⟨w, _⟩, e⟩ := d
 obtain ⟨r, h, v, _⟩ := T.overlap_has_boundary_coordinates a i k w (congrArg Prod.fst e.symm)
 exact ⟨(r, 0), zeroSlice_unitCircleSet ▸ show (r, 0) ∈ zeroSlice unitCircleSet from ⟨h, rfl⟩, congrArg _ (Prod.ext v.symm rfl)⟩

lemma first_handleRegion {p y} (w : y ∈ T.handleRegion a p) : y.1 ∈ T.insertedImage a p := by
 obtain ⟨x, i, rfl⟩ := w; exact mem_image_of_mem _ i.1

lemma handleRegion_permute : T.sites.PairwiseDisjoint (T.handleRegion a) := fun _ i _ j e =>
    disjoint_left.mpr fun _ h b =>
      disjoint_left.mp (T.insertedImage_permute a i j e) (T.first_handleRegion a h) (T.first_handleRegion a b)

lemma assemble_zeroSection :
   (T.assemble a).zeroSection = T.baseRegion a ∪ ⋃p ∈ T.sites, T.handleRegion a p := by
 ext ⟨x, y⟩
 simp only [zeroSection, T.assembled_surface_eq_union a, baseRegion, handleRegion, baseImage, insertedImage, thickenedInclusion, thickenedBase,
   prodMap_image_prod, zeroSlice, image_id, mem_singleton_iff, mem_prod, mem_union,
   mem_iUnion]
 grind

lemma inclusion_outletChart {D : HandleSites} {z : ScaledDisk} (g : T.CompatibleSites D z)
   (i : q ∈ T.sites) (r : TorusFactor) {b : unitCircle → unitCircle} (m :∀ x, SmoothAt b x) :
   Prod.map (T.inclusion D z) id ∘ T.outletChart q r b =ᶠ[𝓝ˢ attachingCircle]
       D.outletChart (z.compose q) r b := by
 apply eventually_nhdsSet_iff_forall.mpr
 rintro _ ⟨x, rfl⟩
 have h := (localDiffeoAt_rotateNormal m (z := circleInPlane x) (unitSphere.ne _)).join
          (show LocalDiffeoAt r.outletCoordinates (rotateNormal b (circleInPlane x)) by
             rw[show rotateNormal b (circleInPlane x) = circleInPlane x from rotateNormal_base _ _]
             exact r.localDiffeoAt_outletCoordinates _)
 have c := (continuousAt_fst.comp h.smoothAt.continuousAt).tendsto
 simp only [comp_apply, show rotateNormal b (circleInPlane x) = circleInPlane x from rotateNormal_base _ _, r.outletCoordinates_coordinateCircle] at c
 filter_upwards [c.eventually (open_torusChartSource.eventually_mem (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes _ _))))]
 with w j
 exact Prod.ext (g.inclusion_torusInclusion i j) rfl

end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
