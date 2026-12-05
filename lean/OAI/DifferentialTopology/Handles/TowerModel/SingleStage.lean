module

public import OAI.DifferentialTopology.Handles.TowerModel.AttachingData

/-! Preparing the successor towers for realization at a single stage. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.TowerModel
open GeometricTopology (CircleHomeomorphism SquareBoundary CompactGraph Plane)
open GeometricTopology.TorusSubdivision
open GeometricTopology.TorusEmbedding (circleEquiv squareHomeomorph radialPoint TorusParametrization UnitCircle circleCoord polarPoint)
open GeometricTopology.TorusCompression (AdmitsAngularControl HasPlugs Cut attachingImage)
open GeometricTopology.TorusInsertion
open scoped ContDiff

open DifferentialTopology.Handles.Tower (attach Admissible)

variable {m : StageType} {r : TowerStage m} {a : r.Outlet → Tower} {n : StageType}

/-- A framed surface with no handles realizes any prescribed sequence of stages. -/
lemma exists_single_stage (t : FramedSurface) (d : t.sites.sites =∅) (n : StageType)
    (l : List StageType) :
   ∃ x : Tower, x.HasLevels (n::l) ∧ x.HasLevels [n] ∧ x.Admissible ∧ x.attachingBoundary = t.attachingBoundary ∧
      x.support = t.image := by
 let f := FramedSurface.no_ports d
 let k : TowerStage n :=
  ⟨t, fun i => (f.false i).elim, fun _ => t, fun _ _ _ => d,
    fun _ p => (f.false (p, TorusFactor.first)).elim, by simp[d], by simp[d]⟩
 refine ⟨Tower.singleStage k, Tower.depth_attach.mpr ⟨rfl, fun i => (f.false i.val).elim⟩,
     Tower.singleStage_hasLevels k, Tower.singleStage_ok k, rfl,?_⟩
 rw[Tower.singleStage_W, TowerStage.support, union_eq_left]
 rintro _ ⟨e, p, h,-⟩; exact (f.false (⟨_, h⟩, TorusFactor.first)).elim

def SingleLevel (x : Tower) : Prop :=∃ n, x.HasLevels [n]
structure SuccessorAt (a : r.Outlet → Tower) (i : r.surface.Outlet) (x : Tower) : Prop where
   freeFactor : ∀ d : IsFreeFactor m i.2, x = a ⟨_, d⟩
   cappedFactor : ¬IsFreeFactor m i.2 → SingleLevel x ∧ x.support = (r.cap i.1).image ∧ x.interiorSupport = (r.cap i.1).interiorImage

lemma exists_successor (a : r.Outlet → Tower) (b : (attach r a).Admissible)
    {l : List StageType} (h :∀ j, (a j).HasLevels (n::l))
    (i : r.surface.Outlet) :
    ∃ x : Tower, x.Admissible ∧ x.HasLevels (n::l) ∧ x.support ⊆ (attach r a).interiorSupport ∧
        SameBoundaryGerm x.attachingBoundary.chart (r.surface.outgoingBoundary i).chart ∧ Disjoint x.interiorSupport r.surface.image ∧ SuccessorAt a i x := by
 by_cases d : IsFreeFactor m i.2
 · exact ⟨_, b.sub ⟨_, d⟩, h _, b.inside _, b.entry _, (b.interior_disjoint _).mono_right r.body, fun _ => rfl, fun e => (e d).elim⟩
 obtain ⟨p, j⟩ := i
 obtain ⟨e, rfl⟩ := stage_and_factor_of_not_isFreeFactor d
 obtain ⟨x, u, v, k, w, y⟩ := exists_single_stage (r.cap p) (r.capsHaveNoSites e p.val p.prop) n l
 have z : x.interiorSupport = (r.cap p).interiorImage := by rw[Tower.interiorSupport, y, w]; rfl

 refine ⟨x, k, u, y ▸ (r.caps e p.prop).trans (Tower.stageInterior_subset a), w ▸ r.boundaryMatches e p,
       z ▸ (r.disjointFromSurface e _ p.prop).symm, fun g => (d g).elim, fun _ => ⟨⟨_, v⟩, y, z⟩⟩

lemma SuccessorAt.successor_subset {x : Tower} {i : r.surface.Outlet} (t : SuccessorAt a i x)
    (d :¬IsFreeFactor m i.2) :
    x.support ⊆ r.support :=
 by rw[(t.cappedFactor d).2.1]; exact (r.caps (stage_and_factor_of_not_isFreeFactor d).1 i.1.prop).trans r.nostrict

lemma SuccessorAt.successor_interiors_disjoint {x y : Tower} {i j : r.surface.Outlet}
    (p : SuccessorAt a i x) (q : SuccessorAt a j y) (b : (attach r a).Admissible) (v : i ≠ j) :
     Disjoint x.interiorSupport y.interiorSupport := by
 by_cases u : IsFreeFactor m i.2
 · rw[p.freeFactor u]
   by_cases t : IsFreeFactor m j.2
   · rw[q.freeFactor t]; exact b.apart (mt (congrArg Subtype.val) v)
   exact (b.interior_disjoint _).mono_right (y.nostrict.trans (q.successor_subset t))
 by_cases t : IsFreeFactor m j.2
 · rw[q.freeFactor t]
   exact ((b.interior_disjoint _).mono_right (x.nostrict.trans (p.successor_subset u))).symm
 rw[(p.cappedFactor u).2.2, (q.cappedFactor t).2.2]
 exact r.disjointCaps (stage_and_factor_of_not_isFreeFactor u).1 i.1.prop j.1.prop (mt (fun e => Prod.ext
    (Subtype.ext e) ((stage_and_factor_of_not_isFreeFactor u).2.trans (stage_and_factor_of_not_isFreeFactor t).2.symm)) v)

variable {x : Tower} {l : List StageType}
lemma not_leaf_of_nonempty_depth {l} (h : x.HasLevels (n::l)) :¬x.IsTerminal := by
 obtain ⟨_, _, rfl,-⟩ := Tower.exists_attachment_of_depth_cons h
 exact Tower.not_depth_nil_attach
lemma isEmpty_outlets (h :∀ j, (a j).HasLevels (n::l)) (d : SingleLevel (attach r a)) :
    IsEmpty r.Outlet :=
   ⟨fun i => not_leaf_of_nonempty_depth (h i) ((Tower.depth_attach.mp d.choose_spec).2 i)⟩

variable {δ : ℝ}
/-- Restriction of the successor towers near their attaching circles. -/
structure Successors (a : r.Outlet → Tower) (l : List StageType) (δ : ℝ) where
  admissible : (attach r a).Admissible
  baseLevel : (∀ i, (a i).HasLevels l)
  regularChart : RegularChart r.surface δ
  ready i : OutletCompatibility r.surface δ i
  fullTowers : r.surface.Outlet → Tower
  inside i : (fullTowers i).support ⊆ (attach r a).interiorSupport
  odds i : SuccessorAt a i (fullTowers i)
  trimmedTowers : r.surface.Outlet → Tower
  move i : (fullTowers i).BoundaryRestriction (trimmedTowers i) (r.surface.outgoingBoundary i).chart (1-δ)
  moveg i : (fullTowers i).PreservesLevels (trimmedTowers i)
  ok i : (trimmedTowers i).Admissible
  high i : (trimmedTowers i).HasLevels l
  off i : Disjoint (thickenedImage r.surface δ) (trimmedTowers i).interiorSupport

theorem exists_successors (a : r.Outlet → Tower) (b : (attach r a).Admissible)
    (h :∀ j, (a j).HasLevels (n::l)) :
  ∀ᶠδ in 𝓝[>] 0,Nonempty (Successors a (n::l) δ):=by
 choose X O F I S U P using exists_successor a b h
 filter_upwards[eventually_regularChart r.surface, eventually_all.mpr fun i => eventually_outletCompatibility r.surface i,
     eventually_all.mpr fun i => separate_successor r.surface i (O i) (not_leaf_of_nonempty_depth (F i)) (S i) (U i)]
     with δ w j L
 choose x t g e y using L
 exact ⟨⟨b, h, w, j, X, I, P, x, t, e, g, fun i => e i _ (F i), y⟩⟩

/-- An admissible subtower at the prescribed levels, retaining its incoming boundary. -/
structure CoreTower (x : Tower) (d : List StageType) where
    tower : Tower
    admissible : tower.Admissible
    levels : tower.HasLevels d
    compatible : SameBoundaryGerm tower.attachingBoundary.chart x.attachingBoundary.chart
    subset : tower.support ⊆ x.support
    singleStage : SingleLevel x → x.support ⊆ tower.support

lemma CoreTower.interior_subset (h : CoreTower x l) :
    h.tower.interiorSupport ⊆ x.interiorSupport := by
 rw[Tower.interiorSupport, Tower.interiorSupport, h.compatible.framedCircle_image_eq]
 exact sdiff_subset_sdiff_left h.subset

namespace Successors
variable {L : List StageType} (k : Successors a L δ)
lemma child_subset_interior (i) : (k.trimmedTowers i).support ⊆ (k.fullTowers i).interiorSupport :=
  (k.move i).enters (sub_lt_self _ k.regularChart.pos)

lemma pairwise_disjoint_children : Pairwise
    (fun i j => Disjoint (k.trimmedTowers i).support (k.trimmedTowers j).support) :=
  fun i j d => ((k.odds i).successor_interiors_disjoint (k.odds j) k.admissible d).mono (k.child_subset_interior i) (k.child_subset_interior j)

variable {v : StageType} {d : List StageType}
lemma exists_restricted_child (i : r.Outlet) (h : CoreTower (k.trimmedTowers i.val) (v::d)) :
   ∃ y : Tower, y.Admissible ∧ y.HasLevels (v::d) ∧ SameBoundaryGerm y.attachingBoundary.chart (r.outletCircle i).chart ∧
      y.support = h.tower.support ∪ outletAnnulus r.surface δ i.val ∧ y.support ⊆ (a i).support ∧ y.interiorSupport ⊆ (a i).interiorSupport := by
 have u := k.move i.val
 obtain ⟨y, b, f, p⟩ := h.admissible.expand u.pos u.le_one u.diffeoOn (r.outletCircle i).nullFrameLoop
    (not_leaf_of_nonempty_depth h.levels) (h.compatible.trans u.finalBoundary) (u.disjoint.mono_left h.interior_subset)
 have z : y.support ⊆ (a i).support := by
    have g : k.fullTowers i.val = a i := (k.odds i.val).freeFactor i.prop
    rw [f.union_eq,←g, u.union_eq]
    exact union_subset_union h.subset .rfl
 refine ⟨_, b, p _ h.levels, f.initialBoundary, f.union_eq, z,?_⟩
 rw[Tower.interiorSupport, Tower.interiorSupport, f.initialBoundary.framedCircle_image_eq, (k.admissible.entry i).framedCircle_image_eq]
 exact sdiff_subset_sdiff_left z

abbrev retainedSkeleton {d} (h :∀ i, CoreTower (k.trimmedTowers i) d) :=
  surfaceWithCollars r.surface δ ∪ ⋃i, (h i).tower.support

lemma stage_subset_restored {d} (h :∀ i, CoreTower (k.trimmedTowers i) d) :
    r.support ⊆ retainedSkeleton k h := by
 rintro w (x|⟨e, p, t, u⟩)
 · exact Or.inl (Or.inl x)
 let i : r.surface.Outlet := (⟨p, t⟩,.first)
 have z :¬IsFreeFactor m i.2 := e ▸ inessential_attachingRegion
 obtain ⟨⟨f, g⟩, v, y⟩ := (k.odds i).cappedFactor z
 have L := (k.move i).union_eq.le (v.ge u.1)
 rcases L with l|l
 · exact Or.inr (mem_iUnion.mpr ⟨_, (h i).singleStage ⟨_, k.moveg i _ g⟩ l⟩)
 exact Or.inl (Or.inr (mem_iUnion.mpr ⟨_, l⟩))

variable (q : Successors a (n::l) δ)

theorem exists_supported_core (h :∀ i, CoreTower (q.trimmedTowers i) (v::d)) :
   ∃ G : CoreTower (attach r a) (m::v::d),
      G.tower.support ⊆ retainedSkeleton q h := by
 choose j b u g y w t using fun i => q.exists_restricted_child i (h i.val)
 have zs := q.baseLevel
 refine ⟨⟨attach r j, Tower.Admissible.make b g (fun i => (q.admissible.interior_disjoint i).mono_left (t i))
     (fun i u n => (q.admissible.apart n).mono (t i) (t u)),
      Tower.depth_attach.mpr ⟨rfl, u⟩, SameBoundaryGerm.refl,
         union_subset_union .rfl (iUnion_mono w), fun p =>?_⟩,?_⟩
 · have i := isEmpty_outlets zs p
   exact union_subset subset_union_left (iUnion_subset fun v => (i.false v).elim)

 refine union_subset (q.stage_subset_restored h)
   (iUnion_subset fun i => ?_)
 rw [y i]
 exact union_subset
   (fun _ t => Or.inr (mem_iUnion.mpr ⟨_, t⟩))
   (fun _ t => Or.inl (Or.inr (mem_iUnion.mpr ⟨_, t⟩)))

theorem exists_single_stage_core (b : (attach r a).Admissible) (e : m =.uncapped) : ∃ G :
    CoreTower (attach r a) [m], G.tower.support ⊆ r.surface.image := by
 refine ⟨⟨Tower.singleStage r, Tower.singleStage_ok r, Tower.singleStage_hasLevels r, SameBoundaryGerm.refl,?_,?_⟩,?_⟩
 · rw[Tower.singleStage_W]; exact Tower.stage _
 · intro p
   rw[Tower.singleStage_W]
   have ⟨_, g⟩ := Tower.depth_attach.mp p.choose_spec
   refine union_subset .rfl (iUnion_subset fun i => ?_)
   refine (show (a i).support ⊆ (a i).attachingBoundary.support by nth_rw 1 [Tower.eq_leaf_of_depth_nil (g i)]; exact .rfl).trans
      ((b.entry_interiorSupport i).trans r.nostrict)
 change (Tower.singleStage r).support ⊆ _
 rw[Tower.singleStage_W, r.support_of_single_sheet (by simp[e])]

end Successors

end DifferentialTopology.Handles.TowerModel

end

end

end OAI
