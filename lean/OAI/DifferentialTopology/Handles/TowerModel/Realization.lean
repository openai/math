module

public import OAI.DifferentialTopology.Handles.TowerModel.GluingCriterion

/-!
Realizing a tower as an iterated torus cut by fitting its successors in disjoint neighborhoods.
-/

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
open GeometricTopology.TorusCompression (IteratedCut ReplacementStep)
open DifferentialTopology.Handles.Tower (attach Admissible)

def CompressionCriterion : Prop :=
  ∀ {U : Set complexTwoSpace} {x : Tower} {p : TorusParametrization}, IsOpen U → x.Admissible →
     AgreesOnCollar p x.attachingBoundary.chart → collaredSupport p x ⊆ U →
       Disjoint (attachingImage p) x.interiorSupport → HasInessentialNeighborhood U x.support →
         GeometricTopology.EmbeddedArc.Displaceable U (collaredSupport p x)

variable {x : Tower} {U V : Set complexTwoSpace}
structure Realizable (x : Tower) (U : Set complexTwoSpace) : Prop where
   openSet : IsOpen U
   admissible : x.Admissible
   interiorSubset : x.interiorSupport ⊆ U
   inward : InwardBoundary x.attachingBoundary U

abbrev IsRealization (x : Tower) (l : List StageType) (n : ℕ) (p : TorusParametrization)
    (U : Set complexTwoSpace) : Prop :=
    ∃ h : CoreTower x l, Nonempty (StageRealization p U h.tower.support n)

variable {m v : StageType} {n : ℕ} {l d : List StageType} {r : TowerStage m} {a : r.Outlet → Tower} {δ ρ : ℝ}
variable (k : Successors a l δ)

lemma exists_disjoint_outlet_neighborhoods (p : Realizable (attach r a) U) :
 ∃ N : r.surface.Outlet → Set complexTwoSpace, (∀ i, IsOpen (N i) ∧ (k.trimmedTowers i).support ⊆ N i ∧ N i ⊆ U) ∧
            Pairwise (Disjoint on N) :=
  Tower.exists_disjoint_neighborhoods p.openSet (fun _ => (Tower.compact_support _).isClosed)
     (fun i => (k.move i).support_subset.trans ((k.inside i).trans p.interiorSubset)) k.pairwise_disjoint_children

variable {N : r.surface.Outlet → Set complexTwoSpace}

abbrev availableNeighborhood (r : TowerStage m) (N : r.surface.Outlet → Set complexTwoSpace)
    (δ i) := N i \ thickenedImage r.surface δ
lemma realizable_complement (i : r.surface.Outlet) (o : IsOpen V)
    (h : (k.trimmedTowers i).support ⊆ V) :
    Realizable (k.trimmedTowers i) (V\thickenedImage r.surface δ) := by
 refine ⟨o.sdiff k.regularChart.compact_neighborhood.isClosed, k.ok i,
     fun _ j => ⟨h j.1, disjoint_right.mp (k.off i) j⟩,?_⟩
 intro x u
 filter_upwards [(k.ready i).sideCondition _ u, (k.move i).finalBoundary.compactOpenNhds u,
    ((k.trimmedTowers i).attachingBoundary.diffeoOn.smoothAt _ u).continuousAt.eventually (o.eventually_mem
      (h ((k.trimmedTowers i).inlet_subset (mem_image_of_mem _ u))))] with y e f b
 exact ⟨fun j => e.mp (fun d => j.2 (f ▸ d)), fun q => ⟨b, f ▸ e.mpr q⟩⟩

structure StageOutlets (k : Successors a l δ) (ρ : ℝ)
    (N : r.surface.Outlet → Set complexTwoSpace) where
   radii : ValidScales δ ρ
   collars : r.surface.Outlet → TorusParametrization
   sourceFit (i) : CollarAgreement (collars i) (k.trimmedTowers i).attachingBoundary.chart ρ
   targetFit (i) : CollarAgreement (collars i) (scaledOutlet r.surface δ i) ρ
   fits (i) : CollarFits (collars i) (availableNeighborhood r N δ i)
   contained (i) : attachingImage (collars i) ⊆ N i

structure OutletNeighborhoods (k : Successors a l δ) (U : Set complexTwoSpace)
    (N : r.surface.Outlet → Set complexTwoSpace) : Prop where
  containsTower (i) : (k.trimmedTowers i).support ⊆ N i
  isOpen (i) : IsOpen (N i)
  subset (i) : N i ⊆ U
  disjoint : Pairwise (Disjoint on N)
  fits : FitsIn r.surface δ U
variable (t : OutletNeighborhoods k U N)

include t in
lemma OutletNeighborhoods.realizable_localBox (i) : Realizable (k.trimmedTowers i)
    (availableNeighborhood r N δ i) :=
 realizable_complement _ i (t.isOpen i) (t.containsTower i)

include t in
lemma eventually_exists_presentation :
   ∀ᶠρ in 𝓝[>] 0,Nonempty (StageOutlets k ρ N):=by
 filter_upwards [eventually_admissible k.regularChart.pos, eventually_all.mpr fun i =>
     exists_small_collar ((t.realizable_localBox k i).inward) ((k.move i).finalBoundary)
       (t.isOpen i) ((Tower.inlet_subset _).trans (t.containsTower i))]
    with ρ c s

 choose x h y C z using s
 exact ⟨⟨c, x, h, y, C, z⟩⟩

theorem exists_successor_neighborhoods (u : Realizable (attach r a) U)
    (b :∀ i, (a i).HasLevels (v::l)) :
   ∀ᶠδ in 𝓝[>] 0,∃(k:Successors a (v::l) δ), ∃N, OutletNeighborhoods k U N:=by
 filter_upwards[exists_successors a u.admissible b,
    (eventually_fitsIn r.surface u.openSet u.inward (r.surface_interior_subset.trans ((Tower.stageInterior_subset a).trans u.interiorSubset))).filter_mono nhdsWithin_le_nhds]
    with δ k f
 obtain ⟨k⟩ := k
 obtain ⟨N, g, y⟩ := exists_disjoint_outlet_neighborhoods k u
 exact ⟨k, N, fun i => (g i).2.1, fun i => (g i).1, fun i => (g i).2.2, y, f⟩

abbrev terminalPattern := paddedPattern []++[.partiallyCapped]

def DepthChange (m : StageType) (n j : ℕ) : Prop :=
   j = 0 ∧ n = 0 ∨ j = n+1 ∧ m =.uncapped

lemma untwisted_of_plain (r : TowerStage m) : UntwistedOutlets r.surface (m =.uncapped) :=
  fun _ u => r.freeFactorUntwisted _ (u.symm)
variable {p : TorusParametrization}

theorem realize_successor {j} (k : Successors a (v::(d++terminalPattern)) δ)
    (t : OutletNeighborhoods k U N)
    (g : StageOutlets k ρ N)
    (pm : CollarAgreement p r.surface.attachingBoundary.chart δ)
    (u : DepthChange m n j)
    (h :∀ i, IsRealization (k.trimmedTowers i) (v::d) n (g.collars i) (availableNeighborhood r N δ i)) :
    IsRealization (attach r a) (m::v::d) j p U := by
 choose y hy using h
 let c : StageChart r.surface p g.radii g.collars := ⟨k.regularChart, pm, g.targetFit⟩
 let A := realizedCut c (untwisted_of_plain r)
 have L : CutNeighborhoods A U N := ⟨t.subset, g.contained, t.isOpen, t.disjoint⟩
 have Z (i) : StageRealization (A.childEmbeddings i) (N i \ A.K) (y i).tower.support n := (hy i).some
 obtain ⟨G, x⟩ := k.exists_supported_core y
 have a : Nonempty (StageRealization p U (k.retainedSkeleton y) j) := glue_realizations Z L (core_subset_neighborhood _ k.ready)
    (c.edge_disjoint_core k.ready) (t.fits _ pm) ?cost ?w ?v
 exact ⟨_, a.some.restrict_protected x⟩
 case cost =>
  obtain ⟨⟨C, e,-⟩, w⟩ := c.exists_stageCut (untwisted_of_plain r)
  exact Or.imp (fun x => ⟨x.1, x.2, C, e⟩) (fun x => ⟨x.1, w x.2⟩) u

 case w =>
  intro i
  apply (c.surfaceWithCollars_scaledBoundary k.ready i).trans
  refine Subset.trans ?_ (y i).tower.inlet_subset
  rw[(y i).compatible.framedCircle_image_eq, FramedCircle.support, (k.move i).finalBoundary.image_attachingCircle_eq]
  exact .rfl

 case v =>
  rintro i x ⟨w, u⟩
  have v : x ∈ (k.trimmedTowers i).attachingBoundary.support := Classical.byContradiction fun e =>
     disjoint_left.mp (k.off i) w ⟨(y i).subset u, e⟩
  exact Or.inr (mem_iUnion.mpr ⟨i, (k.move i).boundary_subset_annulus v⟩)

theorem realize_terminal_stage (fern : CompressionCriterion)
    (k : Successors a terminalPattern δ)
    (t : OutletNeighborhoods k U N)
    (g : StageOutlets k ρ N)
    (pm : CollarAgreement p r.surface.attachingBoundary.chart δ)
    (e : m =.uncapped) :
    IsRealization (attach r a) [m] 0 p U := by
 let c : StageChart r.surface p g.radii g.collars := ⟨k.regularChart, pm, g.targetFit⟩
 let A := realizedCut c (untwisted_of_plain r)
 have H (i : r.surface.Outlet) : ∃ P ⊆ N i, Disjoint r.surface.image P ∧
        modelCollar A.K (N i) SupportsTower (g.collars i) P := by
   have f := t.realizable_localBox k i
   obtain ⟨x, h, b, y, v, w, l⟩ :=
      (k.ok i).inessentialNeighborhood_truncate (show (k.trimmedTowers i).HasLevels (paddedPattern []++[.partiallyCapped]) from k.high i) (by simp)
         (t.isOpen i) (t.containsTower i)
   have z : AgreesOnCollar (g.collars i) x.attachingBoundary.chart := ((g.sourceFit i).agreesOnCollar g.radii.2.1).transfer b
   have ss : x.interiorSupport ⊆ availableNeighborhood r N δ i := w.trans f.interiorSubset
   have off : Disjoint (thickenedImage r.surface δ) x.interiorSupport := (k.off i).mono_right w
   have sub : collaredSupport (g.collars i) x ⊆ N i := union_subset (g.contained i) (v.trans (t.containsTower i))
   refine ⟨_, sub,?_, fern (t.isOpen i) h z sub (off.mono_left (A.final_le i)) l,?_⟩
   · rw [TowerModel.support_eq_roots_union z, disjoint_union_right]
     exact ⟨(no_image _ c.regularChart).symm.mono_right (c.retract_base _), off.mono_left (surface_subset_neighborhood ..)⟩
   intro S o d
   obtain ⟨B, u, r, a⟩ := fits_near_skeleton h ⟨_, y⟩ z ss f.openSet (g.fits i) o d
   exact ⟨B, u, r, disjoint_left.mpr fun _ j => (a j).2⟩
 choose P h d q using H
 obtain ⟨⟨C, z, f⟩,-⟩ := c.exists_stageCut (untwisted_of_plain r)
 let L : StageRealization p U r.surface.image 0 := {
   Index := r.surface.Outlet
   cut := A
   depth := IteratedCut.done _ z (f e)
   exteriorSubset := t.fits _ pm
   covers := surface_subset_neighborhood ..
   disjointFromBoundary := c.edge_disjoint_surface
   neighborhoods := P
   admissible := fun _ => (q _).mono (t.subset _)
   pairwiseDisjoint := fun i j y => (t.disjoint y).mono (h i) (h j)
   avoids := d
   contained := fun i => (h i).trans (t.subset i) }
 obtain ⟨G, x⟩ := Successors.exists_single_stage_core k.admissible e
 exact ⟨G, L.restrict_protected x⟩

inductive RealizesDepth : List StageType → ℕ → Prop
| last : RealizesDepth [.uncapped] 0
| step {m n j v d} : RealizesDepth (v::d) n → DepthChange m n j → RealizesDepth (m::v::d) j

/-- Realization of a tower at the prescribed depth under the compression criterion. -/
theorem exists_realization_at_depth (fern : CompressionCriterion) (a : RealizesDepth l n)
    (b : Realizable x U) (g : x.HasLevels (l++terminalPattern)) :
   ∀ᶠδ in 𝓝[>] 0, ∀p:TorusParametrization,CollarAgreement p x.attachingBoundary.chart δ → IsRealization x l n p U:=by
 induction a generalizing x U with
 | last =>
    obtain ⟨r, y, rfl, e⟩ := Tower.exists_attachment_of_depth_cons g
    filter_upwards [exists_successor_neighborhoods (v :=.uncapped) (l :=[.uncapped,.partiallyCapped,.partiallyCapped,.partiallyCapped]) b e]
       with δ h
    obtain ⟨k, u, L⟩ := h
    obtain ⟨ρ, ⟨j⟩⟩ := (eventually_exists_presentation k L).exists
    intro p m
    exact realize_terminal_stage fern k L j m rfl
 | step rc w ih =>
    obtain ⟨r, y, rfl, e⟩ := Tower.exists_attachment_of_depth_cons g
    filter_upwards[exists_successor_neighborhoods b e] with δ h
    obtain ⟨k, u, L⟩ := h
    obtain ⟨ρ, ⟨j⟩, F⟩ := ((eventually_exists_presentation k L).and
       (eventually_all.mpr fun i => ih (L.realizable_localBox k i) (k.high i))).exists
    intro p m
    exact realize_successor k L j m w (fun i => F i _ (j.sourceFit i))

end DifferentialTopology.Handles.TowerModel

end

end

end OAI
