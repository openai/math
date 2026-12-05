module

public import OAI.DifferentialTopology.Handles.FingerData
public import OAI.DifferentialTopology.FramedArcs

/-! Path transport and commutation relations obtained by moving an arc. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

/-- Normal coordinates to an arc, written as ((x, u), v). -/
abbrev normalThreeSpace := coordinatePlane×ℝ
abbrev fingerCoordinates := ℝ×normalThreeSpace
def fingerAxisSegment : Set fingerCoordinates := timeInterval ×ˢ {0}

/-- The stationary sheet has t = u = 0. -/
def fixedPanel : Set fingerCoordinates := {p|p.1 = 0 ∧ p.2.1.2 = 0}
/-- The moving sheet starts at t = 1 and v = 0. -/
def movingPanel : Set fingerCoordinates := {p|p.1 = 1 ∧ p.2.2 = 0}
/-- At displacement c the moving sheet has t = c and v = 0. -/
def displacedPanel (c : normalThreeSpace → ℝ) : Set fingerCoordinates := {p|p.1 = c p.2 ∧ p.2.2 = 0}

def arcImage (g : fingerCoordinates → X) : Set X := g '' fingerAxisSegment
def axisPath (g : fingerCoordinates → X) : timeParameter → X := fun t => g (t.val, 0)

variable {U V R B P E : Set X} {g : fingerCoordinates → X}

/-- Local sheet geometry before a finger move. -/
structure HasPanelIncidence (U V R B P : Set X) (g : fingerCoordinates → X)
    (p : fingerCoordinates) : Prop where
 contained : g p ∈ V \ P
 panel_iff : g p ∉ U ↔ p ∈ fixedPanel ∪ movingPanel
 fixedSheet : p ∈ fixedPanel → g p ∈ R
 movingSheet : p ∈ movingPanel → g p ∈ B

structure FingerChart (X : Type) where
 chart : fingerCoordinates → X
 interval : Set ℝ
 radius : ℝ
def FingerChart.domain (o : FingerChart X) : Set fingerCoordinates := o.interval ×ˢ ball 0 o.radius
def FingerChart.image (o : FingerChart X) : Set X := o.chart '' o.domain
def FingerChart.axis (o : FingerChart X) : timeParameter → X := axisPath o.chart

structure RegularFingerChart (o : FingerChart X) : Prop where
 openInterval : IsOpen o.interval
 connectedInterval : IsPreconnected o.interval
 containsUnitInterval : timeInterval ⊆ o.interval
 radius_pos : 0<o.radius
 diffeoOn : DiffeoOn o.chart o.domain

structure FingerChart.Admissible (U V R B P : Set X) (o : FingerChart X) :
    Prop extends RegularFingerChart o where
 incidence : ∀ p ∈ o.domain, HasPanelIncidence U V R B P o.chart p

structure FramedFingerArc (U V R B P : Set X) (g : fingerCoordinates → X) : Prop where
 diffeoOn : DiffeoOn g fingerAxisSegment
 incidence:∀x∈fingerAxisSegment,∀ᶠp in 𝓝 x,HasPanelIncidence U V R B P g p
 chord : RegularChord U (axisPath g)

variable {o : FingerChart X}

lemma RegularFingerChart.isOpen_domain (a : RegularFingerChart o) : IsOpen o.domain :=
    a.openInterval.prod isOpen_ball
lemma RegularFingerChart.axis_subset_domain (a : RegularFingerChart o) :
    fingerAxisSegment ⊆ o.domain :=
 prod_mono a.containsUnitInterval (singleton_subset_iff.mpr (mem_ball_self a.radius_pos))
lemma RegularFingerChart.isOpen_chartImage (a : RegularFingerChart o) : IsOpen o.image :=
    a.diffeoOn.image a.isOpen_domain
lemma FingerChart.Admissible.chartImage_subset (i : o.Admissible U V R B P) : o.image ⊆ V \ P :=
 image_subset_iff.mpr (fun _ e => (i.incidence _ e).contained)

lemma FramedFingerArc.exists_chart_in_neighborhood (v : FramedFingerArc U V R B P g)
    (o : E ∈ 𝓝ˢ (arcImage g)) :
 ∃ q : FingerChart X, q.chart = g ∧ q.Admissible U V R B P ∧ q.image ⊆ E := by
  have y : {p|g p ∈ E ∧ HasPanelIncidence U V R B P g p} ∈ 𝓝ˢ fingerAxisSegment :=
    mem_nhdsSet_iff_forall.mpr fun x j =>
      (((v.diffeoOn.localDiffeoAt _ j).smoothAt.continuousAt.eventually
        (mem_nhdsSet_iff_forall.mp o _ (mem_image_of_mem _ j))).and (v.incidence x j))
  obtain ⟨A, W, a, b, c, d, e, f, i⟩ := exists_arc_neighborhood v.diffeoOn y
  obtain ⟨r, z, p⟩ := Metric.mem_nhds_iff.mp (c.mem_nhds e)
  have m := prod_mono (Set.Subset.rfl (s := A)) p
  exact ⟨⟨g, A, r⟩, rfl, ⟨⟨a, b, d, z, f.mono m⟩, fun _ j => (i (m j)).2⟩,
    image_subset_iff.mpr fun _ j => (i (m j)).1⟩

omit [SmoothRetract X] [TopologicalSpace X] in lemma arcImage_eq_range : arcImage g = range (axisPath g) := by
 ext y
 constructor
 · rintro ⟨⟨p, q⟩, m, rfl⟩
   exact ⟨⟨p, m.1⟩, congr_arg g (Prod.ext rfl (show q = 0 from m.2).symm)⟩
 · rintro ⟨t, rfl⟩
   exact ⟨(t.val, 0), ⟨t.prop, rfl⟩, rfl⟩

lemma isCompact_axis : IsCompact fingerAxisSegment := isCompact_Icc.prod isCompact_singleton
lemma FramedFingerArc.isCompact_arcImage (v : FramedFingerArc U V R B P g) : IsCompact (arcImage g) :=
 isCompact_axis.image_of_continuousOn v.diffeoOn.cont

lemma FramedFingerArc.finite_intersections_outside (v : FramedFingerArc U V R B P g) :
   (arcImage g \ U).Finite := by
 refine ((finite_singleton (g (1, 0))).insert (g (0, 0))).subset ?_
 rintro _ ⟨⟨p, i, rfl⟩, n⟩
 rcases ((v.incidence _ i).self_of_nhds.panel_iff.mp n) with j|j
 · left; exact congr_arg g (Prod.ext j.1 i.2)
 · right; exact congr_arg g (Prod.ext j.1 i.2)

lemma spine_parametrizedDimension : CountablyParametrized 1 fingerAxisSegment := by
 refine (countablyParametrized_source (n := 1) (R := timeInterval) (fun t => (t, (0 : normalThreeSpace))) (by fun_prop)
    (by simp [localDim_eq_finrank])).subset ?_
 rintro p ⟨x, y⟩
 exact ⟨_, x, Prod.ext rfl (show p.2 = 0 from y).symm⟩

lemma arcImage_parametrizedDimension (a : DiffeoOn g fingerAxisSegment) :
    CountablyParametrized 1 (arcImage g) :=
 spine_parametrizedDimension.image g fun p j => (a.localDiffeoAt p j).smoothAt

end DifferentialTopology.Handles

end

end

end OAI
