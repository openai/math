import OAI.Geometry.ExoticSphere.SlotAction.GeneratorCompatibility
import OAI.Geometry.ExoticSphere.SlotActions.PerfectHullActions
import OAI.Geometry.ExoticSphere.SlotActions.StraightGenerators
import OAI.Geometry.ExoticSphere.VertexCharge.SlotBasis
import OAI.Geometry.Skein.SolidTorus.ParallelValues

/-!
Sliding a stack of parallel strands preserves the signed weight in both phase conventions.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
open ExoticSphere.Decomposition Skein.EnhancedSewing

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

lemma Skein.EnhancedSewing.PhaseErasure.Traces.inj {P : TangleCategories} {L : PhaseLift P}
    {d : PhaseErasure L.phased}
    (t : d.Traces L) {s : PhasedSite .lifted} (v : NoCompactInteriorComponent s.piece)
    (x y : PhasedTangle s) :
    Injective ((d.forgetPhase s).mapCohomology (i := x) (i' := y)) := by
  intro a b h
  apply L.inj v x y
  rw [← t, ← t s b, h]

namespace ExoticSphere.SlotActions.SlideInvariance

open AnnularWords Charge.Collar Skein.TorusSlopes Manifold.TorusGluing Annulus.MixedDiagrams
  SlotAction

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
  {F : Skein.TangleOperad.PerfectAction H R}
variable {D : AnnularModelAt R b models .bare} {z : AnnulusInTorus models}
variable {g : MixedEvaluation F.action}

lemma horizontal_presentation (g : MixedEvaluation F.action) {h} (D : AnnularModelAt R b models h)
    (z : AnnulusInTorus models)
    (x : AnnularWords.Word h) {ps : List TorusLabel} (n : ps.length = x.n)
    (d : ∀ p ∈ ps, EqualUpToSign p firstSlope) :
    (raw g h).HasLabel (x.weight, 0) ps ((onTorus z R D.words).obj x) := by

  have c : OrderedSlopes.Valid ps := by
    intro p hp
    rcases d p hp with rfl|rfl
    · exact primitive_firstSlope
    · exact primitive_firstSlope.neg
  obtain ⟨s, rfl⟩ := c.orderedSlopes
  exact ⟨0, (preservesMark_iff _ _).mpr (Skein.SolidTorus.along_eval g z R D.straight x s
    (fun p hp => d p.slope (List.mem_map_of_mem hp)) (by simpa [OrderedSlopes.slopes] using n))⟩

lemma hasLabel_erase (p : F.action.OperadLaws)
    {v ps x} (h : (raw g .lifted).HasLabel v ps x) :
    (raw g .bare).HasLabel v ps x.forget := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, (chargeLabels g .bare).isomorphic (erase g h) (p.erase_actual (emptyTorusColor _)
        (Skein.PhasedTangle.decoratedTangle x))⟩

variable {r : HeightSplitting} {P : SeamDecomposition r} {m : PlacementData models P}
variable (p : F.action.OperadLaws)
variable (Q : TorusModelAt D z)
include p Q

lemma balancedAt_bare (a : MarkedActions (m.slotOperations R b .bare))
    {ps : List TorusLabel} {x} (h : (raw g .bare).HasLabel ps.sum ps x)
    (t) : a.gradedTensor.BalancedAt t x := by
  let y (e : Bool) := (onTorus z R D.words).obj (.letter e)
  have ax (e) : (raw g .bare).HasLabel (WordTree.axis e) [WordTree.axis e] (y e) := by
    have c := horizontal_presentation g D z (.letter e) (ps := [WordTree.axis e]) rfl
      (by cases e <;> simp [WordTree.axis, EqualUpToSign])
    rw [Word.weight_letter] at c
    cases e <;> exact c
  obtain ⟨w, rfl⟩ := WordTree.of_valid h.valid
  obtain ⟨_, ⟨k⟩⟩ := shiftedIso_generatedBy g m b p w y ax x h
  exact (w.generatedByBalancedAt_all a.pack (fun e l => a.slide Q l (.letter e)) t).change k

variable {a : MarkedActions (m.slotOperations R b .lifted)}
  {c : MarkedActions (m.slotOperations R b .bare)}
variable {d : PhaseErasure R}
variable (k : PreservesMark a.pack c.pack (rawForgetPhase models P d))
variable (inj : ∀ x, Injective ((d.forgetPhase (nil .lifted torusPiece)).mapCohomology (i := x)
      (i' := x)))
include k inj

lemma balancedAt_lit
    {ps : List TorusLabel} {x} (h : (raw g .lifted).HasLabel ps.sum ps x) :
    a.gradedTensor.BalancedAt a.t x :=
  k.carry.reflects_balance k.t (inj x) (balancedAt_bare p Q c (hasLabel_erase p h) _)

omit k inj in
theorem fuel_bare (c : MarkedActions (m.slotOperations R b .bare)) (h : GeneratesBoth g) :
    GeneratedByStraightObjects c.pack := by
  intro x
  apply (h.raw .bare x).bind
  rintro y ⟨ps, s⟩
  exact .of (balancedAt_bare p Q c s _)

theorem fuel_lit (h : GeneratesBoth g) :
    GeneratedByStraightObjects a.pack := by
  intro x
  apply (h.raw .lifted x).bind
  rintro y ⟨ps, s⟩
  exact .of (balancedAt_lit p Q k inj s)

end ExoticSphere.SlotActions.SlideInvariance

end

end OAI.Geometry
