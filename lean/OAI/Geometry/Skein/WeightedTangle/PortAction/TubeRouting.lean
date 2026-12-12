import OAI.Geometry.Skein.WeightedTangle.PortAction.TubeSystems
import OAI.Geometry.Skein.WeightedTangle.PortAction.WeightDiagrams

/-!
Sufficiently small tubes realize the input routing of a port action at the marked boundary points.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra (Operation ObjectFamily Unary)
open PortCharts (All)
open OAI.CategoryTheory.DG.SubstitutionSystem

open StrandInsertion

variable {K : ChamberFamily.{0}} {H : Topology.Prismᵒᵖ} {v : ScaleFamily}

lemma base_letter (d : Fin 2 → ExtendedSitePresheaf K H)
    (s : StrandGrammar.shape (d 0) ≠ strand) (a : StrandGrammar.shape (d 1) = strand)
    (n : ℕ) (h : n < (StrandGrammar.shape (d 0)).count) (v : ScaleFamily) :
    DecoratedOp.base (portInsertion d s a n h) v = Operation.var (castList v d) 0 := by
  let f := fill d (zeroTerm d a)
  let p := proj d 0
  have k : FixesSites (p ≫ f) := by
    intro i site
    rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl|rfl
    · exact bind_var p (0 : Fin 1)
    · exact (site a).elim
  have z : substitute f (portInsertion d s a n h) = var (single (d 0)) (0 : Fin 1) :=
    congrArg (fun g => g.term (0 : Fin 1)) (fill_read d s a n h)
  rw [← k.fixed, ← bind_bind, z, bind_var]
  exact DecoratedOp.base_var d 0 s v

lemma actionTerm_inputPort (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) (n : s.ports) :
    ⟨(1 : Fin 2), 0⟩ ∈ (DecoratedOp.wiring (actionTerm j s n)).root n := by
  change _ ∈ (StrandGrammar.wiring _).root _
  rw [actionTerm, wiring_portInsertion]
  exact (mem_inputSupport n.isLt _ _).mpr (Or.inr ⟨rfl, rfl⟩)

namespace TubeSystem

variable (A : TubeSystem K)

lemma strand_realization_iff (i : ScaledPrism) (g : BareOperation i (nil (strandSite K i.1))
      (strandSite K i.1)) :
    A.smallScaleModel.ok i (strandUnitTerm K i.1) g ↔ g = arcInsertion K i := by
  let W := strandUnitTerm K i.1
  have s : A.UniformlyAdapted W i.2 :=
    fun _ _ => A.strand_adapted W rfl (fun a => Fin.elim0 a)
  have e (f) (g : BareOperation i (nil (strandSite K i.1)) (strandSite K i.1))
      (r : A.RealizesLayout W f g) : g = arcInsertion K i := by
    refine loc_ext (Set.ext (fun a => Fin.elim0 a)) ?_ (fun _ a => Fin.elim0 a)
    exact fun p => ⟨fun a => Fin.elim0 a,
      (r.act (fun a => Fin.elim0 a)).trans (DecoratedOp.eval_strand W i.2 p _)⟩
  constructor
  · rintro ⟨_, _, r⟩
    exact e _ _ r
  · rintro rfl
    obtain ⟨_, k⟩ := s.possible
    exact (e _ _ k.realizesLayout.choose_spec) ▸ k

section

variable {A} (d : A.ApproximatesPorts)
  {j : K.Index} {s : WeightedTangle.Site (K.chamber j)} {n : s.ports}

abbrev portTestOps (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) (v : ScaleFamily) :=
  ScaledOperation v (siteStrandPair j s) (constantSite j s)

variable {g : portTestOps j s v} {f : stageProductParameter pointPrism v →
    ProfileAssignment (Fin 2)}
  (r : A.RealizesLayout (actionTerm j s n) f g)
include r

lemma tested (a : DecoratedTangle s.boundary)
    (k : ∀ p, (A.portCharts (constantSite j s) v).Clean p a) :
    g.evaluate (pairInputs _ (SpatialAlgebra.constantFamilyObjectFamily _ a) (constantArc _)) =
      SpatialAlgebra.constantFamilyObjectFamily _ a := by
  let z :=
    pairInputs (castList v (siteStrandPair j s)) (SpatialAlgebra.constantFamilyObjectFamily _ a) (constantArc _)
  refine ObjectFamily.ext (fun p => (r.act (a := fun i => (z i).get p) ?_).trans ?_)
  · intro i
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) i with rfl|rfl
    · exact k p
    · exact A.verticalArc pointPrism v p
  rw [actionTerm, base_letter]
  rfl

include d

lemma routed (p) (u : 1 ∈ g.used) (x : Manifold.Collars.planeCylinder.inside.X) :
    ∃ z ∈ (constantSite j s).shape.chartDomain (some n),
      embeddingAt g p u x = A.portTube n v p z ∧
      (x.1 = ThroughStrand.centralFrame.pt → z.1 = 0) := by
  obtain ⟨z, hz, rfl, k⟩ := d.spine v p x
  have o := r.tubeOverLine_root (n := (n : ℕ)) n.isLt
  have m := actionTerm_inputPort j s n
  have hn := (r.valid.validPort o.line m).2
  exact ⟨_, ((r.movingLayout.layout p) o.line).portData m hz,
    (r.realizesInput u).tubeChart hn o m p hz, k⟩

lemma nearPort_of_small (p) (u : 1 ∈ g.used) {ε : ℝ}
    (t : WithinEquivariantModels (s.port n) ε (A.portTube n v p)
      ((constantSite j s).shape.chartDomain (some n))) :
    NearPort (s.port n) ε (embeddingAt g p u) where
  inside x := by
    obtain ⟨z, hz, e, _⟩ := routed d r p u x
    obtain ⟨_, _, a, b, c, _⟩ := t z hz
    exact ⟨_, _, a, b, e.trans c⟩
  axis w := by
    obtain ⟨z, hz, e, m⟩ := routed d r p u (ThroughStrand.centralFrame.pt, w)
    obtain ⟨_, _, _, b, c, h⟩ := t z hz
    obtain rfl := h (m rfl)
    exact ⟨_, b, e.trans c⟩

end

open ScaleFamily

lemma casts (h : A.EventuallyAdapted) (d : A.ApproximatesPorts) :
    A.smallScaleModel.RealizesInsertions where
  admissible _ := A.strand_admissible _ _
  uniqueStrand := A.strand_realization_iff
  site j s n a ε he := by
    let W := actionTerm j s n
    have := scale_filter
    obtain ⟨_, k, m, t⟩ := ((h.eventuallyStable_uniformlyAdapted W).eventually_holds.and
      ((eventuallyStable_always (d.pure j s a)).eventually_holds.and (eventuallyStable_always (d.tight j s n ε he)).eventually_holds)).exists
    obtain ⟨_, u⟩ := UniformlyAdapted.possible k
    obtain ⟨_, r⟩ := u.realizesLayout
    exact ⟨_, _, UniformlyAdapted.cod k, u,
      fun p w => nearPort_of_small d r p w (t.now p), tested r a m.now⟩

end TubeSystem

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
