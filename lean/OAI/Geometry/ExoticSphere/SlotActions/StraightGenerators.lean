import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.Geometry.ExoticSphere.Annulus.AddingParallels
import OAI.Geometry.ExoticSphere.Diagram.SkeinInduction
import OAI.Geometry.ExoticSphere.SlotActions.LayerEvaluation

/-!
Straight stacks generate both the phased and the unphased slot categories.
-/

/-! Here we prove that straight stacks generate the slot. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotActions.SlideInvariance

open Set Function
open Decomposition Skein.EnhancedSewing Skein.FramedCurve Annulus.MixedDiagrams
  Annulus.ParallelCores
open Skein.PhasedTangle hiding Fiber LocalPhases
open Charge.Collar Skein.TorusSlopes Manifold.TorusGluing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {h : PhaseMode}

section

variable {F : Skein.TangleOperad} (g : MixedEvaluation F)

def HasCharge (x : F.nil h torusPiece) : Prop :=
  ∃ ps : List TorusLabel, (chargeLabels g h).HasLabel ps.sum ps x

def GeneratesBoth : Prop :=
  ∀ (h) (x : F.nil h torusPiece), (F.nil h torusPiece).BuiltFrom
    (fun y => ∃ t : PhasedTangle (nil h torusPiece), HasCharge g (F.objectOfBasedTangle t) ∧
        F.objectOfBasedTangle t = y) x

end

theorem GeneratesBoth.raw {H : Morita.PerfectHulls} {R : PhasedCategories}
    {F : Skein.TangleOperad.PerfectAction H R}
    {g : MixedEvaluation F.action} (hr : GeneratesBoth g)
    (h) (x : AnnularWords.SurfaceCategory R h tor) :
    (AnnularWords.SurfaceCategory R h tor).BuiltFrom
      (fun t => ∃ ps : List TorusLabel, (raw g h).HasLabel ps.sum ps t) x := by
  apply (Morita.BundledCategory.BuiltFrom.map_iff
      (H.hull (R.emptyBoundaryCategory h torusPiece)).inclusionFunctor (H.hull _).fullyFaithful).mp
  exact hr h (F.action.objectOfBasedTangle x)

section Pier

open Skein.SolidTorus

lemma double_unitAssociators :
    ∃ t : OrderedSlopes, t.slopes = [firstSlope, firstSlope] ∧
      VacuumSummand.pairFrame.place VertexCharge.cablePlacement = t.link := by
  let a (i : Fin 2) :=
    VertexCharge.axialRibbon (VacuumSummand.imaginaryPoint (VacuumSummand.level i))
  have r : (OrderedSlopes.one (a 0)).Before (OrderedSlopes.one (a 1)) := by
    intro x hx y hy
    obtain rfl : x = a 0 := List.mem_singleton.mp hx
    obtain rfl : y = a 1 := List.mem_singleton.mp hy
    change (VacuumSummand.imaginaryPoint (VacuumSummand.level 0)).val.im <
      (VacuumSummand.imaginaryPoint (VacuumSummand.level 1)).val.im
    norm_num [VacuumSummand.imaginaryPoint, VacuumSummand.level, Complex.mul_im]
  refine ⟨OrderedSlopes.join _ _ r, rfl, ?_⟩
  rw [VacuumSummand.pairFrame, Ribbon.place_union, OrderedSlopes.link_join]
  have h (i : Fin 2) :
      (VacuumSummand.component i).place VertexCharge.cablePlacement = (OrderedSlopes.one (a i)).link :=
    (VertexCharge.cablePlacement_axial _).trans (OrderedSlopes.link_one _).symm
  congr 1 <;> exact h _

lemma double_turn {p : TorusLabel} (hp : Primitive p) :
    ∃ (t : OrderedSlopes) (e : Manifold.Collars.OrientedEmbedding VertexCharge.diskBundle
        thickenedTorus),
      t.slopes = [p, p] ∧ VacuumSummand.pairFrame.place e = t.link := by
  obtain ⟨s, g, k⟩ := double_unitAssociators
  obtain ⟨τ, d, l⟩ := hp.turn
  refine ⟨(TorusReparametrization.byTurn τ).orderedSlopes s, VertexCharge.cablePlacement.comp
      (turn τ), ?_, ?_⟩
  · rw [TorusReparametrization.turn_slopes d, g, ← l]; rfl
  · rw [Ribbon.place_then, k, TorusReparametrization.turn_orderedSlopes]

lemma append_pier (r : CylinderOps) (s : OrderedSlopes) {p} (hp : Primitive p) :
    ∃ (P : EmbeddedSolidTorus thickenedTorus) (t : OrderedSlopes),
      Ribbon.Isotopic s.link P.framedLink ∧
      P.act VacuumSummand.pairFrame = t.link ∧ t.slopes = s.slopes ++ [p, p] := by
  obtain ⟨t, e, g, k⟩ := double_turn hp
  let a := pair r .bare
  let P : EmbeddedSolidTorus thickenedTorus :=
    { framedLink := s.link.place a.leftEmbedding
      embedding := e.comp a.rightEmbedding
      free := a.underlying.disjointRanges.mono (image_subset_range ..) (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩) }
  refine ⟨P, overlay s t, ?_, ?_, by rw [slopes, g]⟩
  · change Ribbon.Isotopic s.link (s.link.place a.leftEmbedding)
    have c : a.leftEmbedding.f = lower.fn :=
      (r.stack_maps ..).1.trans TorusReparametrization.level_fn.symm
    rw [lower.orderedSlopes_place c]
    exact OrderedSlopes.slide_all (TorusReparametrization.level_slopes _).symm
  · rw [overlay_diagram r .bare]
    have l : VacuumSummand.pairFrame.place P.embedding = t.link.place a.rightEmbedding := by
      change VacuumSummand.pairFrame.place (e.comp a.rightEmbedding) = _
      rw [Ribbon.place_then, k]
    unfold EmbeddedSolidTorus.act
    congr 1

end Pier

section

lemma built_terms {F : Skein.TangleOperad} (g : MixedEvaluation F)
    {M : Manifold.Collars.CollaredPiece 2}
    (i : Skein.TangleOperad.Color h M) (u : Skein.FramedCurve.Charge M.inside) (Q : F.category i →
        Prop) :
    Diagram.SkeinInduction M.inside.orientation univ
      (fun a => ∀ x ∈ g.val i u a, (F.category i).BuiltFrom Q x) where
  motionIn m v x hx := v x ((g.val_move i u m.isotopic) ▸ hx)
  frame _ e v x hx := by
    obtain ⟨y, hy, _, ⟨f⟩⟩ := g.val_reframe e hx
    exact (v y hy).shift f.symm
  cut c l r x hx := by
    obtain ⟨y, z, hy, hz, t⟩ := (g.val_cross i u c.cut).middle hx
    obtain ⟨_, _, _, t⟩ := t.perfectTriangle
    exact .second t (l y hy) (r z hz)
  of_circle_removal c v x hx := by
    obtain ⟨y, hy, z, f, ⟨b⟩⟩ := (g.val_removeCircle c.peel).mp hx
    intro m p
    have a j := ((v y hy).shift (f j).some) m p
    refine ⟨fun g h => ?_⟩
    have tb := b.total
    unfold Morita.BundledCategory.one at tb
    rw [← Morita.rightAction_one g, ← Morita.rightAction_one h, ← tb, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Morita.rightAction_assoc, ← Morita.rightAction_assoc, (a j).elim (g ◁ (b.pieces j).inl)
        (h ◁ (b.pieces j).inl)]

end

namespace GeneratesBoth

variable {F : Skein.TangleOperad} (g : MixedEvaluation F)

abbrev RepresentedByWire (y : F.nil h torusPiece) :=
  ∃ t : PhasedTangle (nil h torusPiece), HasCharge g (F.objectOfBasedTangle t) ∧
    F.objectOfBasedTangle t = y

variable {g}

lemma hasCharge_actual {x : F.nil h torusPiece} (hx : HasCharge g x) :
    (F.nil h torusPiece).BuiltFrom (RepresentedByWire g) x := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨s, rfl⟩ := hx.valid.orderedSlopes
  obtain ⟨w, tw, fit, c⟩ := s.exists_framing_with_charge
  have ew : cohomologyClass _ w = chargeOfTorusLabel s.slopes.sum :=
    VertexCharge.torusBandChargeClass.injective
    (c.trans (VertexCharge.torusBandChargeClass.apply_symm_apply _).symm)
  obtain ⟨t, _, d, ⟨e⟩⟩ := g.val_get_actual free ((hasLabel_iff _ _).mp hx) tw fit ew
  apply Morita.BundledCategory.BuiltFrom.shift e
  exact .of ⟨basedTangle _ t, ⟨_, hx.shift (d := -d) (by rw [AnnularWords.writheShift_neg]; exact e.symm)⟩, rfl⟩

variable (r : CylinderOps) (split : VacuumSummand.Split g)

include r split

/-- Correct the weight, a multiple discrepancy at a time. -/
lemma corrected {u : Skein.FramedCurve.Charge thickenedTorus} {p : TorusLabel} (hp : Primitive p)
    (n : ℕ) (s : OrderedSlopes)
    (m : VertexCharge.torusBandChargeClass u = s.slopes.sum + n • (p + p)) :
    ∀ x ∈ g.val (emptyTorusColor h) u s.link,
      (F.nil h torusPiece).BuiltFrom (RepresentedByWire g) x := by
  induction n generalizing s with
  | zero =>
    simp only [zero_smul, add_zero] at m
    intro x hx
    apply hasCharge_actual
    refine ⟨s.slopes, (hasLabel_iff _ _).mpr ?_⟩
    rwa [← m, VertexCharge.torusBandChargeClass.symm_apply_apply]

  | succ n ih =>
    intro x hx
    obtain ⟨P, t, mv, pt, k⟩ := append_pier r s hp
    rw [g.val_move _ _ mv] at hx
    obtain ⟨y, hy, ⟨f⟩⟩ := split P free x hx
    rw [pt] at hy
    apply Morita.BundledCategory.BuiltFrom.retract f
    refine ih t ?_ y hy
    rw [m, k, List.sum_append, List.sum_cons, List.sum_cons, List.sum_nil, add_zero,
      succ_nsmul']
    simp only [add_assoc]

lemma pile (s : OrderedSlopes) (u : Skein.FramedCurve.Charge thickenedTorus) :
    ∀ x ∈ g.val (emptyTorusColor h) u s.link,
      (F.nil h torusPiece).BuiltFrom (RepresentedByWire g) x := by
  intro x hx
  obtain ⟨w, tw, fit, c⟩ := s.exists_framing_with_charge
  obtain ⟨v, m⟩ := g.parity thickenedTorus (g.val_accept hx) tw fit.1
  obtain ⟨p, hp, n, k⟩ := multiple (VertexCharge.torusBandChargeClass v)
  refine corrected r split hp n s ?_ x hx
  rw [m, map_add, map_add, c, k, smul_add]

variable (loom : Diagram.TorusInduction)
include loom

lemma val (u : Skein.FramedCurve.Charge thickenedTorus) :
    ∀ a x, x ∈ g.val (emptyTorusColor h) u a → (F.nil h torusPiece).BuiltFrom (RepresentedByWire g) x :=
  loom.toric (built_terms g (emptyTorusColor h) u (RepresentedByWire g)) (fun s => pile r split s u)

lemma includeHull (t : PhasedTangle (nil h torusPiece)) :
    (F.nil h torusPiece).BuiltFrom (RepresentedByWire g) (F.objectOfBasedTangle t) := by
  obtain ⟨a, fit⟩ := g.draw thickenedTorus (g.regular (decoratedTangle t) rfl)
  exact val r split loom _ a _ (g.val_actual (emptyTorusColor h) (decoratedTangle t) rfl fit)

end GeneratesBoth

theorem generatesBoth {H : Morita.PerfectHulls} {R : PhasedCategories}
    {F : Skein.TangleOperad.PerfectAction H R}
    (g : MixedEvaluation F.action) (split : VacuumSummand.Split g) (loom : Diagram.TorusInduction)
      (r : CylinderOps) :
    GeneratesBoth g := by
  intro h x
  apply ((H.hull (R.emptyBoundaryCategory h torusPiece)).generates.builtFrom x).bind
  rintro _ ⟨t, rfl⟩
  exact GeneratesBoth.includeHull r split loom t

end SlotActions.SlideInvariance

end

end OAI.Geometry.ExoticSphere
