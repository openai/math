import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.Geometry.ExoticSphere.Charge.VacuumPlacements
import OAI.Geometry.Skein.FramedCurve.Pushforward
import OAI.Geometry.Skein.SewingOperations

/-!
Tangles with empty ends have compactly supported phase data. We give criteria for comparing their
classes by retraction.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.PhasedTangles
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein.FramedFamily Skein.EnhancedSewing Skein Skein.TangleCategory Skein.FramedCurve
  OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.PhasedTangle hiding Fiber

variable {M N : Manifold.Collars.CollaredPiece 2}

abbrev PhasedTangle (M : Manifold.Collars.CollaredPiece 2) := ClosedLabels .lifted M

namespace PhasedTangle

abbrev frame (x : PhasedTangles.PhasedTangle M) : Frame M.inside.toOpenManifold := x.tangle.w

abbrev field (x : PhasedTangles.PhasedTangle M) : Field M.inside.toOpenManifold :=
  (decoratedTangle x).field

variable (x : PhasedTangles.PhasedTangle M)

lemma tail : x.field =ᶠ[cocompact M.inside.X] 0 :=
  (decoratedTangle x).agree (decoratedTangle EnhancedSewing.emptyTangle)

lemma u_tail : x.phase =ᶠ[cocompact M.inside.X] 1 :=
  x.tail.mono fun _ h => congrArg Fiber.phase h

lemma phase_mem : (phaseLine _ x.frame).IsSection x.phase :=
  Line.on_univ.mp ((compatiblePhase_lit_iff (fun y _ _ => regularFrameAt_tangle x.tangle y)).mp
      x.compatiblePhase)

lemma compact_support : IsCompact (tsupport x.field) := by
  apply hasCompactSupport_iff_eventuallyEq.mpr
  rw [coclosedCompact_eq_cocompact]
  exact x.tail

lemma tidy : CompactFraming _ x.frame := by
  have n := regularFrameAt_tangle x.tangle
  refine ⟨n, x.compact_support.of_isClosed_subset ?_ ?_⟩
  · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy => (n y).off hy)
  · intro y hy
    exact subset_closure (fun e => hy (congrArg Fiber.frame e))

lemma phase_cont {y} (hy : y ∉ TangleCategory.support x.frame) : ContinuousAt x.phase y :=
  (x.compatiblePhase.off _ trivial hy).continuousAt univ_mem

lemma field_zero {y} (hy : y ∉ tsupport x.field) : x.field y = 0 :=
  not_not.mp (fun he => hy (subset_closure he))

lemma restrict (e : Manifold.Collars.OrientedEmbedding N.inside M.inside)
    (k : IsCompact (e.f ⁻¹' tsupport x.field)) :
    ∃ y : PhasedTangles.PhasedTangle N,
      pullFrame N.inside.toOpenManifold e.f x.frame = y.frame ∧ x.phase ∘ e.f = y.phase := by
  let a := gaugePull N.inside.toOpenManifold e.f 1 x.field
  have g : CompatibleField .lifted _ 1 a := by
    intro z
    have h := placeHere e z
    have t := (decoratedTangle x).compatible (e.f z)
    exact t.pull h.smoothAt (.of_forall fun _ => trivial) GaugeAt.refl
      (fun hx => (t.regularFrame.surjective hx).comp h.bij.2)
  have h : a =ᶠ[cocompact _] 0 := by
    filter_upwards [k.compl_mem_cocompact] with z hz
    exact (gaugePull_mono (x.field_zero hz)).trans
      (congrFun (gaugePull_zero (B := M.inside.toOpenManifold) e.f) _)
  let y := realizeNear g (decoratedTangle (EnhancedSewing.emptyTangle (M := N))) h
  exact ⟨basedTangle _ y, rfl, (div_one (x.phase ∘ e.f)).symm⟩

end PhasedTangle

variable {J : Type} {X : J → Manifold.Collars.CollaredPiece 2}

lemma compact_clean (e : ∀ j, Manifold.Collars.OrientedEmbedding (X j).inside M.inside)
    (sep : Pairwise (fun i j => Disjoint (range (e i).f) (range (e j).f)))
    {s : Set M.inside.X} (h : IsCompact s) (k : s ⊆ ⋃ j, range (e j).f)
    (j : J) : IsCompact ((e j).f ⁻¹' s) := by
  let w := ⋃ (i : J) (_ : j ≠ i), range (e i).f
  have r : s ∩ range (e j).f = s \ w := by
    ext x
    constructor
    · intro h
      refine ⟨h.1, fun hh => ?_⟩
      obtain ⟨i, ne, hx⟩ := mem_iUnion₂.mp hh
      exact Set.disjoint_left.mp (sep ne) h.2 hx
    · intro h
      obtain ⟨i, hx⟩ := mem_iUnion.mp (k h.1)
      obtain rfl|ne := eq_or_ne j i
      · exact ⟨h.1, hx⟩
      exact (h.2 (mem_iUnion₂.mpr ⟨i, ne, hx⟩)).elim
  rw [(e j).embedding.isEmbedding.isCompact_iff, image_preimage_eq_inter_range, r]
  exact h.diff (isOpen_iUnion fun i => isOpen_iUnion fun _ => (e i).embedding.isOpen_range)

theorem PhasedTangle.split (x : PhasedTangles.PhasedTangle M)
    (e : ∀ j, Manifold.Collars.OrientedEmbedding (X j).inside M.inside)
    (sep : Pairwise (fun i j => Disjoint (range (e i).f) (range (e j).f)))
    (k : tsupport x.field ⊆ ⋃ j, range (e j).f) :
    ∃ y, placedFamily .lifted X M e y x := by
  choose y a b using fun i => x.restrict (e i) (compact_clean e sep x.compact_support k i)
  refine ⟨y, a, b, fun z h => ?_⟩
  have eq := x.field_zero (y := z) (fun hz => (mem_iUnion.mp (k hz)).elim (fun j => h j))
  exact ⟨congrArg Fiber.frame eq, congrArg Fiber.phase eq⟩

end Charge.PhasedTangles

end

end OAI.Geometry.ExoticSphere

/-! Unary gauge-twisted placements preserve actual retracts. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.PhasedTangles

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein.PhasedTangle Skein.EnhancedSewing Skein.FramedFamily Skein Skein.TangleCategory

abbrev ChamberCategory (R : PhasedCategories) (M : Manifold.Collars.CollaredPiece 2) :=
  (R.emptyBoundaryCategory .lifted M).bundled

def Retracts (R : PhasedCategories) {M : Manifold.Collars.CollaredPiece 2}
    (x y : ClosedLabels .lifted M) :=
  Nonempty ((ChamberCategory R M).Retract x y)

abbrev UnaryMap (M N : Manifold.Collars.CollaredPiece 2) :=
  Unary (PhasedTangles.closedSite .lifted M) (PhasedTangles.closedSite .lifted N)

abbrev mapLabel {M N} (F : UnaryMap M N) (x : ClosedLabels .lifted M) :=
  basedTangle (nil .lifted N) (F.insert fun _ => decoratedTangle x)

structure PhaseInvariance (S : PhasedCategories) : Prop where
  keeps {M N} (F : UnaryMap M N) (x y : ClosedLabels .lifted M) :
    PhasedTangles.Retracts S x y → PhasedTangles.Retracts S (mapLabel F x) (mapLabel F y)
  like {M} (x : ℝ → ClosedLabels .lifted M) :
    DecoratedTangleFamilyOn R (Icc 0 1 : Set ℝ) (fun t => decoratedTangle (x t)) →
    (ChamberCategory S M).Isomorphic (x 0) (x 1)

end Charge.PhasedTangles

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.PhasedTangles
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein.FramedFamily Skein.EnhancedSewing Skein Skein.TangleCategory Skein.FramedCurve
  OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.PhasedTangle hiding Fiber

variable {M N : Manifold.Collars.CollaredPiece 2}

variable {S : PhasedCategories}

lemma Retracts.refl (x : PhasedTangles.PhasedTangle M) : PhasedTangles.Retracts S x x := ⟨.refl _ _⟩

lemma Retracts.trans {x y z : PhasedTangles.PhasedTangle M} (p : PhasedTangles.Retracts S x y)
    (q : PhasedTangles.Retracts S y z) :
    PhasedTangles.Retracts S x z :=
  let ⟨p⟩ := p
  let ⟨q⟩ := q
  ⟨p.trans q⟩

lemma PhaseInvariance.equivalent_endpoints (r : PhaseInvariance S)
    (f : ℝ → PhasedTangles.PhasedTangle M)
    (h : DecoratedTangleFamilyOn R (Icc 0 1 : Set ℝ) (fun t => decoratedTangle (f t))) :
      PhasedTangles.Retracts S (f 0) (f 1) :=
  let ⟨i⟩ := r.like f h
  ⟨i.retract⟩

lemma PhaseInvariance.add_frame (r : PhaseInvariance S) (x : PhasedTangles.PhasedTangle M)
    (e : Manifold.Collars.OrientedEmbedding N.inside M.inside)
    (room : ∀ y, x.frame (e.f y) = 0)
    (a : PhasedTangles.PhasedTangle N) (h : PhasedTangles.Retracts S EnhancedSewing.emptyTangle a) :
    ∃ z : PhasedTangles.PhasedTangle M, PhasedTangles.Retracts S x z ∧
      z.frame = x.frame + pushFrame e a.frame ∧
      z.phase ∘ e.f = (x.phase ∘ e.f) * a.phase ∧ EqOn z.phase x.phase (range e.f)ᶜ := by
  let s :
      InsertionSample (fun _ : Unit => PhasedTangles.closedSite .lifted N)
        (PhasedTangles.closedSite .lifted M) := {
    placements := fun _ => e
    disjoint_ranges := fun _ _ ne => (ne (Subsingleton.elim _ _)).elim
    inputs := fun _ => decoratedTangle EnhancedSewing.emptyTangle
    output := decoratedTangle x
    frame := fun _ => by
      funext y
      change (x.frame (e.f y)).comp _ = 0
      rw [room]; rfl
  }
  let z : PhasedTangles.PhasedTangle M := mapLabel s.insertion a
  have pre : mapLabel s.insertion EnhancedSewing.emptyTangle = x :=
    congrArg (basedTangle _) s.insert_inputs
  have out (y) (hy : y ∉ range e.f) : z.field y = x.field y := by
    rw [← pre]
    exact s.insertion.insert_eq_off (fun _ => decoratedTangle a) s.inputs (fun hy' =>
      hy ((mem_iUnion.mp hy').elim (fun _ => id)))
  have v : pullFrame N.inside.toOpenManifold e.f z.frame = a.frame :=
    congrArg Field.frame (s.insertion.pull_insert (fun _ => decoratedTangle a) ())
  have u : (z.phase ∘ e.f) / s.insertion.gauges () = a.phase :=
    congrArg Field.phase (s.insertion.pull_insert (fun _ => decoratedTangle a) ())
  have g : s.insertion.gauges () = x.phase ∘ e.f := div_one _
  refine ⟨z, pre ▸ r.keeps s.insertion _ _ h, ?_, ?_, fun y hy =>
    congrArg Fiber.phase (out y hy)⟩

  · funext y
    rw [Pi.add_apply]
    have c := PushesFrame.canonical e a.frame
    by_cases hy : y ∈ range e.f
    · obtain ⟨p, rfl⟩ := hy
      rw [room, zero_add]
      exact (placeHere e p).cancel.mp (congrFun (v.trans c.back'.symm) p)
    rw [c.off y hy, add_zero]
    exact congrArg Fiber.frame (out y hy)
  · rw [g] at u
    rw [mul_comm]
    exact div_eq_iff_eq_mul.mp u

lemma PhaseInvariance.divide_phase (r : PhaseInvariance S) (x : PhasedTangles.PhasedTangle M)
    (g : M.inside.X → ℝ) (c : Continuous g) (k : g =ᶠ[cocompact _] 0) :
    ∃ z : PhasedTangles.PhasedTangle M, PhasedTangles.Retracts S x z ∧ z.frame = x.frame ∧ z.phase =
      x.phase / (Circle.exp ∘ g) := by
  let f (t : ℝ) (y) := Circle.exp (t * g y)
  let p (t) := makeField x.frame (x.phase / f t)
  have glow (t) : CompatibleField .lifted _ 1 (p t) := by
    intro y
    refine ⟨x.tidy.frameRegularity _, by simp, fun _ => ?_⟩

    rw [line_one, one_mul]
    have h := Line.IsSection.div x.phase_mem (Line.has_one.mpr (show Continuous (f t) from by unfold f; fun_prop))
    rw [div_one] at h
    exact h.on univ y trivial
  have near : ∀ᶠ y in cocompact _, ∀ t, p t y = x.field y := by
    filter_upwards [k] with y hy t
    refine Fiber.ext rfl ?_
    change x.phase y / Circle.exp (t * g y) = _
    rw [hy, Pi.zero_apply, mul_zero, Circle.exp_zero, div_one]
    rfl
  let s (t : ℝ) : PhasedTangles.PhasedTangle M :=
    basedTangle _ (realizeNear (glow t) (decoratedTangle x) (near.mono fun _ h => h t))
  have eq : x = s 0 := by
    refine PhasedTangle.ext rfl ?_
    change x.phase = x.phase / f 0
    rw [show f 0 = 1 by funext; simp [f], div_one]
  refine ⟨s 1, eq.symm ▸ r.equivalent_endpoints s ?_, rfl, ?_⟩
  · have h := DecoratedTangleFamilyOn.const (P := R) (s := (Icc 0 1 : Set ℝ)) (decoratedTangle x)
    refine h.of_near (near.mono fun _ n t _ => n t) ?_
    intro y hy
    have d := h.compatible y hy
    refine ⟨d.regularFrame, by simp, fun _ => ?_⟩
    have cf : Continuous (uncurry f) := by unfold uncurry f; fun_prop
    have m := (d.phased rfl).div ((Line.has_one.mpr cf).on _ _ hy)
    rw [div_one] at m
    exact m
  · change x.phase / f 1 = _
    rw [show f 1 = Circle.exp ∘ g by funext; simp [f]]

variable {J : Type} [Finite J] {X : J → Manifold.Collars.CollaredPiece 2}

lemma pushforward_wide {k : ℕ} {P : OpenManifold k} [T2Space P.X] {s : Set P.X} (c : IsCompact s)
    (h : PhaseMode)
    (e : ∀ _ : P.X, ∀ j, Manifold.Collars.OrientedEmbedding (X j).inside M.inside)
    (sep : ∀ t, Pairwise (fun i j => Disjoint (range (e t i).f) (range (e t j).f)))
    (wide : ∀ j, PlacesFamilyOn P s (fun t => e t j))
    (x : ∀ j, ClosedLabels h (X j)) :
    DecoratedTangleFamilyOn P s (fun t => decoratedTangle (pushforward h X M (e t) (sep t) x)) := by
  have w : InsertionFamilyOn P s (fun t => placement h X M (e t) (sep t)) := by
    refine InsertionSmooth.familyOn wide (fun _ _ => decoratedTangle EnhancedSewing.emptyTangle)
      (fun _ => .const _) ?_
    simp_rw [placement_vacuum]
    exact .const _
  exact w.insert_familyOn .refl c (fun _ j => decoratedTangle (x j)) (fun _ => .const _)

private local instance : T2Space R.X := inferInstanceAs (T2Space ℝ)

end Charge.PhasedTangles

end

end OAI.Geometry.ExoticSphere
