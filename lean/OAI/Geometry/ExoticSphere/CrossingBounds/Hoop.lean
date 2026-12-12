import OAI.Geometry.ExoticSphere.CrossingBounds.HeightProfile
import OAI.Geometry.Skein.CylinderSpacing
import OAI.Geometry.Skein.WeightedTangle.SingleWeight

/-!
Explicit support and framing formulas control intersections of a closed hoop with through strands.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.TangleCategory Skein.PhasedTangle Skein.WeightedTangle

def SmoothGraph.differential (a : SmoothGraph) (y : Circle) (v : ModelSpace smoothCircle) : ℝ :=
  derivAt smoothCircle R a.val y v

lemma SmoothGraph.tangentMap (a : SmoothGraph) (y : Circle) (v : ModelSpace smoothCircle) :
    TangentMap smoothCircle R a.val y v (a.differential y v) := TangentMap.of (a.smooth y)

lemma SmoothGraph.differential_zero (a : SmoothGraph) (y : Circle) :
    a.differential y 0 = 0 := map_zero _

lemma SmoothGraph.differential_const (c : ℝ) (y v) : (SmoothGraph.const c).differential y v = 0 :=
  ((SmoothGraph.const c).tangentMap y v).uniq (TangentMap.rc c)

abbrev Cylinder := smoothCircle.prod R

namespace MovingLoop

/-- Cutting map to a cylinder with a single marked site. -/
def heightDifference (a : HeightAdjustment) (z : ThickenedPage.X) : ℝ := 100 * z.2.val - a z.1.1

def normalCoords (m : ℕ) (p : CrossingBounds.Profile) (a : HeightAdjustment) (z : ThickenedPage.X) :
    Circle × ℝ :=
  (angle m (p.position z.1.1 - p.tilt z.1.1 * heightDifference a z) / z.1.2,
      heightDifference a z / 2)

def On (m : ℕ) (p : CrossingBounds.Profile) (a : HeightAdjustment) (z : ThickenedPage.X) :=
  z.1.2 = angle m (p.position z.1.1) ∧ 100 * z.2.val = a z.1.1

lemma normalCoords_hit {m : ℕ} {p : CrossingBounds.Profile} {a : HeightAdjustment}
    {z : ThickenedPage.X} :
    normalCoords m p a z = (1, 0) ↔ On m p a z := by
  rw [normalCoords, Prod.mk.injEq, div_eq_one, div_eq_zero_iff,
      or_iff_left (by norm_num : (2 : ℝ) ≠ 0)]
  constructor
  · rintro ⟨h, g⟩
    rw [g, mul_zero, sub_zero] at h
    exact ⟨h.symm, sub_eq_zero.mp g⟩
  · rintro ⟨h, g⟩
    have k : heightDifference a z = 0 := sub_eq_zero.mpr g
    rw [k, mul_zero, sub_zero]
    exact ⟨h.symm, rfl⟩

variable (m : ℕ) [EvenSize m]

def normalFrame : ModelSpace CrossingBounds.Cylinder ≃L[ℝ] Skein.Euclidean 2 :=
  ((scaledTangent m 1).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans axes.symm

def site : FramedPoints CrossingBounds.Cylinder where
  sites := {(1, 0)}
  atSite _ _ := normalFrame m

lemma site_support (z : Circle × ℝ) :
    z ∈ TangleCategory.support (MovingLoop.site m).w ↔ z = (1, 0) := by
  rw [spot_support, Finset.mem_coe]
  exact Finset.mem_singleton

def frame (p : CrossingBounds.Profile) (a : HeightAdjustment) : Frame ThickenedPage :=
  pullFrame ThickenedPage (B := CrossingBounds.Cylinder) (normalCoords m p a) (MovingLoop.site m).w

omit [EvenSize m] in
lemma heightDifference_speed (a : HeightAdjustment) (z : ThickenedPage.X)
    (v : ModelSpace ThickenedPage) :
    TangentMap ThickenedPage R (heightDifference a) z v (100 * (show ℝ from v.2) -
        a.differential z.1.1 v.1.1) :=
  let h := TangentMap.self (A := ThickenedPage) z v
  (h.snd.scalar.scale 100).sub (h.fst.fst.outgoingResolution (TangentMap.of (a.smooth _)))

private lemma div_angle {k : ℕ} {A : OpenManifold k} {f : A.X → ℝ} {g : A.X → Circle}
    {x : A.X} {v : ModelSpace A} {u : ℝ} {w : ModelSpace smoothCircle}
    (h : TangentMap A R f x v u) (l : TangentMap A smoothCircle g x v w) :
    TangentMap A smoothCircle (fun y => angle m (f y) / g y) x v
      ((scaledTangent m (angle m (f x) / g x)).symm (u - scaledTangent m (g x) w)) := by
  have s := h.outgoingResolution (tangentMap_angle m _ _)
  refine ⟨s.smooth.divCirc l.smooth, (scaledTangent m (angle m (f x) / g x)).injective ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply, scaledTangent_def]
  change length m * dθ A (fun y => angle m (f y) / g y) x v = _
  erw [s.smooth.dθ_div l.smooth, sub_apply, mul_sub]
  change scaledTangent m (angle m (f x)) (derivAt A smoothCircle (angle m ∘ f) x v) -
    scaledTangent m (g x) (derivAt A smoothCircle g x v) = _
  rw [l.speed, s.speed, ContinuousLinearEquiv.apply_symm_apply]

variable {m} {p : CrossingBounds.Profile} {a : HeightAdjustment} {z : ThickenedPage.X}

private lemma normalCoords_speed (h : On m p a z) (v : ModelSpace ThickenedPage) :
    TangentMap ThickenedPage CrossingBounds.Cylinder (normalCoords m p a) z v
      ((scaledTangent m 1).symm
        (p.position.differential z.1.1 v.1.1 -
          p.tilt z.1.1 * (100 * (show ℝ from v.2) - a.differential z.1.1 v.1.1) -
          scaledTangent m z.1.2 v.1.2),
        (100 * (show ℝ from v.2) - a.differential z.1.1 v.1.1) / 2) := by
  have s := TangentMap.self (A := ThickenedPage) z v
  have g := heightDifference_speed a z v
  have y := s.fst.fst
  have e := (y.outgoingResolution (TangentMap.of (p.position.smooth _))).sub
    ((y.outgoingResolution (TangentMap.of (p.tilt.smooth _))).mul g)
  rw [show heightDifference a z = 0 from sub_eq_zero.mpr h.2, mul_zero, add_zero] at e
  have q := (div_angle m e s.fst.snd).pair (g.div 2)
  have r := congrArg Prod.fst (normalCoords_hit.mpr h)
  unfold normalCoords at r
  dsimp only at q r
  erw [r] at q
  exact q

lemma frame_apply (h : On m p a z) (v : ModelSpace ThickenedPage) :
    axes (MovingLoop.frame m p a z v) =
      (p.position.differential z.1.1 v.1.1 -
        p.tilt z.1.1 * (100 * (show ℝ from v.2) - a.differential z.1.1 v.1.1) -
        scaledTangent m z.1.2 v.1.2,
        (100 * (show ℝ from v.2) - a.differential z.1.1 v.1.1)/2) := by
  change axes ((MovingLoop.site m).w (normalCoords m p a z)
      (derivAt ThickenedPage CrossingBounds.Cylinder (normalCoords m p a) z v)) = _
  rw [(normalCoords_speed h v).speed, normalCoords_hit.mpr h,
      FramedPoints.w, dite_eq_left (show ((1 : Circle), (0 : ℝ)) ∈ (MovingLoop.site m).sites from Finset.mem_singleton_self _)]
  change axes (axes.symm (_, _)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext ((scaledTangent m 1).apply_symm_apply _) rfl

private lemma frame_surj (h : On m p a z) : Surjective (MovingLoop.frame m p a z) := by
  intro w
  refine ⟨((0, (scaledTangent m z.1.2).symm (- (axes w).1 - p.tilt z.1.1 * (2 * (axes w).2))),
    (axes w).2 / 50), axes.injective ?_⟩
  rw [frame_apply h]
  dsimp only
  rw [SmoothGraph.differential_zero, SmoothGraph.differential_zero,
      ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext <;> dsimp only <;> ring

private lemma in_site :
    normalCoords m p a z ∈ TangleCategory.support (MovingLoop.site m).w ↔ On m p a z :=
  (site_support ..).trans normalCoords_hit

lemma support : z ∈ TangleCategory.support (MovingLoop.frame m p a) ↔ On m p a z := by
  refine ⟨fun h => in_site.mp (fun e => h ?_), fun h => surjective_nonzero (frame_surj h)⟩
  exact pullFrame_mono (b' := 0) e

lemma thickenedPage (p : CrossingBounds.Profile) (a : HeightAdjustment) :
    MovingLoop.frame m (p.subtractPeriod m) a = MovingLoop.frame m p a := by
  have e : normalCoords m (p.subtractPeriod m) a = normalCoords m p a := by
    funext z
    rw [Profile.subtractPeriod, normalCoords, Profile.subtract_h, Profile.subtract_k,
      sub_right_comm, angle_sub_length]
    rfl
  unfold MovingLoop.frame
  rw [e]

variable {k : ℕ} {A : OpenManifold k} {s : Set A.X}

private lemma div_circ {f g : A.X → Circle} {x : A.X}
    (h : SmoothGermWithin A smoothCircle f s x) (l : SmoothGermWithin A smoothCircle g s x) :
    SmoothGermWithin A smoothCircle (fun y => f y / g y) s x := by
  obtain ⟨_, h, e⟩ := h
  obtain ⟨_, l, k⟩ := l
  exact ⟨_, h.divCirc l, (e.and k).mono (fun _ h => congrArg₂ (· / ·) h.1 h.2)⟩

lemma family {p : A.X → CrossingBounds.Profile} {a : A.X → HeightAdjustment} (m : ℕ) [EvenSize m]
    (ph : SmoothGraphWide A s (fun x => (p x).position))
    (pk : SmoothGraphWide A s (fun x => (p x).tilt))
    (ah : SmoothGraphWide A s (fun x => (a x).toSmoothGraph)) :
    RegularFamily A ThickenedPage s (fun x => MovingLoop.frame m (p x) (a x)) := by
  intro z hz
  have hc :
      SmoothGermWithin (A.prod ThickenedPage) CrossingBounds.Cylinder
        (fun q => normalCoords m (p q.1) (a q.1) q.2)
      (Prod.fst ⁻¹' s) z := by
    have i := smoothAt_id (A := A.prod ThickenedPage) (x := z)
    have eval {f} (l : SmoothGraphWide A s f) :
        SmoothGermWithin (A.prod ThickenedPage) R (fun q => (f q.1) q.2.1.1)
          (Prod.fst ⁻¹' s) z :=
      (l _ hz).comp (i.fst.pair i.snd.fst.fst).smoothGermWithin hz self_mem_nhdsWithin
    have g : SmoothGermWithin (A.prod ThickenedPage) R (fun q => heightDifference (a q.1) q.2)
        (Prod.fst ⁻¹' s) z :=
      ((smoothAt_const (B := R) (100 : ℝ)).mul
        ((TangentMap.band _ 0).smooth.comp i.snd.snd)).smoothGermWithin.sub (eval ah)
    exact (div_circ ((here_angle m _).smoothAt.compOn
      ((eval ph).sub ((eval pk).mul g)) hz) i.snd.fst.snd.smoothGermWithin).pair
      (g.post (fun x => x/2) (by fun_prop) R.atlas.dim)
  have : T1Space CrossingBounds.Cylinder.X := inferInstanceAs (T1Space (Circle × ℝ))
  apply RegularFamilyAt.pull (w := fun _ => (MovingLoop.site m).w) _ hz hc
  · intro h
    change Surjective (MovingLoop.frame m (p z.1) (a z.1) z.2)
    exact frame_surj (in_site.mp h)
  · exact (regularFrameAt_spot (MovingLoop.site m) _).family

private lemma properFamily {N : Manifold.Collars.CollaredPiece 2}
    {w : A.X → Frame N.inside.toOpenManifold}
    (hw : RegularFamily A N.inside.toOpenManifold s w)
    {K : Set N.inside.X} (hk : IsCompact K) (wk : ∀ p ∈ s, TangleCategory.support (w p) ⊆ K) :
    ProperFamily A N s (fun _ => BoundaryFrame (emptyBoundary N)) w := by
  obtain ⟨d, hd⟩ := N.avoid hk
  have : T2Space N.bd.X := N.orientedBoundary.hausdorff
  refine ⟨constant_spot _, hw, ⟨_, hk.image N.interiorInclusion_embedding.continuous,
    fun _ hp => image_mono (wk _ hp)⟩, d, ?_⟩
  rintro p hp ⟨x, t⟩ ht
  have e : w p (N.body.innerCollar (x, t)) = 0 :=
    by_contradiction fun ne => (hd _ (wk p hp ne)).not_ge
      ((N.interiorDepth_innerCollar x t).trans_le ht.le)
  rw [emptyTangle_boundaryFrame]
  exact pullFrame_mono (b' := 0) e

private def strip : Set ThickenedPage.X := univ ×ˢ
  (Subtype.val ⁻¹' Icc (-(9/10 : ℝ)) (9/10) : Set Band)

private lemma strip_cp : IsCompact strip := by
  have : CompactSpace page.X := inferInstanceAs (CompactSpace (Circle × Circle))
  refine isCompact_univ.prod
    (IsInducing.isCompact_iff IsInducing.subtypeVal |>.mpr ?_)
  rw [image_preimage_eq_inter_range, Subtype.range_val]
  rw [inter_eq_self_of_subset_left (show Icc _ _ ⊆ Band from fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
  exact isCompact_Icc

variable (M : AnnularWords.Models) (m : ℕ) [EvenSize m]

lemma proper {p : A.X → CrossingBounds.Profile} {a : A.X → HeightAdjustment}
    (ph : SmoothGraphWide A s (fun x => (p x).position))
    (pk : SmoothGraphWide A s (fun x => (p x).tilt))
    (ah : SmoothGraphWide A s (fun x => (a x).toSmoothGraph)) :
    ProperFamily A M.torus.cylinder s (fun _ => BoundaryFrame (emptyBoundary M.torus.cylinder))
      (fun x => MovingLoop.frame m (p x) (a x)) := by
  refine properFamily (family m ph pk ah) strip_cp ?_
  intro x _ z hz
  have e := (MovingLoop.support.mp hz).2
  have h := abs_le.mp ((a x).bound z.1.1)
  exact ⟨trivial, (show z.2.val ∈ Icc (-(9/10) : ℝ) (9/10)
    by constructor <;> linarith)⟩

private def ofRegularFamily {N : Manifold.Collars.CollaredPiece 2}
    {w : A.X → Frame N.inside.toOpenManifold}
    (h : ProperFamily A N s (fun _ => BoundaryFrame (emptyBoundary N)) w)
    (x : A.X) (hx : x ∈ s) : DecoratedTangle (emptyBoundary N) :=
  unphasedDecoratedTangle _ (ofRegularFrameAt (w := w x)
    (fun z => (h.inner (x, z) hx).slice hx)
    (by obtain ⟨d, k⟩ := h.collar; exact ⟨d, k x hx⟩)
    (by obtain ⟨K,c,k⟩ := h.compact; exact ⟨K,c,k x hx⟩))

private lemma constSmoothGraph (a : SmoothGraph) : SmoothGraphWide R univ (fun _ => a) :=
  fun _ _ => ((a.smooth _).comp smoothAt_snd).smoothGermWithin

def loopAtHeight (p : CrossingBounds.Profile) (a : HeightAdjustment) :
    DecoratedTangle (emptyBoundary M.torus.cylinder) :=
  ofRegularFamily (proper M m (p := fun _ => p) (a := fun _ => a)
    (constSmoothGraph _) (constSmoothGraph _) (constSmoothGraph _)) 0 trivial

lemma frame_eq (p : CrossingBounds.Profile) (a : HeightAdjustment) :
    WeightedTangle.frame (loopAtHeight M m p a) = MovingLoop.frame m p a := rfl

theorem loopAtHeight_plot {P : Topology.Prism} {p : P → CrossingBounds.Profile}
    {a : P → HeightAdjustment}
    (h : SmoothProfiles p) (k : SmoothGraphFamily (fun x => (a x).toSmoothGraph)) :
    DecoratedTanglePlot (fun x => loopAtHeight M m (p x) (a x)) := by
  unfold DecoratedTanglePlot
  filter_upwards [Topology.AffinePlot.IsPlot.cover h.position,
      Topology.AffinePlot.IsPlot.cover h.tilt, Topology.AffinePlot.IsPlot.cover k]
    with q ph pk ah
  intro ρ hρ
  apply DecoratedTangleFamilyOn.of_unphased
  have ext {f : q.v → SmoothGraph} (hf : SmoothGraph.plot.Segment q.cell f) :
      SmoothGraphWide (vec P.E) q.v (f ∘ ρ) :=
    hf.admissible (E := P.E) (g := f ∘ ρ) (fun x => congrArg f (hρ x))
  exact proper M m (p := fun x => p (q.i (ρ x))) (a := fun x => a (q.i (ρ x)))
    (ext ph) (ext pk) (ext ah)

end MovingLoop
end CrossingBounds

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.TangleCategory Skein.PhasedTangle Skein.Cylinder Skein.WeightedTangle

section Extra

variable {N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary N}
  (a : DecoratedTangle s) (b : DecoratedTangle (emptyBoundary N))

/-- At colour 1 add a wire with empty boundary, allowing collisions. -/
def twoWeightLabel (c : ℝ) : DecoratedTangle ((Site.weightZero s ⟨a⟩).fiber c) :=
  if e : c = 1 then changeBoundary b (by
    change _ = BoundaryFrame (boundarySlice _ _ _)
    rw [boundarySlice, e, ite_eq_right one_ne_zero])
  else (RegularTangle.weightZero a).fiber c

private lemma twoWeightsBlank {c : ℝ} (c0 : c ≠ 0) (c1 : c ≠ 1) :
    frame (twoWeightLabel a b c) = 0 := by
  rw [twoWeightLabel, dite_eq_right c1]
  exact RegularTangle.weightZero_weightZero a c c0

def twoWeights : ColoredTangle (Site.weightZero s ⟨a⟩) where
  fiber := twoWeightLabel a b
  finiteWeights := by
    change ∀ᶠ c in cofinite, _ = 0
    filter_upwards [eventually_cofinite_ne (0 : ℝ), eventually_cofinite_ne (1 : ℝ)]
      with _ c0 c1 using twoWeightsBlank a b c0 c1

lemma twoWeights_zero : (twoWeights a b).profile 0 = frame a := by
  change frame (twoWeightLabel ..) = _
  rw [twoWeightLabel, dite_eq_right zero_ne_one]
  exact RegularTangle.weightZero_w a

lemma twoWeights_one : (twoWeights a b).profile 1 = frame b := by
  change frame (twoWeightLabel ..) = _
  rw [twoWeightLabel, dite_eq_left rfl]
  rfl

lemma twoWeights_other {c : ℝ} (c0 : c ≠ 0) (c1 : c ≠ 1) :
    (twoWeights a b).profile c = 0 :=
  twoWeightsBlank a b c0 c1

lemma twoWeights_smoothFamily {P : Topology.Prism} {s : P → WeightedTangle.Boundary N}
    {a : ∀ p, DecoratedTangle (s p)}
    {b : P → DecoratedTangle (emptyBoundary N)} (ha : DecoratedTanglePlot a)
      (hb : DecoratedTanglePlot b) :
    ColoredTanglePlot (fun p => twoWeights (a p) (b p)) := by
  constructor
  · intro c
    change DecoratedTanglePlot (fun p => twoWeightLabel (a p) (b p) c)
    unfold twoWeightLabel
    split_ifs
    · exact changeBoundary_plot hb _
    · exact (RegularTanglePlot.weightZero ha).1 c
  · change ∀ᶠ c in cofinite, _ = 0
    filter_upwards [eventually_cofinite_ne (0 : ℝ), eventually_cofinite_ne (1 : ℝ)]
      with _ c0 c1 using funext (fun _ => twoWeights_other _ _ c0 c1)

end Extra

variable (M : AnnularWords.Models) (m : ℕ) [EvenSize m]

def footBoxPoint : PhasedTangle.Boundary .bare M.torus.toOpenManifold :=
  (Boundary.bare (Y := M.torus) (feet M m) (feet M m)).src

abbrev edge : Cylinder.Boundary .bare M.torus := Boundary.unit (footBoxPoint M m)

abbrev through : DecoratedTangle (edge M m).signature :=
  CylinderReparam.constantDecoration (footBoxPoint M m)

abbrev ambientBoundary : WeightedTangle.Site M.torus.cylinder :=
  Site.weightZero (edge M m).signature ⟨through M m⟩

def raisedLink (p : CrossingBounds.Profile) (a : HeightAdjustment) :
    ColoredTangle (ambientBoundary M m) :=
  twoWeights (through M m) (MovingLoop.loopAtHeight M m p a)

abbrev linkWithLoop (p : CrossingBounds.Profile) := raisedLink M m p 0

lemma through_w :
    frame (through M m) = pullFrame ThickenedPage (B := page) Prod.fst (feet M m).w :=
  congrArg Field.frame (ExtendedDecoration.act_through _)

lemma through_support (z : ThickenedPage.X) :
    z ∈ TangleCategory.support (frame (through M m)) ↔ ∃ i : Fin m, foot i = z.1 := by
  rw [through_w]
  have e : _ ↔ z.1 ∈ TangleCategory.support (feet M m).w :=
    not_congr (cancel_d (b := (feet M m).w) (b' := 0)
      (A := ThickenedPage) (B := page) (x := z) surj_fst)
  rw [spot_support] at e
  exact e.trans (feet_sites M m z.1)

variable {m}

lemma through_frame {z : ThickenedPage.X} {i : Fin m} (e : foot i = z.1)
    (v : ModelSpace ThickenedPage) :
    axes (frame (through M m) z v) =
      (- scaledTangent m z.1.2 v.1.2, - alternatingSign i * scaledTangent m z.1.1 v.1.1 / 2) := by
  erw [through_w, pullFrame_fst, ← e, feet_w]
  exact inverseChartDeriv_apply i _

variable (m)

lemma raisedLink_weight_zero (p : CrossingBounds.Profile) (a : HeightAdjustment) :
    (raisedLink M m p a).profile 0 = frame (through M m) :=
  twoWeights_zero _ _

lemma raisedLink_weight_one (p : CrossingBounds.Profile) (a : HeightAdjustment) :
    (raisedLink M m p a).profile 1 = MovingLoop.frame m p a :=
  (twoWeights_one _ _).trans (MovingLoop.frame_eq ..)

lemma raisedLink_otherWeight (p : CrossingBounds.Profile) (a : HeightAdjustment) {c : ℝ}
    (c0 : c ≠ 0) (c1 : c ≠ 1) :
    (raisedLink M m p a).profile c = 0 :=
  twoWeights_other _ _ c0 c1

lemma raisedLink_subtractPeriod (p : CrossingBounds.Profile) (a : HeightAdjustment) :
    raisedLink M m (p.subtractPeriod m) a = raisedLink M m p a := by
  apply ColoredTangle.by_profile
  funext c
  rcases eq_or_ne c 0 with rfl|c0
  · rw [raisedLink_weight_zero, raisedLink_weight_zero]
  rcases eq_or_ne c 1 with rfl|c1
  · rw [raisedLink_weight_one, raisedLink_weight_one, MovingLoop.thickenedPage]
  rw [raisedLink_otherWeight _ _ _ _ c0 c1, raisedLink_otherWeight _ _ _ _ c0 c1]

lemma linkWithLoop_subtractPeriod (p : CrossingBounds.Profile) :
    linkWithLoop M m (p.subtractPeriod m) = linkWithLoop M m p :=
  raisedLink_subtractPeriod ..

variable {m}

lemma linkWithLoop_carry (p : CrossingBounds.Profile) (i : Fin m) :
    linkWithLoop M m (p.carry i) = linkWithLoop M m p := by
  rw [Profile.carry]
  split
  · exact linkWithLoop_subtractPeriod ..
  · rfl

variable (m) {P : Topology.Prism}

lemma SmoothProfiles.high {p : P → CrossingBounds.Profile} (hp : SmoothProfiles p)
    {a : P → HeightAdjustment}
    (ha : SmoothGraphFamily (fun x => (a x).toSmoothGraph)) :
    ColoredTanglePlot (fun x => raisedLink M m (p x) (a x)) :=
  twoWeights_smoothFamily (.const _) (MovingLoop.loopAtHeight_plot M m hp ha)

lemma SmoothProfiles.low {p : P → CrossingBounds.Profile} (hp : SmoothProfiles p) :
    ColoredTanglePlot (fun x => linkWithLoop M m (p x)) :=
  hp.high M m (.const _)

/-- Profile winds free of the feet. -/
def Regular (p : CrossingBounds.Profile) :=
  ∀ i : Fin m, angle m (p.position (foot i).1) ≠ (foot i).2

variable {M m} {p : CrossingBounds.Profile} {a : HeightAdjustment}

lemma raisedLink_intersection {c d : ℝ} {z : ThickenedPage.X}
    (hc : z ∈ TangleCategory.support ((raisedLink M m p a).profile c))
    (hd : z ∈ TangleCategory.support ((raisedLink M m p a).profile d))
    (cd : c ≠ d) :
    MovingLoop.On m p a z ∧ ∃ i : Fin m, foot i = z.1 := by
  have h {c : ℝ} (hc : z ∈ TangleCategory.support ((raisedLink M m p a).profile c)) : c = 0 ∨ c = 1 :=
    or_iff_not_imp_left.mpr fun c0 =>
      by_contradiction fun c1 => hc (congrFun (raisedLink_otherWeight _ _ _ _ c0 c1) _)
  suffices z ∈ TangleCategory.support ((raisedLink M m p a).profile 1) ∧
      z ∈ TangleCategory.support ((raisedLink M m p a).profile 0) by
    rw [raisedLink_weight_one, raisedLink_weight_zero] at this
    exact ⟨MovingLoop.support.mp this.1, (through_support ..).mp this.2⟩
  rcases h hc with rfl|rfl <;> rcases h hd with rfl|rfl
  · exact (cd rfl).elim
  · exact ⟨hd, hc⟩
  · exact ⟨hc, hd⟩
  · exact (cd rfl).elim

lemma raisedLink_disjointWeights_iff :
    DisjointWeights (raisedLink M m p a).profile ↔ CrossingBounds.Regular m p := by
  constructor
  · intro h i e
    let z : ThickenedPage.X := (foot i,
      ⟨a (foot i).1/100, by
        have := abs_le.mp (a.bound (foot i).1)
        constructor <;> linarith⟩)
    have u : MovingLoop.On m p a z :=
      ⟨e.symm, show 100 * (a (foot i).1/100) = a (foot i).1 by ring⟩
    have b : z ∈ TangleCategory.support (frame (through M m)) :=
      (through_support ..).mpr ⟨i, rfl⟩
    exact zero_ne_one (h 0 1 z (by rw [raisedLink_weight_zero]; exact b)
      (by rw [raisedLink_weight_one]; exact MovingLoop.support.mpr u))
  · intro r c d z hc hd
    refine by_contradiction fun ne => ?_
    obtain ⟨hz, i, e⟩ := raisedLink_intersection hc hd ne
    exact r i (by rw [e]; exact hz.1.symm)

lemma linkWithLoop_disjointWeights_iff :
    DisjointWeights (linkWithLoop M m p).profile ↔ CrossingBounds.Regular m p :=
  raisedLink_disjointWeights_iff

end CrossingBounds

end

end OAI.Geometry.ExoticSphere
