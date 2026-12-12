import OAI.Geometry.ExoticSphere.Annulus.Additivity
import OAI.Geometry.ExoticSphere.PageResolution.WeightZeroGeneration
import OAI.Geometry.Skein.SolidTorus.ParallelWords

/-!
Rotation and inversion of a straight row yield representatives of the same annular word.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace PageResolution

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation
open Decomposition Skein.EnhancedSewing Pages.PlanarCurves
open Holonomy Skein.SolidTorus Skein.TangleCategory AnnularWords

namespace RotatedRows

private abbrev swap := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ

def quarterTurn := (swap.trans (signedFrame false)).trans (signedFrame true).symm

lemma quarterTurn_apply (v : ℝ × ℝ) : quarterTurn v = (-v.2, v.1) := by
  apply (signedFrame true).injective
  rw [quarterTurn]
  change signedFrame true ((signedFrame true).symm _) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext i
  fin_cases i
  · exact (signedFrame_zero false (v.2, v.1)).trans (signedFrame_zero true (-v.2, v.1)).symm
  exact (signedFrame_one false (v.2, v.1)).trans (signedFrame_one true (-v.2, v.1)).symm

lemma quarterTurn_sign (x : Disk.X) :
    map quarterTurn 2 (Disk.orientation.field x) = Disk.orientation.field x := by
  have rev : map swap 2 (Disk.orientation.field x) = -(Disk.orientation.field x) := by
    let e := Manifold.Orientation.realLine.atlas.dim
    let u := Manifold.Orientation.realBasis.orientation
    change map swap 2 (Manifold.Orientation.RightFirst.mul e e u u) =
      -(Manifold.Orientation.RightFirst.mul e e u u)
    simpa using! Manifold.Orientation.RightFirst.swap e e u u
  let b := (signedFrame true).symm
  have t : map b 2 (standardOrientation 2) = Disk.orientation.field x := by
    have a : map (signedFrame true) 2 (Disk.orientation.field x) = standardOrientation 2 :=
      signedFrame_shift true x
    rw [← a, show b = (signedFrame true).symm from rfl, map_symm, Equiv.symm_apply_apply]
  rw [quarterTurn, ← map_trans, ← map_trans, rev, Manifold.TangentOrientation.map_neg, signedFrame_shift]
  change map b 2 (- -standardOrientation 2) = _
  exact (congrArg (map b 2) (neg_neg (standardOrientation 2))).trans t

def turn (c : Skein.TangleCategory.Configuration Disk) :
    Skein.TangleCategory.Configuration Disk where
  sites := c.sites
  atSite p h := quarterTurn.trans (c.atSite p h)

lemma signedConfiguration {h} {x : Word h} {p c}
    (e : SignedConfiguration disk x p c) :
    SignedConfiguration disk x p (turn c) := by
  refine ⟨e.inj, e.hit, fun i => ?_⟩
  have k := (e.hit _).mpr (mem_range_self i)
  rw [← e.sign]
  apply Bool.eq_iff_iff.mpr
  erw [StrandPlacement.plus (turn c) _ k, StrandPlacement.plus _ _ k]
  change map (quarterTurn.trans _) _ _ = _ ↔ _
  rw [← map_trans, quarterTurn_sign]
  rfl

lemma spoke_turn (c : Skein.TangleCategory.Configuration Disk) (p : annulusInterior.X) (v) :
    verticalFrame (turn c) p v = verticalFrame c p ((v.1.1, -v.2), v.1.2) := by
  rw [verticalFrame_eval, verticalFrame_eval]
  by_cases k : (p.1.2, p.2) ∈ c.sites
  · erw [FramedPoints.w, dite_eq_left k, FramedPoints.w, dite_eq_left k]
    change c.atSite _ k (quarterTurn _) = _
    rw [quarterTurn_apply]
    rfl
  erw [FramedPoints.w, dite_eq_right k, FramedPoints.w, dite_eq_right k]
  rfl

lemma turn_turn (c : Skein.TangleCategory.Configuration Disk) :
    verticalFrame (turn (turn c)) = - verticalFrame c := by
  funext p
  apply DFunLike.ext
  intro v
  rw [spoke_turn, spoke_turn]
  change _ = -(verticalFrame c _ _)
  rw [verticalFrame_eval, verticalFrame_eval]
  exact _root_.map_neg (c.w (p.1.2, p.2)) (v.1.2, v.2)

lemma turned {x : Signs} {s c} (h : ParallelCircles x s (verticalFrame c)) :
    RotatedCircles x s (verticalFrame (turn c)) := by
  refine ⟨h.mono, ?_, fun i z v => ?_⟩
  · rw [← h.axis, verticalFrame_supp, verticalFrame_supp]; rfl
  rw [spoke_turn, (h.form i z _).1, (h.form i z _).2]
  cases x.sign i <;> simp

lemma realizesConfiguration {h} (x : Word h) {s} (k : StrictMono s) :
    ∃ c, SignedConfiguration disk x (fun i => (0, s i)) c ∧ ParallelCircles x.toSigns s
      (verticalFrame c) :=
  ⟨_, wordPoints_realizesWord x (fun _ _ e => k.injective (congrArg Prod.snd e)),
      wordFrame_rows x k⟩

end RotatedRows

lemma turned_realizesWord {h} {x : Word h} {s} {y : PhasedTangle (annulusBoundary h)}
    (e : RotatedCircles x.toSigns s y.tangle.w) :
    RealizesWord disk x (fun i => (0, s i)) y := by
  obtain ⟨c, j, k⟩ := RotatedRows.realizesConfiguration x e.mono
  exact ⟨_, RotatedRows.signedConfiguration j, e.unique (RotatedRows.turned k)⟩

lemma negRows_realizesWord {h} {x : Word h} {s} {y : PhasedTangle (annulusBoundary h)}
    (e : ParallelCircles x.toSigns s (-y.tangle.w)) :
    RealizesWord disk x (fun i => (0, s i)) y := by
  obtain ⟨c, j, k⟩ := RotatedRows.realizesConfiguration x e.mono
  refine ⟨_, RotatedRows.signedConfiguration (RotatedRows.signedConfiguration j), ?_⟩
  change _ = verticalFrame _
  rw [RotatedRows.turn_turn, ← rows_unique e k, neg_neg]

lemma RealizesRow.realizesWord {h} {x : Word h} {y : PhasedTangle (annulusBoundary h)}
    (e : RealizesRow x.toSigns y.tangle.w) :
    ∃ p, RealizesWord disk x p y := by
  obtain ⟨s,h|h|h⟩ := e
  · exact ⟨_, rows_pearls h⟩
  · exact ⟨_, negRows_realizesWord h⟩
  exact ⟨_, turned_realizesWord h⟩

section
open Annulus.MixedDiagrams Skein.PhasedTangle

lemma turned_exist (g : FramedDiagrams) (x : Signs) {s} (e : StrictMono s) :
    ∃ y : PhasedTangle (annulusBoundary .bare), RotatedCircles x s y.tangle.w := by
  obtain ⟨c, _, k⟩ := RotatedRows.realizesConfiguration (Word.ofSigns x) e
  obtain ⟨t, a⟩ := g.exists_tangle_with_framing (verticalFrame_regular (RotatedRows.turn c))
    (g.live_bare (i := site (annulusBoundary .bare)) rfl _)
  exact ⟨basedTangle _ t, a.symm ▸ RotatedRows.turned k⟩

end

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {R : PhasedCategories} {H : Morita.PerfectHulls}

lemma isomorphic_pearl {T : ProductChart} {h} (r : StrandRepresentation T R h) {x : Word h}
    {p q y z}
    (a : RealizesWord T x p y) (b : RealizesWord T x q z) :
    (T.SurfaceCategory R h).Isomorphic y z := by
  let w := r.toRepresentation
  have l : Intertwines x x 1 := by
    have e := w.intertwines (i := a.framedWord) (j := a.framedWord) ((T.SurfaceCategory R h).one y)
    rw [w.one] at e
    exact e
  obtain ⟨u, hu, eu⟩ := (w.range a.framedWord b.framedWord _).mp l
  obtain ⟨v, hv, ev⟩ := (w.range b.framedWord a.framedWord _).mp l
  refine ⟨⟨u, hu, v, hv, w.ext_elem (i := b.framedWord) (j := b.framedWord)
        (by simpa using hu.mul hv)
    ((T.SurfaceCategory R h).underlying.one_degree _) ?_, w.ext_elem (i := a.framedWord) (j := a.framedWord)
      (by simpa using hv.mul hu) ((T.SurfaceCategory R h).underlying.one_degree _) ?_⟩⟩
  · rw [w.mul (j := a.framedWord), eu, ev, w.one]
    exact one_mul (1 : RepHom x x)
  · rw [w.mul (j := b.framedWord), ev, eu, w.one]
    exact one_mul (1 : RepHom x x)

private local instance : LocallyCompactSpace Band := isOpen_Ioo.locallyCompactSpace

lemma annulusBoundary_zero : Subsingleton (Topology.HermitianLine.Hc annulusInterior.X 0) :=
  VertexCharge.bandSuspension_0 (X := Circle × Band)

lemma annulusBoundary_one : Subsingleton (Topology.HermitianLine.Hc annulusInterior.X 1) :=
  ⟨fun _ _ => (VertexCharge.bandSuspension (X := Circle × Band) (by decide : 0 < 2)).symm.injective
    (VertexCharge.bandSuspension_0.allEq ..)⟩

lemma forgetAnnularPhase_ff {F : Skein.TangleOperad.PerfectAction H R}
    (l : F.action.ForgetFullyFaithful) :
    (forgetAnnularPhase F).underlying.FullyFaithful :=
  l _ annulusBoundary_zero annulusBoundary_one

lemma rowInvariance {F : Skein.TangleOperad.PerfectAction H R} (P : F.action.OperadLaws)
    (l : F.action.ForgetFullyFaithful)
    (g : Annulus.MixedDiagrams.FramedDiagrams) (r : StrandRepresentation disk R .bare) :
    RowInvariance F where
  forgetPhase_fullyFaithful := forgetAnnularPhase_ff l
  turned := turned_exist g
  bare x {_ _} a b := by
    obtain ⟨_, a⟩ := a.realizesWord (x := Word.ofSigns x)
    obtain ⟨_, b⟩ := b.realizesWord (x := Word.ofSigns x)
    exact (isomorphic_pearl r a b).map (annulusHull H R .bare).inclusionFunctor
  lit y := P.erase_actual (annulusBoundaryColor .lifted) (Skein.PhasedTangle.decoratedTangle y)

end PageResolution

end

end OAI.Geometry.ExoticSphere

/-! ## Generating the bare annulus -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Decomposition Skein.EnhancedSewing Pages.PlanarCurves Manifold.PlanarMulticurve
  Annulus.BandDuality AnnularWords
open Annulus.MixedDiagrams Skein.SolidTorus

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {b : CylinderOps} {F : Skein.TangleOperad.PerfectAction H R}

lemma amount_word (k : ℤ) : ∃ x : Word .bare, x.weight = k := by
  induction k using Int.induction_on with
  | zero => exact ⟨.nil,Word.weight_nil⟩
  | succ n ih =>
    obtain ⟨x, e⟩ := ih
    exact ⟨x.append (.letter true), by rw [Word.weight_append, e, Word.weight_letter]; rfl⟩
  | pred n ih =>
    obtain ⟨x, e⟩ := ih
    exact ⟨x.append (.letter false), by rw [Word.weight_append, e, Word.weight_letter]; rfl⟩

variable [BoundaryClassification] (p : DiagramData F) (d : PhaseErasure R)
    {c : WordRealization .bare models.annulus} (s : HasStraightRows models c)

include p d s

lemma built_zero (x : PhasedTangle (annulusBoundary .bare)) (e : weight x = 0) :
    (SurfaceCategory R .bare models.annulus).BuiltFrom (range c.obj) x := by
  choose z hz using (straight_iff _).mp s
  choose y hy using fun (w : Word .lifted) =>
    exists_lift_of_parallelCircles p.bareEvaluation.toFramedDiagrams (c.obj w.erase) (hz _) (w.balanced rfl)
  have card (w : Word .lifted) : RealizesRow w.toSigns (y w).tangle.w := by
    change RealizesRow w.erase.toSigns (y w).forget.tangle.w
    rw [hy]
    exact .straight s _
  have g : (SurfaceCategory R .lifted models.annulus).Generates y :=
    unbag (S := SurfaceCategory R .lifted models.annulus) (annulusHull H R .lifted) y (BalancedWords.lit_generator p y card)
  obtain ⟨x, rfl⟩ := exists_lift_of_weight_zero p.bareEvaluation.toFramedDiagrams x e
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.map
    (d.erase (annulusBoundary .lifted)) (g.builtFrom x) ?_
  rintro _ ⟨w, rfl⟩
  exact .of ⟨_, (hy w).symm⟩

lemma bare_generator (f : TensorIso R b c) (w : Representation id
      (S := SurfaceCategory R .bare models.annulus) c.obj) :
    (SurfaceCategory R .bare models.annulus).Generates c.obj := by
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff.mpr (fun y => ?_)
  obtain ⟨x, hx⟩ := amount_word (- chargeIso (weight y))
  obtain ⟨z, hz⟩ := amount_word (chargeIso (weight y))
  have k : (z.append x).weight = 0 := by rw [Word.weight_append,hz,hx,add_neg_cancel]
  refine composeLabels_transfer p.operations b (z := c.obj z) (x := c.obj x) ?_ ?_
    (built_zero p d s _ ?_)
  · exact ⟨(w.nil_retract _ k).some.trans ((f.app z x).symm.retract)⟩
  · rintro _ ⟨t, rfl⟩
    exact CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic
      (.of ⟨z.append t, rfl⟩) ⟨(f.app z t).symm⟩
  apply chargeIso.injective
  obtain ⟨_, a⟩ := (straight_iff _).mp s x
  have xw : chargeIso (weight (c.obj x)) = x.weight := rows_charge a
  rw [composeLabels_weight R p.bareEvaluation.toFramedDiagrams, map_add]
  erw [xw, hx, neg_add_cancel, map_zero]

omit s

theorem annularGeneration (e : (d.forgetPhase (annulusBoundary .lifted)).FullyFaithful) :
    AnnularGeneration F d b where
  erase_fullyFaithful := e
  ff := p.rowInvariance.forgetPhase_fullyFaithful
  windingEquiv := ⟨chargeIso, fun _ _ _ h => rows_charge h⟩
  admits_phase := exists_lift_of_parallelCircles p.bareEvaluation.toFramedDiagrams
  lit := lit_generator p
  bare _ s := bare_generator p d s

end PageResolution

end

end OAI.Geometry.ExoticSphere
