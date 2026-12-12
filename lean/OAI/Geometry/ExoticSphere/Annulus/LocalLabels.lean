import OAI.CategoryTheory.BigradedDG.Morita.DiagonalRetracts
import OAI.Geometry.ExoticSphere.Disk.MarkedMatchings

/-!
Construct labels for a local filling and compare their disk evaluations before and after forgetting
the lift.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

structure DotEvaluation (F : Skein.TangleOperad) where
  diagramSystem : F.OperadLaws
  diskRules : CrossingLaws F diagramSystem
  faithfulOnVented : F.ForgetFullyFaithful

open Manifold.Gluing Skein Manifold.Cutting

variable {F : TangleOperad} {h : PhaseMode}

structure InhabitedPort where
  port : Ends
  inhabited : Nonempty port.DiskTangle

lemma InhabitedPort.ext {a b : InhabitedPort} (e : a.port = b.port) : a = b := by
  cases a; cases b; congr

open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc in
lemma box_vanish {n : ℕ} (hn : n < 3) :
    Subsingleton (Hc Manifold.Collars.planeCylinder.inside.X n) := by

  let e : Band ≃ₜ ℝ := by
    have h : Band = Metric.ball (0:ℝ) 1 := by simp [Band, Real.ball_eq_Ioo]
    rw [h]
    exact (Hc.ball (0 : ℝ) 1 zero_lt_one).symm
  let d : Manifold.Collars.DiskPoint ≃ₜ Skein.Euclidean 2 :=
    (Hc.ball (0 : Skein.Euclidean 2) 1 zero_lt_one).symm
  exact vanish_homeo (d.prodCongr e) (vanish_vector (by
    simpa [Module.finrank_prod, Skein.Euclidean] using hn))

/-- Twist a signature using a raw tangle. -/
private def underlyingSignature {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M}
    (a : TangleCategory.Tangle M p) :
    (h : PhaseMode) → Background h M
  | .bare => unphasedBackground M p
  | .lifted => addBackground a

def tangleSignature {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M}
    (a : TangleCategory.Tangle M p) (h : PhaseMode) :
    Background h M :=
  { underlyingSignature a h with
    boundary := { (underlyingSignature a h).boundary with
      points := p
      compatible := by cases h <;> exact (underlyingSignature a _).boundary.compatible
      trivialAtInfinity := by cases h <;> exact (underlyingSignature a _).boundary.trivialAtInfinity } }

namespace InhabitedPort
variable (c : InhabitedPort)

abbrev sig (h : PhaseMode) : Background h Manifold.Collars.planeCylinder :=
  tangleSignature (Classical.choice c.inhabited) h

abbrev site (h : PhaseMode) : TangleOperad.Color h Manifold.Collars.planeCylinder :=
  TangleOperad.Color.ofBackground (c.sig h)

lemma act (h : PhaseMode) (a : c.port.DiskTangle) :
    ∃ b : DecoratedTangle (c.sig h), b.tangle = a := by
  cases h
  · exact ⟨unphasedDecoratedTangle _ _, rfl⟩
  · exact lift_vanish (box_vanish (by decide)) (c.sig .lifted) a

abbrev category (F : TangleOperad) (h : PhaseMode) := F.category (c.site h)

def forgetLift (F : TangleOperad) : (h : PhaseMode) → c.category F h ⥤ₕ F.disk c.port
  | .bare => (F.disk c.port).identity
  | .lifted => F.forgetPhase _

end InhabitedPort

namespace DotEvaluation
variable (R : DotEvaluation F)
include R

lemma ff (c : InhabitedPort) (h : PhaseMode) : (c.forgetLift F h).underlying.FullyFaithful := by
  cases h
  · let S := F.disk c.port
    change S.identity.underlying.FullyFaithful
    intro x y
    change Bijective (S.identity.mapCohomology (x := x) (y := y))
    rw [show (⇑S.identity.mapCohomology : S.cohomology x y → S.cohomology x y) =
        id from funext CategoryTheory.BigradedDG.Morita.BundledCategory.identity_h]
    exact bijective_id
  · exact R.faithfulOnVented _ (box_vanish (by decide)) (box_vanish (by decide))

lemma actual (c : InhabitedPort) (a : DecoratedTangle (c.sig h)) :
    (F.disk c.port).Isomorphic
      ((c.forgetLift F h).obj (F.objectOfTangle (c.site h) a))
        (F.objectOfTangle c.port.index a.forget) := by
  cases h
  · have : a.forget = a := DecoratedTangle.unphased_ext rfl
    rw [this]
    exact .refl ..
  · exact R.diagramSystem.erase_actual (c.site .lifted) a

lemma dense (c : InhabitedPort) (h : PhaseMode) (y : F.disk c.port) :
    ∃ x, (F.disk c.port).Isomorphic y ((c.forgetLift F h).obj x) := by
  refine (F.closedUnderConesAndRetracts (c.site h)).essential (R.ff c h)
    (((R.diagramSystem.generates c.port.index).builtFrom y).bind ?_)
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, e⟩ := c.act h a.tangle
  have t := R.actual c b
  rw [show b.forget = a from DecoratedTangle.unphased_ext e] at t
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic (.of ⟨_, rfl⟩) t

variable {I J : Type}

lemma «over» (c : InhabitedPort) (h : PhaseMode) (y : (F.disk c.port).Dotted I) :
    ∃ x, ((c.forgetLift F h).dotted x).DotIsomorphic y := by
  obtain ⟨x, e⟩ := R.dense c h y.obj
  obtain ⟨z, -, t⟩ := exists_over (R.ff c h) x y e.symm.some.change
  exact ⟨z, t⟩

omit R in
lemma forgetLift_bare (c : InhabitedPort) (x : (F.disk c.port).Dotted I) :
    (c.forgetLift F .bare).dotted x = x := by
  cases x
  change ((F.disk c.port).identity.dotted _ : (F.disk c.port).Dotted I) = _
  dsimp only [CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.dotted]
  congr 1
  exact funext (fun i => CategoryTheory.BigradedDG.Morita.BundledCategory.identity_h _)

/-- Evaluating inside a disk erases compatibly. -/
lemma eval [Finite J] (c : J → InhabitedPort) (k : InhabitedPort)
    (p : Insertion (fun j => (c j).sig h) (k.sig h))
    {A : J → Type}
    (x : ∀ j, ((c j).category F h).Dotted (A j)) :
    ((k.forgetLift F h).dotted (R.diagramSystem.insertDots (fun j => (c j).site h)
          (k.site h) p x)).DotIsomorphic
      (R.diagramSystem.insertDots (fun j => (c j).port.index) k.port.index p.forget
        (fun j => ((c j).forgetLift F h).dotted (x j))) := by
  cases h
  · rw [show p.forget = p from Insertion.unphased_ext (fun _ => rfl) rfl]
    rw [show (fun j => ((c j).forgetLift F .bare).dotted (x j)) = x from
      funext (fun j => forgetLift_bare (c j) (x j)), forgetLift_bare]
    exact .refl _
  · exact R.diagramSystem.erase_dotted (fun j => (c j).site .lifted) (k.site .lifted) p x

end DotEvaluation

/-- Restricting the set of names. -/
private lemma noncrossing_restrict {I K : Type} {s : Pairing I} (hs : s.Noncrossing)
    (t : Pairing K) (r : t.name → s.name) (inj : Injective r)
    (w : t.west.map r = s.west) (e : t.east.map r = s.east) : t.Noncrossing := by
  classical
  have := hs.finite
  have ck {G : Type} [Group G] (h : s.Check G) : t.Check G := by
    intro f
    obtain ⟨g, rfl⟩ : ∃ g, f = g ∘ r :=
      ⟨extend r f 1, funext fun _ => (inj.extend_apply f 1 _).symm⟩
    rw [← List.map_map, ← List.map_map, w, e]
    exact h g
  refine ⟨Finite.of_injective _ inj, ?_, ck hs.tally, ck hs.planar⟩
  intro _ _ a
  rw [← List.count_map_of_injective _ r inj, w, ← List.count_map_of_injective t.east r inj, e]
  exact hs.twice _

private lemma tl_of_bubble {I : Type} {b : Coloring I} (tl : b.addCircle.TemperleyLieb) :
    b.TemperleyLieb := by
  classical
  let ⟨⟨p, _⟩⟩ := tl.nonempty
  obtain ⟨s, hs, ⟨z⟩⟩ := tl
  let f (i : Bool) := z.e (p, i)
  let d := s.mark none
  have diff : f false d ≠ f true d := by
    have e (i : Bool) : f i d = i := z.mark none (p, i)
    rw [e, e]; decide
  let P (a) := a ≠ d

  have w : ∀ a ∈ s.west, P a := by
    have hw : s.west.map (f false) = s.west.map (f true) :=
      (z.west (p, false)).trans (z.west (p, true)).symm
    rintro a ha rfl
    exact diff (List.map_inj_left.mp hw _ ha)
  have e : ∀ a ∈ s.east, P a := by
    have he : s.east.map (f false) = s.east.map (f true) :=
      (z.east (p, false)).trans (z.east (p, true)).symm
    rintro a ha rfl
    exact diff (List.map_inj_left.mp he _ ha)
  have m i : P (s.mark (some i)) := by
    intro eq
    apply diff
    rw [← eq]
    exact (z.mark (some i) (p, false)).trans (z.mark (some i) (p, true)).symm
  let t : Pairing I := ⟨Subtype P, s.west.attachWith P w, s.east.attachWith P e, fun i => ⟨_, m i⟩⟩
  refine ⟨t, noncrossing_restrict hs t _ Subtype.val_injective
    ((List.attachWith_map_val (f := id) w).trans (List.map_id _))
    ((List.attachWith_map_val (f := id) e).trans (List.map_id _)), ⟨?_⟩⟩

  let g (q : b.color) (a : Subtype P) := z.e (q, false) a.val
  have bij : Bijective g := by
    constructor
    · intro q r h
      suffices e : (q, false) = (r, false) from (Prod.mk.inj e).1
      apply z.e.injective
      funext a
      by_cases ha : a = d
      · subst a
        exact (z.mark none (q, false)).trans (z.mark none (r, false)).symm
      exact congrFun h ⟨a, ha⟩
    · intro h
      let u a := if ha : P a then h ⟨a, ha⟩ else false
      obtain ⟨⟨q, i⟩, e⟩ := z.e.surjective u
      have : i = false := by
        have : z.e (q, i) d = i := z.mark none (q, i)
        rw [e] at this
        exact this.symm.trans (dite_eq_right (show ¬P d from fun h => h rfl))
      subst i
      exact ⟨q, funext fun a => (congrFun e _).trans (dite_eq_left a.prop)⟩
  refine ⟨.ofBijective g bij, fun q => ?_, fun q => ?_, fun i q => z.mark (some i) (q, false)⟩
  · exact (List.attachWith_map_val (f := z.e (q, false)) w).trans (z.west (q, false))
  · exact (List.attachWith_map_val (f := z.e (q, false)) e).trans (z.east (q, false))

lemma fits_bubble (a : MarkedMatching) (p : Ends) :
    a.Fits p ↔ a.addCircle.Fits p := by
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨inferInstanceAs (Finite (Option a.marks)), h.addCircle⟩
  · rintro ⟨ha, h⟩
    let : Finite (Option a.marks) := ha
    exact ⟨Finite.of_injective _ (Option.some_injective _),
      tl_of_bubble h.temperleyLieb,
      ⟨fun q => h.width.1 (q, false), fun q => h.width.2 (q, false)⟩,
      h.balanced⟩

lemma fits_foam {a b : MarkedMatching} (h : EquivalentMatching a b) (p : Ends) :
    a.Fits p ↔ b.Fits p := by
  induction h with
  | same h => exact ⟨h.fits, h.symm.fits⟩
  | addCircle a => exact fits_bubble a p
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

namespace DotEvaluation
variable (R : DotEvaluation F)

def label (h : PhaseMode) (c : InhabitedPort) (a : MarkedMatching) (t : a.Fits c.port) :
    (c.category F h).Dotted a.marks :=
  (R.over c h (R.diskRules.choose t.2).choose).choose

lemma realizes_dotted_label (h : PhaseMode) (c : InhabitedPort) (a : MarkedMatching) (t : a.Fits c.port) :
    R.diskRules.Realizes c.port a.b ((c.forgetLift F h).dotted (R.label h c a t)) 0 :=
  (R.diskRules.choose t.2).choose_spec.copy
    (R.over c h (R.diskRules.choose t.2).choose).choose_spec.symm

attribute [local irreducible] label

lemma label_bare (c : InhabitedPort) (a : MarkedMatching) (t : a.Fits c.port) :
    R.diskRules.Realizes c.port a.b (R.label .bare c a t) 0 := by
  have p := R.realizes_dotted_label .bare c a t
  rwa [forgetLift_bare] at p

lemma label_erase (c : InhabitedPort) (a : MarkedMatching) (t : a.Fits c.port) :
    ((F.forgetPhase (c.site .lifted)).dotted (R.label .lifted c a t)).DotIsomorphic
    (R.label .bare c a t) :=
  (R.realizes_dotted_label .lifted c a t).unique (R.label_bare c a t)

lemma label_cuts (h : PhaseMode) (c : InhabitedPort) {a b : MarkedMatching}
    (t : a.Fits c.port) (t' : b.Fits c.port) (foam : EquivalentMatching a b) :
    (R.label h c a t).ReducedIsomorphic (R.label h c b t') 0 := by
  induction foam with
  | same g =>
    obtain ⟨r, m⟩ := g
    exact ReducedIsomorphic.of_map (R.ff c h)
      ((((R.realizes_dotted_label h _ _ t).similar m).unique
        ((R.realizes_dotted_label h _ _ t').reindex r)).reducedIsomorphic.diagonalRetract
        (ReducedIsomorphic.reindexDots _ r.bijective).inv)
  | addCircle a =>
    let := t.1
    exact ReducedIsomorphic.of_map (R.ff c h)
      ((R.realizes_dotted_label h _ _ t).blooms (R.realizes_dotted_label h _ _ t')).reducedIsomorphic
  | symm _ ih => exact (ih t' t).inv
  | trans f _ ih ik =>
    exact (ih t ((fits_foam f c.port).mp t)).diagonalRetract (ik _ t')

end DotEvaluation
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere
