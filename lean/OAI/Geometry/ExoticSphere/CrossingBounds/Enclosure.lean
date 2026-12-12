import OAI.Geometry.ExoticSphere.CrossingBounds.LeadingAction
import OAI.Geometry.Skein.WeightedTangle.MoritaComparison

/-!
A motion of placements with fixed inputs transfers the off-diagonal degree bound through enclosure.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Skein.TangleOperad.OperadLaws
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open EnhancedSewing PhasedTangle OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Multimap
open OAI.Topology.AffinePlot FramedFamily
open scoped ContDiff

variable {P : Topology.Prism} {F : TangleOperad} (π : OperadLaws F) {h : PhaseMode}
  {N : Manifold.Collars.CollaredPiece 2}

private lemma all_like (S : Morita.BundledCategory) (f : P → S) (x y : P)
    (h : ∀ᶠ p in cover P.s, ∀ a b, S.Isomorphic (f (p.i a)) (f (p.i b))) :
    S.Isomorphic (f x) (f y) := by
  have c : (discrete Prop).IsPlot (fun z => S.Isomorphic (f x) (f z)) := by
    refine .of_cover P.cell ?_
    filter_upwards [h] with p k
    obtain ⟨z, hz⟩ := p.cell.nonempty
    let a : p.v := ⟨z, hz⟩
    exact ⟨_, (discrete Prop).const p.cell (S.Isomorphic (f x) (f (p.i a))),
      fun _ => propext ⟨fun g => g.trans (k ..), fun g => g.trans (k ..)⟩⟩
  obtain ⟨_, pw, e⟩ := c
  dsimp only at e
  rw [← e y, ← pw.eq_of_discrete P.cell.convex.isPreconnected x.prop y.prop, e x]
  exact .refl ..

private lemma span (p : Piece P.s) (x y : p.v) :
    ∃ r : unitInterval → p.v, Reparam R (vec P.E) r ∧ r 0 = x ∧ r 1 = y :=
  let a : ℝ →ᵃ[ℝ] P.E := AffineMap.lineMap x.val y.val
  have d : ContDiff ℝ ∞ (fun t : ℝ => a t) := by
    simp only [a, AffineMap.lineMap_apply_module]
    fun_prop
  have h : SmoothChangeOn R (vec P.E) unitInterval p.v a :=
    ⟨fun _ ht => p.cell.convex.mapsTo_lineMap x.prop y.prop ht, fun _ _ =>
      (smoothAt_of_global d.contMDiff _).smoothGermWithin⟩
  ⟨_, h.reparam,
    Subtype.ext (AffineMap.lineMap_apply_zero (k := ℝ) (P1 := P.E) ..),
    Subtype.ext (AffineMap.lineMap_apply_one (k := ℝ) (P1 := P.E) ..)⟩

include π

lemma like_op_pp {J : Type} [Finite J] {M : J → Manifold.Collars.CollaredPiece 2}
    (i : ∀ j, Color h (M j)) (k : Color h N)
    (f : P → Insertion (fun j => (i j).background) k.background) (hf : InsertionPlot f) (x y : P)
    (z : ∀ j, F.category (i j)) :
    (F.category k).Isomorphic (F.insertion i k (f x) z) (F.insertion i k (f y) z) := by
  apply all_like (F.category k) (fun a => F.insertion i k (f a) z)
  unfold InsertionPlot at hf
  filter_upwards [hf] with p hp a b
  obtain ⟨r, hr, rfl, rfl⟩ := span p a b
  exact ⟨(π.path i k _ (hp.reparam hr)).app z⟩

end Skein.TangleOperad.OperadLaws

namespace ExoticSphere.CrossingBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching

variable {F : Skein.TangleOperad} {P : F.OperadLaws} (Q : PlanarRealization F P)
variable (M : AnnularWords.Models) {m : ℕ} [EvenSize m]

abbrev torusSite := Skein.TangleOperad.Color.ofBackground (stage M (m := m))

abbrev intermediateSite (i : Fin m) (b : Bool) :=
  Skein.TangleOperad.Color.ofBackground (intermediateBoundary M i b).signature

variable {M}

def Reduced (F : Skein.TangleOperad) (i : Fin m) (x : F.category (torusSite M (m := m))) : Prop :=
  (∀ b, Nonempty (DecoratedTangle (intermediateSite M i b).background)) ∧
    ∃ z, (F.category (torusSite M)).Isomorphic x (F.insertion (intermediateSite M i) (torusSite M)
        (joinOperation M i) z)

lemma Reduced.via {i : Fin m} {x y : F.category (torusSite M (m := m))}
    (r : Reduced F i x) (e : (F.category (torusSite M)).Isomorphic x y) :
    Reduced F i y :=
  ⟨r.1, _, e.symm.trans r.2.choose_spec⟩

variable {i : Fin m}

lemma Lowers.reduces (P : F.OperadLaws) {q : Ends}
    {outer : Insertion (fun _ : Unit => q.sig) (stage M (m := m))} (h : Lowers i outer)
    {z : F.disk q} (s : F.FactorsThroughEmpty q z) :
    Reduced F i (F.one q.index (torusSite M) outer z) := by
  have viable : ∀ b, Nonempty (DecoratedTangle (twins q b).sig) := by
    rintro (_|_)
    · exact ⟨unphasedDecoratedTangle _ s.left.some⟩
    · exact ⟨unphasedDecoratedTangle _ s.right.some⟩
  obtain ⟨d, e⟩ := h viable
  refine ⟨fun b => ⟨(d b).insert (fun _ => (viable b).some)⟩, ?_⟩
  obtain ⟨x, y, r⟩ := s.like

  let slots := Disk.Barrel.indices (twins q)
  let u : ∀ b, F.category (slots b) := both x y

  let v : ∀ b, F.category (intermediateSite M i b) := fun b => F.one _ _ (d b) (u b)
  use v
  have L := Morita.BundledCategory.Isomorphic.map (P.one q.index (torusSite M) outer) (r .half)
  apply L.trans
  suffices (F.category (torusSite M (m := m))).Isomorphic
      (F.insertion slots (torusSite M) (outer.subst (ports (twins q)) splitter_one (fun _ => stackInStrip q)) u)
      (F.insertion (intermediateSite M i) (torusSite M) (joinOperation M i) v) by
    exact .trans ⟨((P.subst (fun _ => q.index) (torusSite M) outer slots splitter_one
            (fun _ => stackInStrip q)).app u).symm⟩ this
  rw [e]
  exact ⟨(P.subst (intermediateSite M i) (torusSite M) (joinOperation M i) slots splitter_two d).app
      u⟩

lemma ReductionWindow.reduces {c : PairOp M m} {b : Bool}
    (w : ReductionWindow i c b) {x : ∀ a, F.disk (crossingBoundary a)}
    (h : ∀ a, ∃ d, Q.Pure (crossingBoundary a) (seamColoring b) (x a) d) :
    Reduced F i (F.insertion (Disk.Barrel.indices crossingBoundary) (torusSite M) c x) := by
  obtain ⟨_, test⟩ := w.test
  have r := w.lower.reduces P (Q.splits_at_blank_seam test h)
  have t := P.like_op_pp (Disk.Barrel.indices crossingBoundary) (torusSite M) w.slide w.smooth 1 0 x
  rw [w.start, w.finish] at t
  exact r.via (.trans ⟨((P.subst (fun _ => w.boundary.index) (torusSite M) w.outer
          (Disk.Barrel.indices crossingBoundary)
      splitter_one (fun _ => w.inner.op)).app x).symm⟩ t)

lemma InitialAndTransitionBounds.reduces {t : CrossingCircuit M m}
    (L : InitialAndTransitionBounds t) (i : Fin m) (b : Bool)
    {x : ∀ a, F.disk (crossingBoundary a)}
    (h : ∀ a, ∃ d, Q.Pure (crossingBoundary a) (seamColoring b) (x a) d) :
    Reduced F i (F.insertion (Disk.Barrel.indices crossingBoundary) (torusSite M)
        (t.transition i).centerOp.pack x) :=
  (L.windows i b).some.reduces Q h

open Skein.WeightedTangle

variable {O : OrdinaryTheory} (R : MoritaComparison F O)

abbrev crossingCategoryMap := (R.j Crossing.standardEnds.index ⟨Crossing.straight⟩)

abbrev torusFunctor (M : AnnularWords.Models) (m : ℕ) [EvenSize m] :=
  R.j (torusSite M) ⟨through M m⟩

lemma Reduced.factorsThroughFewer {x : F.category (torusSite M (m := m))}
    (r : Reduced F i x) :
    FactorsThroughFewer O i ((torusFunctor R M m).obj x) := by
  obtain ⟨h, z, k⟩ := r
  have eta : both (z false) (z true) = z :=
    funext (by rintro (_|_) <;> rfl)
  rw [← eta] at k
  exact ⟨h,_,(Morita.BundledCategory.Isomorphic.map (torusFunctor R M m) k).trans <|
    R.binary (intermediateSite M i) (torusSite M) h _ (joinOperation M i) (halfBig M) _ _⟩

variable {b : Bool}

abbrev CrossingModel (m : GradedRealization F) :=
  m.CornerSummand Crossing.standardEnds
    (F.objectOfTangle _ (Crossing.resolution (some false)))
    (F.objectOfTangle _ (Crossing.resolution (some true)))
    (F.objectOfTangle _ Crossing.straight)

lemma crossingModel (m : GradedRealization F) (z : m.IndependentCorner Crossing.standardEnds
      (fun e => (Crossing.resolution e).tangle)) :
    CrossingModel m := by
  have e (k) : F.objectOfDiagram Crossing.standardEnds (Crossing.resolution k).tangle =
      F.objectOfTangle Crossing.standardEnds.index (Crossing.resolution k) :=
    by apply congrArg (F.objectOfTangle Crossing.standardEnds.index); exact DecoratedTangle.unphased_ext rfl
  unfold GradedRealization.IndependentCorner at z
  simp_rw [e] at z
  exact z

lemma Role.aligned {x : crossingCategory O} (hx : Role O b x)
    (plum : CrossingModel Q.toGradedRealization) :
    ∃ y, Q.Pure Crossing.standardEnds (seamColoring b) y 0 ∧
      (crossingCategory O).Isomorphic ((crossingCategoryMap R).obj y) x := by
  have e := R.actual Crossing.standardEnds.index Crossing.straight
  cases b with
  | false =>
    cases hx
    exact ⟨_, plum.run, e⟩
  | true =>
    obtain ⟨y, p, ⟨u⟩⟩ := plum.bow
    obtain ⟨v⟩ := hx
    let w := (u.map (crossingCategoryMap R) (R.ff _ _)).iso
      (R.actual _ _).some (R.actual _ _).some e.some (.refl ..)
    exact ⟨y, p, w.isomorphic_J v⟩

lemma AdmissibleInput.aligned {x : crossingCategory O} (hx : AdmissibleInput O b x)
    (plum : CrossingModel Q.toGradedRealization) :
    ∃ y d, Q.Pure Crossing.standardEnds (seamColoring b) y d ∧
      (crossingCategory O).Isomorphic ((crossingCategoryMap R).obj y) x := by
  obtain ⟨z, hz, d, ⟨c⟩⟩ := hx
  obtain ⟨y, p, l⟩ := hz.aligned Q R plum
  let s := (F.shift _).iso (d+0) y
  exact ⟨_, _, p.pluggingDegree s, ⟨(s.map (crossingCategoryMap R)).compare
        (l.some.change.trans c)⟩⟩

include R in
theorem InitialAndTransitionBounds.mixedReductionBounds {t : CrossingCircuit M m}
    (L : InitialAndTransitionBounds t) (plum : CrossingModel Q.toGradedRealization) :
    MixedReductionBounds O t := by
  intro i b x y hx hy
  obtain ⟨u, _, p, l⟩ := hx.aligned Q R plum
  obtain ⟨v, _, q, n⟩ := hy.aligned Q R plum
  have f := (L.reduces Q i b (x := both u v) (fun
    | false => ⟨_,p⟩
    | true => ⟨_,q⟩)).factorsThroughFewer R
  apply f.like
  let c := (t.transition i).centerOp
  exact (R.binary (Disk.Barrel.indices crossingBoundary) (torusSite M)
      (fun _ => ⟨Crossing.straight⟩) ⟨through M _⟩
    c.pack c.nondegenerateInputs u v).trans (Morita.BundledCategory.QuasiFunctor.isomorphic (middle O t i) l n)

end ExoticSphere.CrossingBounds

end

end OAI.Geometry
