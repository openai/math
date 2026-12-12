import OAI.Geometry.ExoticSphere.CrossingBounds.LeadingAction
import OAI.Geometry.Skein.CupCap.Mates
import OAI.Geometry.Skein.SpatialAlgebra.CylinderAlgebraOfDiagram

/-!
Bending an endomorphism around a cup and a cap defines a cyclic trace. Its action is invertible on
the test modules that vanish below the given width.
-/

/-! The intrinsic trace obtained from the physical bend and its reflection. -/

namespace OAI.Geometry.Skein.CupCap.CyclicTrace

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG _root_.CategoryTheory Function
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
  LittleDisks CylinderReparam
open OAI.CategoryTheory.DG SpatialAlgebra CupSystem

variable {h : PhaseMode} {Y Z : Manifold.Collars.OrientedManifold 2} {F : GlobalDiagram h}
variable {p : PhasedTangle.Boundary h Y.toOpenManifold}
  {q : PhasedTangle.Boundary h Z.toOpenManifold}
variable [IntervalOperations] {r : Mirror F} (E : CupSystem r)

abbrev LoopDecoration (p : PhasedTangle.Boundary h Y.toOpenManifold) :=
  DecoratedTangle (Boundary.unit p).signature

lemma cupTarget_half_reflection (x : LoopDecoration p) :
    (cupTarget x .half).mirror = cupTarget x .half := by
  unfold cupTarget
  rw [mirror_halves, mirror_mirror]

def cap (x : LoopDecoration p) : CupSystem.Hom F (cupTarget x .half) (constantDecoration p) :=
  CupSystem.castEndpoints (b := (Boundary.unit p).signature) (cupTarget_half_reflection x)
    (mirror_constantDecoration p) (CupSystem.reflect r (E.cup x .half))

lemma cup_gr (x : LoopDecoration p) : Morita.Homogeneous 0 (E.cup x .half) := by
  have h : ((0, degreeShift (Boundary.unit p)) : Degree) = 0 := by
    unfold degreeShift
    change (_, CupCap.positiveCount (Boundary.unit p).s - CupCap.positiveCount
        (Boundary.unit p).s) = _
    rw [sub_self]; rfl
  rw [←h]
  exact E.gr x .half

lemma cap_gr (x : LoopDecoration p) : Morita.Homogeneous 0 (cap E x) := by
  rw [cap]
  exact castEndpoints_gr _ _ (reflect_gr r (cup_gr E x))

lemma cap_horizontal (x : LoopDecoration p) (y : LoopDecoration q)
    (a : PhasedTangle.Unary (Boundary.unit p).signature (Boundary.unit q).signature)
    (foot : Y.X → Z.X)
    (hf : (a.placements ()).f = Prod.map foot id)
    (hx : applyUnary a (constantDecoration p) = constantDecoration q)
    (hy : applyUnary a (cupTarget x .half) = cupTarget y .half) :
    CupSystem.castEndpoints hy hx (CupSystem.mapHom a (cap E x)) = cap E y := by
  have hf' : IntertwinesReflection a a := by
    unfold IntertwinesReflection
    rw [hf]; rfl
  rw [cap, cap, ← reflect_post r a hf' (mirror_constantDecoration p) (cupTarget_half_reflection x)
      (mirror_constantDecoration q) (cupTarget_half_reflection y)]
  erw [E.horizontal x y a foot hf hx hy]

  rfl

abbrev concatMirror (x y : LoopDecoration p) : LoopDecoration p :=
  CylinderReparam.concat x y.mirror rfl .half

lemma switch (x y : LoopDecoration p) : (concatMirror x y).mirror = concatMirror y x := by
  rw [concatMirror, mirror_halves, mirror_mirror]

abbrev slotMapFirst (y : LoopDecoration p) :
    PhasedTangle.Unary (Boundary.unit p).signature (Boundary.unit p).signature :=
  slotL (concatReverse (Boundary.unit p) .half) y.mirror

abbrev slotMapSecond (x : LoopDecoration p) :
    PhasedTangle.Unary (Boundary.unit p).rev.signature (Boundary.unit p).rev.signature :=
  slotR (concatReverse (Boundary.unit p) .half) x

lemma intertwinesReflection (y : LoopDecoration p) :
    IntertwinesReflection (slotMapFirst y) (slotMapSecond y) := by
  have j := joinSpec (e := Boundary.unit p) (d := (Boundary.unit p).rev) rfl .half
  change flipBand Y ∘ ((joinOp (e := Boundary.unit p) (d := (Boundary.unit p).rev)
      rfl .half).placements false).f =
    ((joinOp (e := Boundary.unit p) (d := (Boundary.unit p).rev)
      rfl .half).placements true).f ∘ flipBand Y
  rw [j.placeL, j.placeR]
  funext z
  refine Prod.ext rfl (Subtype.ext ?_)
  change -(OrderedPair.half.l.f z.2.val) = OrderedPair.half.r.f (-z.2.val)
  rw [OrderedPair.half_l, OrderedPair.half_r]
  ring

variable {x y z w : LoopDecoration p}

def mapFirst (z : LoopDecoration p) (f : CupSystem.Hom F x y) :
    CupSystem.Hom F (concatMirror x z) (concatMirror y z) :=
  CupSystem.mapHom (slotMapFirst z) f

def mapSecond (r : Mirror F) (z : LoopDecoration p) (f : CupSystem.Hom F x y) :
    CupSystem.Hom F (concatMirror z y) (concatMirror z x) :=
  CupSystem.mapHom (slotMapSecond z) (CupSystem.reflect r f)

omit [IntervalOperations] in
def pairHom (r : Mirror F) {x y x' y' : LoopDecoration p}
    (mx : x.mirror = x') (my : y.mirror = y') (f : CupSystem.Hom F x y) : CupSystem.Hom F y' x' :=
  CupSystem.castEndpoints my mx (CupSystem.reflect r f)

omit [IntervalOperations] in
lemma pairHom_mul {x y z x' y' z' : LoopDecoration p}
    (my : y.mirror = y') (mx : x.mirror = x') (mz : z.mirror = z')
    {g : CupSystem.Hom F y z} {f : CupSystem.Hom F x y}
    (hg : Morita.Homogeneous 0 g) (hf : Morita.Homogeneous 0 f) :
    pairHom r mx mz (g ⋄ f) = pairHom r mx my f ⋄ pairHom r my mz g := by
  rw [pairHom, pairHom, pairHom, reflect_mul r hg hf (by simp)]
  exact castEndpoints_mul my ..

omit [IntervalOperations] in
lemma pairHom_pairHom {x y x' y' : LoopDecoration p}
    (mx : x.mirror = x') (my : y.mirror = y')
    (mx' : x'.mirror = x) (my' : y'.mirror = y)
    (f : CupSystem.Hom F x y) :
    pairHom r my' mx' (pairHom r mx my f) = f := by
  rw [pairHom, pairHom, reflect_castEndpoints, castEndpoints_twice]
  exact reflect_reflect r f

lemma pairHom_mapFirst (z : LoopDecoration p) (f : CupSystem.Hom F x y) :
    pairHom r (switch x z) (switch y z) (mapFirst z f) = mapSecond r z f := by
  rw [pairHom, mapFirst, mapSecond]
  exact reflect_send r (slotMapFirst z) (slotMapSecond z) (intertwinesReflection z) (switch x z)
    (switch y z) f

lemma pairHom_mapSecond (z : LoopDecoration p) (f : CupSystem.Hom F x y) :
    pairHom r (switch z y) (switch z x) (mapSecond r z f) = mapFirst z f := by
  rw [← pairHom_mapFirst, pairHom_pairHom]

def coevaluation (x : LoopDecoration p) :
    CupSystem.Hom F (constantDecoration p) (concatMirror x x) :=
  E.cup x .half

def evaluation (x : LoopDecoration p) :
    CupSystem.Hom F (concatMirror x x) (constantDecoration p) := cap E x

private lemma pairHom_coevaluation (x : LoopDecoration p) :
    pairHom r (mirror_constantDecoration p) (switch x x) (coevaluation E x) = evaluation E x := by
  rw [evaluation, coevaluation, cap, pairHom]
  rfl

lemma coevaluation_gr (x : LoopDecoration p) : Morita.Homogeneous 0 (coevaluation E x) := cup_gr E x

lemma mapFirst_gr {i} {f : CupSystem.Hom F x y} (hf : Morita.Homogeneous i f) :
    Morita.Homogeneous i (mapFirst z f) := by
  rw [mapFirst]
  exact (mapH _).preservesDegree hf

lemma mapSecond_gr {i} {f : CupSystem.Hom F x y} (hf : Morita.Homogeneous i f) :
    Morita.Homogeneous i (mapSecond r z f) := by
  rw [mapSecond]
  exact (mapH _).preservesDegree (reflect_gr r hf)

lemma mapFirst_mul (w : LoopDecoration p) (g : CupSystem.Hom F y z) (f : CupSystem.Hom F x y) :
    mapFirst w (g ⋄ f) = mapFirst w g ⋄ mapFirst w f := by
  rw [mapFirst, mapFirst, mapFirst]
  exact send_mul ..

private lemma coevaluation_mate (m : E.HasMate) (f : CupSystem.Hom F x y) :
    mapFirst x f ⋄ coevaluation E x = mapSecond r y f ⋄ coevaluation E y := by
  rw [mapFirst, mapSecond, coevaluation, coevaluation]
  exact m f

private lemma evaluation_mate (m : E.HasMate) {f : CupSystem.Hom F x y}
    (hf : Morita.Homogeneous 0 f) :
    evaluation E x ⋄ mapSecond r x f = evaluation E y ⋄ mapFirst y f := by
  have h :=
    congrArg (pairHom r (mirror_constantDecoration p) (switch y x)) (coevaluation_mate E m f)
  rwa [pairHom_mul (switch x x) _ _ (mapFirst_gr hf) (coevaluation_gr E x),
    pairHom_mul (switch y y) _ _ (mapSecond_gr hf) (coevaluation_gr E y),
    pairHom_mapFirst, pairHom_mapSecond, pairHom_coevaluation, pairHom_coevaluation] at h

private def comp {I : Type} {A : Morita.IndexedCategory I} {x y z : I}
    (g : A.cohomHom y z) (f : A.cohomHom x y) := g ⋄ f

omit [IntervalOperations] in
private lemma comp_eq {I : Type} {A : Morita.IndexedCategory I} {x y z : I}
    (g : A.cohomHom y z) (f : A.cohomHom x y) : comp g f = g ⋄ f := rfl

def trace (f : CupSystem.Hom F x x) : UnitEnd F p :=
  comp (evaluation E x) (mapFirst x f ⋄ coevaluation E x)

lemma trace_eq (f : CupSystem.Hom F x x) :
    trace E f = evaluation E x ⋄ mapFirst x f ⋄ coevaluation E x := by
  rw [trace, comp_eq]

lemma exchange (s : IsLocal F)
    {f : CupSystem.Hom F x y} {g : CupSystem.Hom F z w} {i j} (hf : Morita.Homogeneous i f)
      (hg : Morita.Homogeneous j g) :
    mapFirst z f ⋄ mapSecond r x g = koszulSign i j • (mapSecond r y g ⋄ mapFirst w f) := by
  rw [mapFirst, mapSecond, mapSecond, mapFirst]
  exact s.exchange (concatReverse (Boundary.unit p) .half) hf (reflect_gr r hg)

lemma mapFirst_add (z : LoopDecoration p) (f g : CupSystem.Hom F x y) :
    mapFirst z (f + g) = mapFirst z f + mapFirst z g := by
  rw [mapFirst, mapFirst, mapFirst]
  exact mapHom_add _ _ _

lemma exchange_of_degree_zero (s : IsLocal F)
    (f : CupSystem.Hom F x y) {g : CupSystem.Hom F z w} (hg : Morita.Homogeneous 0 g) :
    mapFirst z f ⋄ mapSecond r x g = mapSecond r y g ⋄ mapFirst w f := by
  induction f using ((actual F _).homComplex x y).coh.cx.toGrading.induction with
  | A _ _ ih ih' => rw [mapFirst_add, map_add, LinearMap.add_apply, ih, ih', mapFirst_add, map_add]
  | H _ _ hf => rw [exchange s hf hg, koszulSign_zero, one_smul]

/-- Cyclicity at a degree zero step. -/
lemma cyclic (s : IsLocal F) (m : E.HasMate)
    {f : CupSystem.Hom F x y} (hf : Morita.Homogeneous 0 f) (g : CupSystem.Hom F y x) :
    trace E (g ⋄ f) = trace E (f ⋄ g) := by
  rw [trace_eq, trace_eq, mapFirst_mul, Morita.cohomComp_assoc _ _ (coevaluation E x),
      coevaluation_mate E m f,
      ←Morita.cohomComp_assoc _ _ (coevaluation E y), exchange_of_degree_zero s _ hf, Morita.cohomComp_assoc _ _ (coevaluation E y),
      ←Morita.cohomComp_assoc, evaluation_mate E m hf, Morita.cohomComp_assoc, ←Morita.cohomComp_assoc _ _ (coevaluation E y), ←mapFirst_mul]

end

end OAI.Geometry.Skein.CupCap.CyclicTrace

/-! For a braid, the intrinsic trace bends themselves are invertible. -/

namespace OAI.Geometry.Skein.CupCap.CyclicTrace

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG _root_.CategoryTheory Function
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
  LittleDisks CylinderReparam
open OAI.CategoryTheory.DG SpatialAlgebra CupSystem

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {F : GlobalDiagram h}
  {r : Mirror F}
variable {p : PhasedTangle.Boundary h Y.toOpenManifold} {P : Topology.Prism}

private lemma mapHom_invertibleOnH {A B : DGCat} {u : A ⟶ B}
    (hu : DGCat.QuasiFullyFaithful u) {x y} (f : A.bundled.underlying.cohomHom x y) :
    Morita.IsInvertible (CyclicTrace.mapHom u f) ↔ Morita.IsInvertible f := by
  have i (x y) : Bijective (CyclicTrace.mapHom u (x := x) (y := y)) :=
    mapH_bijective _ (hu x y)
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨g, rfl⟩ := (i y x).2 g
    refine ⟨g, (i _ _).1 ?_, (i _ _).1 ?_⟩
    · rw [mapHom_mul, mapHom_one, h.1]
    · rw [mapHom_mul, mapHom_one, h.2]
  · rintro ⟨g, h⟩
    refine ⟨CyclicTrace.mapHom u g, ?_, ?_⟩
    · rw [← mapHom_mul, h.1, mapHom_one]
    · rw [← mapHom_mul, h.2, mapHom_one]

private lemma sample_invertibleOnH (s : IsLocal F) {a : Color (allSignatures h) P} (t : P)
    {x y} (f : (fiber F a).cohomHom x y) :
    Morita.IsInvertible (A := actual F _) (i := x.get t) (j := y.get t)
      (mapH ((sample F a t).map x y) f) ↔ Morita.IsInvertible f :=
  mapHom_invertibleOnH (s.sample a t).1 f

lemma castEndpoints_invertibleOnH {M} {b : Background h M} {x y x' y' : DecoratedTangle b}
    (e : x = x') (d : y = y') (f : CupSystem.Hom F x y) :
    Morita.IsInvertible (CupSystem.castEndpoints e d f) ↔ Morita.IsInvertible f := by
  cases e; cases d; rfl

variable [IntervalOperations] (E : CupSystem r)

private lemma pulse_invertibleOnH (s : IsLocal F) (e : BoundaryPrism h Y P)
    (x : ∀ i, DecoratedTangle (e.get i).signature) (hx : DecoratedTanglePlot x)
    (hy : DecoratedTanglePlot (fun i => cupTarget (x i) .half))
    (i j : P) :
    Morita.IsInvertible (E.cup (x i) .half) ↔ Morita.IsInvertible (E.cup (x j) .half) := by
  have hp : OrderedPairPiecewiseSmooth (P := P) (fun _ => .half) :=
    ⟨.const _ P.cell _, .const _ P.cell _⟩
  let a : ObjectFamily (boundaryColor (.unit e.src)) :=
    ⟨fun i => constantDecoration (e.get i).src, (ExtendedDecorationPiecewiseSmooth.through e.src.piecewiseSmooth).act⟩
  let b : ObjectFamily (boundaryColor (.unit e.src)) :=
    ⟨fun i => cupTarget (x i) .half, hy⟩
  obtain ⟨w, hw⟩ := E.transport (e := e) ⟨x, hx⟩ _ hp a b (fun _ => rfl) (fun _ => rfl)
  have h (t : P) : Morita.IsInvertible (E.cup (x t) .half) ↔ Morita.IsInvertible w := by
    have v := sample_invertibleOnH s t w
    rw [hw t] at v
    exact v
  exact (h i).trans (h j).symm

lemma cup_invertibleOnH_plot (s : IsLocal F) {e : Cylinder.Boundary h Y}
    {x : P → DecoratedTangle e.signature} (hx : DecoratedTanglePlot x) (i j : P) :
    Morita.IsInvertible (E.cup (x i) .half) ↔ Morita.IsInvertible (E.cup (x j) .half) := by
  refine pulse_invertibleOnH E s (.stationary P e) x hx ?_ i j
  unfold cupTarget CylinderReparam.concat
  exact (InsertionFamily.const (concatReverse e .half)).plot.insert_plot _ (by
    intro b
    cases b
    · exact hx
    · exact hx.mirror)

private def invertibleCup (q : OutgoingDecoration p) : Prop :=
  Morita.IsInvertible (E.cup q.extendedDecoration.act .half)

open Manifold.Gluing Set in
private lemma shorten (s : IsLocal F) (q : ℝ → OutgoingDecoration p)
    (w : ExtendedDecorationFamily R univ (fun t => (q t).extendedDecoration)) :
    invertibleCup E (q 0) ↔ invertibleCup E (q 1) := by

  have f : SmoothChangeOn (vec ℝ) R Topology.Prism.interval.s univ id :=
    ⟨mapsTo_univ .., fun _ _ =>
      ((smoothAt_self_iff ..).mpr (.of_forall fun _ => contDiffAt_id)).smoothGermWithin⟩
  have x := w.act.reparam f
  have y :=
    concat_family Topology.Prism.interval.cell.compact x x.mirror (fun _ => rfl) (.const .half)
  let e : BoundaryPrism h Y Topology.Prism.interval :=
    ⟨fun i => (q i.val).boundary, .of_signature x.family.plot.background⟩
  exact pulse_invertibleOnH E s e _ x.family.plot y.family.plot 0 1

lemma cup_invertibleOnH_constantDecoration :
    Morita.IsInvertible (E.cup (constantDecoration p) .half) := by
  rw [← castEndpoints_invertibleOnH rfl (constantDecoration_target p .half), E.one]
  exact ⟨_, Morita.id_cohomComp _, Morita.id_cohomComp _⟩

lemma cup_invertibleOnH_transverse (s : IsLocal F) {e : Cylinder.Boundary h Y}
    {x : DecoratedTangle e.signature}
    (hx : x.flat.Transverse) : Morita.IsInvertible (E.cup x .half) := by
  obtain ⟨q, w, _, h₀, h₁⟩ := hx.shorten
  have l := shorten E s q w
  rw [h₀, h₁] at l
  have v : Morita.IsInvertible (E.cup x.flat.act .half) :=
    l.mpr (cup_invertibleOnH_constantDecoration E)
  rwa [DecoratedTangle.flat_decoratedTangle] at v

def IsotopicToTransverse {e : Cylinder.Boundary h Y} (z : DecoratedTangle e.signature) : Prop :=
  ∃ x y : Topology.Prism.interval → DecoratedTangle e.signature, DecoratedTanglePlot x ∧
    DecoratedTanglePlot y ∧
    x 0 = z ∧ x 1 = y 0 ∧ (y 1).flat.Transverse

lemma cup_invertibleOnH (s : IsLocal F) {e : Cylinder.Boundary h Y}
    {z : DecoratedTangle e.signature}
    (hz : IsotopicToTransverse z) : Morita.IsInvertible (E.cup z .half) := by
  obtain ⟨x, y, hx, hy, rfl, h, h'⟩ := hz
  rw [cup_invertibleOnH_plot E s hx 0 1, h, cup_invertibleOnH_plot E s hy 0 1]
  exact cup_invertibleOnH_transverse E s h'

section
omit [IntervalOperations]
variable (r) {e : Cylinder.Boundary h Y} {x y z : DecoratedTangle e.signature}

lemma reflect_mul_left {g : CupSystem.Hom F y z} (hg : Morita.Homogeneous 0 g)
    (f : CupSystem.Hom F x y) :
    CupSystem.reflect r (g ⋄ f) = CupSystem.reflect r f ⋄ CupSystem.reflect r g := by
  induction f using ((actual F _).homComplex x y).coh.cx.toGrading.induction with
  | A _ _ ih ih' =>
    rw [map_add, reflect_add, ih, ih', reflect_add, map_add, LinearMap.add_apply]
  | H _ _ hf => exact reflect_mul r hg hf (by simp)

lemma reflect_mul_right (g : CupSystem.Hom F y z) {f : CupSystem.Hom F x y}
    (hf : Morita.Homogeneous 0 f) :
    CupSystem.reflect r (g ⋄ f) = CupSystem.reflect r f ⋄ CupSystem.reflect r g := by
  induction g using ((actual F _).homComplex y z).coh.cx.toGrading.induction with
  | A _ _ ih ih' =>
    rw [map_add, LinearMap.add_apply, reflect_add, ih, ih', reflect_add, map_add]
  | H _ _ hg => exact reflect_mul r hg hf (by simp)

lemma reflect_invertibleOnH {f : CupSystem.Hom F x y} (hf : Morita.Homogeneous 0 f)
    (if_ : Morita.IsInvertible f) :
    Morita.IsInvertible (CupSystem.reflect r f) := by
  obtain ⟨g, h⟩ := if_
  refine ⟨CupSystem.reflect r g, ?_, ?_⟩
  · rw [← reflect_mul_right r _ hf, h.2, reflect_one]
  · rw [← reflect_mul_left r hf, h.1, reflect_one]

end

lemma cap_invertibleOnH (s : IsLocal F) {x : LoopDecoration p} (hx : IsotopicToTransverse x) :
    Morita.IsInvertible (cap E x) := by
  rw [cap, castEndpoints_invertibleOnH]
  exact reflect_invertibleOnH r (cup_gr E x) (cup_invertibleOnH E s hx)

end

end OAI.Geometry.Skein.CupCap.CyclicTrace

/-! Passing a leading test through the cyclic trace. -/

namespace OAI.Geometry.Skein.CupCap.CyclicTrace

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG _root_.CategoryTheory Function
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
  LittleDisks CylinderReparam
open OAI.CategoryTheory.DG SpatialAlgebra CupSystem

section

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {x y z : I}
  {N : Morita.RightModule A}

def InvertibleAction (N : Morita.RightModule A) (f : A.cohomHom x y) : Prop :=
  Bijective (fun s : N.cohomology () y => N.rightAction s f)

lemma InvertibleAction.mul {f : A.cohomHom x y} {g : A.cohomHom y z} (hg : InvertibleAction N g)
    (hf : InvertibleAction N f) :
    InvertibleAction N (g ⋄ f) := by
  unfold InvertibleAction at *
  simp_rw [← Morita.rightAction_assoc]
  exact hf.comp hg

lemma invertibleAction_of_invertibleOnH {f : A.cohomHom x y} (N : Morita.RightModule A)
    (hf : Morita.IsInvertible f) :
    InvertibleAction N f := by
  obtain ⟨g, h⟩ := hf
  refine bijective_iff_has_inverse.mpr ⟨fun s => N.rightAction s g, ?_, ?_⟩
  · intro s; dsimp only; rw [Morita.rightAction_assoc, h.1, Morita.rightAction_one]
  · intro s; dsimp only; rw [Morita.rightAction_assoc, h.2, Morita.rightAction_one]

lemma invertibleAction_restrict (u : Morita.DGFunctor A B) (N : Morita.RightModule B)
    (f : A.cohomHom x y) :
    InvertibleAction N (mapH (u.map x y) f) ↔ InvertibleAction (N.resR u) f := by
  have h (s : N.cohomology () (u.obj y)) :
      N.rightAction s (mapH (u.map x y) f) = (N.resR u).rightAction s f := by
    obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj f
    obtain ⟨_, _, rfl⟩ := (N.c ..).surj s
    rfl
  unfold InvertibleAction
  simp_rw [h]
  rfl

end

variable {Y : Manifold.Collars.OrientedManifold 2} [IntervalOperations]

section

variable {h : PhaseMode} {F : GlobalDiagram h} {r : Mirror F}
  {p : PhasedTangle.Boundary h Y.toOpenManifold}

abbrev RightModule (F : GlobalDiagram h) (p : PhasedTangle.Boundary h Y.toOpenManifold) :=
  Morita.RightModule (actual F (Boundary.unit p).signature)

def restrictLeft (N : CyclicTrace.RightModule F p) (z : LoopDecoration p) :
    CyclicTrace.RightModule F p :=
  N.resR (push F (slotMapFirst z))

lemma invertibleAction_mapFirst (N : CyclicTrace.RightModule F p) (z : LoopDecoration p)
    {x y : LoopDecoration p} (f : CupSystem.Hom F x y) :
    InvertibleAction N (mapFirst z f) ↔ InvertibleAction (restrictLeft N z) f := by
  rw [mapFirst, restrictLeft]
  exact invertibleAction_restrict (A := actual F (Boundary.unit p).signature)
    (B := actual F (Boundary.unit p).signature) (push F (slotMapFirst z)) N f

lemma invertibleAction_trace (E : CupSystem r) (s : IsLocal F) {x : LoopDecoration p}
    (hx : IsotopicToTransverse x)
    (N : CyclicTrace.RightModule F p) {f : CupSystem.Hom F x x}
    (hf : InvertibleAction (restrictLeft N x) f) :
    InvertibleAction N (trace E f) := by
  rw [trace_eq]
  refine .mul (invertibleAction_of_invertibleOnH N ?_)
    (.mul ((invertibleAction_mapFirst N x f).mpr hf) (invertibleAction_of_invertibleOnH N ?_))
  · exact cap_invertibleOnH E s hx
  · exact cup_invertibleOnH E s hx

end

variable {F : GlobalDiagram .bare} {r : Mirror F} {p : Configuration Y}

def VanishesBelow (p : Configuration Y) (N : CyclicTrace.RightModule F (unphasedBoundary p)) :
    Prop :=
  ∀ (q : Configuration Y), q.sites.card < p.sites.card →
    ∀ (x : DecoratedTangle (Boundary.bare p q).signature) (y : DecoratedTangle
        (Boundary.bare q p).signature),
      Subsingleton (N.cohomology () (CylinderReparam.concat x y rfl .half))

lemma vanishesBelow_restrictLeft (s : IsLocal F) {N : CyclicTrace.RightModule F
      (unphasedBoundary p)} (hn : VanishesBelow p N)
    (z : LoopDecoration (unphasedBoundary p)) : VanishesBelow p (restrictLeft N z) := by
  intro q h x y
  exact Morita.CohomologyIso.subsingleton_of_iso N (s.cylinderAlgebra.iso
      (associateFirst x y z.mirror rfl rfl))
    (Morita.CohomologyIso.subsingleton_of_iso N (s.cylinderAlgebra.iso (associateLast x y z.mirror rfl rfl))
      (hn q h x (CylinderReparam.concat y z.mirror rfl .half)))

lemma trace_test (E : CupSystem r) (s : IsLocal F)
    {x : LoopDecoration (unphasedBoundary p)} (hx : IsotopicToTransverse x)
      {f : CupSystem.Hom F x x}
    (hf : ∀ N : CyclicTrace.RightModule F (unphasedBoundary p), VanishesBelow p N →
        Bijective (N.rightEndAction () f))
    (N : CyclicTrace.RightModule F (unphasedBoundary p)) (hn : VanishesBelow p N) :
    Bijective (N.rightEndAction () (trace E f)) :=
  invertibleAction_trace E s hx N (hf _ (vanishesBelow_restrictLeft s hn x))

end

end OAI.Geometry.Skein.CupCap.CyclicTrace

/-! Canonical bare leading test on the cyclic trace. -/

namespace OAI.Geometry.Skein.CupCap.CyclicTrace

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG _root_.CategoryTheory Function
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
  LittleDisks CylinderReparam
open OAI.CategoryTheory.DG SpatialAlgebra CupSystem

open ExoticSphere.CrossingBounds

variable [IntervalOperations] {M : ExoticSphere.AnnularWords.Models} {k : ℕ} [EvenSize k]
  {F : GlobalDiagram .bare} {r : Mirror F}

lemma vanishes_of_fewer_points {N : CyclicTrace.RightModule F (footBoxPoint M k)}
    (h : VanishesBelow (feet M k) N) : VanishesOnLowerings (M := M) (m := k) N := by
  intro i x
  have e : CylinderReparam.concat (x false) (x true) rfl .half = (joinOperation M i).insert x := by
    rw [concat_orderedStack]
    refine congrArg (joinOperation M i).insert ?_
    funext b
    cases b <;> rfl
  rw [←e]
  refine h (reducedConfiguration M i) ?_ (x false) (x true)
  rw [reducedConfiguration_card, feet_card]
  exact Nat.sub_lt (EvenSize.pos (m := k)) (by decide)

lemma trace_action_bijective (E : CupSystem r) (s : IsLocal F) (mate : E.HasMate)
    {x : LoopDecoration (footBoxPoint M k)} {f : CupSystem.Hom F x x}
    (w : LeadingFactorization (M := M) (m := k) f)
    (N : CyclicTrace.RightModule F (footBoxPoint M k)) (h : VanishesBelow (feet M k) N) :
    Bijective (N.rightEndAction () (trace E f)) := by
  obtain ⟨y, p, q, hy, hp, b, hf⟩ := w
  have t : IsotopicToTransverse y :=
    ⟨fun _ => y, fun _ => y, .const y, .const y, rfl, rfl, hy⟩
  have e : trace E f = trace E (p ⋄ q) :=
    (congrArg (trace E) b.symm).trans (cyclic E s mate hp q)
  rw [e]
  exact trace_test E s t (fun A ha => hf A (vanishes_of_fewer_points ha)) N h

end

end OAI.Geometry.Skein.CupCap.CyclicTrace
