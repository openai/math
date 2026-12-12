import OAI.Geometry.Skein.Cylinder.Generation

/-!
When the first compactly supported cohomology vanishes, a logarithm lifts any unphased cylinder
composition to one with prescribed phases. The disk satisfies this vanishing condition.
-/

/-! Unique strict lift of a term between viable colors, through prescribed names. The sheet is
determined by a vertical logarithm starting at zero. -/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open SpatialAlgebra

variable {P : Topology.Prism} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

open OAI.Topology.AffinePlot in
lemma ct_of_plotFilter {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {f : P × X → Z}
    (h : ∀ᶠ Q in plotFilter P.s, ContinuousOn (fun z => f (Q.r z.1, z.2)) (Prod.fst ⁻¹' Q.s)) :
    Continuous f := by
  obtain ⟨ρ, hρ⟩ := exists_retract P.cell.nonempty
  have h' : ContinuousOn (fun z => f (ρ z.1, z.2)) (Prod.fst ⁻¹' P.s) := by
    apply cover_ct P.cell
    filter_upwards [plotFilter_iff.mp h] with q hq
    obtain ⟨r, hr⟩ := exists_retract q.cell.nonempty
    have k : ContinuousOn (fun z => f (q.i (r z.1), z.2)) (Prod.fst ⁻¹' q.v) :=
      hq _ (plotFilter_std hr)
    exact k.congr (fun z hz => by
      rw [show ρ z.1 = q.i (r z.1) from Subtype.ext
        ((hρ.fix (q.sub hz)).trans (hr.fix hz).symm)])
  refine (h'.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z => z.1.prop)).congr (fun z => ?_)
  change f (ρ z.1, z.2) = _
  rw [hρ z.1]
  rfl

open unitInterval in
private theorem verticalLog {g : P × Y.X × ℝ → Circle}
    (hg : Continuous g) (h0 : ∀ p y, g (p, y, -1) = 1) :
    ∃ K : P → LogField Y,
      Continuous (fun z : P × Y.X × ℝ => K z.1 z.2.1 z.2.2) ∧
      (∀ p y, K p y (-1) = 0) ∧ ∀ p y t, Circle.exp (K p y t) = g (p, y, t) := by
  let H : C(unitInterval × (P × Y.X × ℝ), Circle) :=
    ⟨fun z => g (z.2.1, z.2.2.1, -1 + z.1.val * (1 + z.2.2.2)), by fun_prop⟩
  have start : ∀ x, H (0,x) = Circle.exp ((0 : C(P × Y.X × ℝ,ℝ)) x) := by simp [H,h0]
  let L := Circle.isCoveringMap_exp.liftHomotopy H 0 start
  have endpt (x : P × Y.X × ℝ) : Circle.exp (L (1, x)) = g x := by
    have w := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H 0 start) (1, x)
    change Circle.exp (L (1, x)) = g (_ , _ , -1 + 1 * (1 + _)) at w
    rwa [one_mul, neg_add_cancel_left] at w
  refine ⟨fun p y t => L (1,p,y,t) - L (1,p,y,-1), by fun_prop,
    fun _ _ => sub_self _, fun p y t => by rw [Circle.exp_sub,endpt,endpt,h0,div_one]⟩

private theorem exp_const {k : ℝ → ℝ} (hk : Continuous k) {s : Set ℝ}
    (hs : IsPreconnected s) {c : Circle} (he : ∀ t ∈ s, Circle.exp (k t) = c)
    {r t : ℝ} (hr : r ∈ s) (ht : t ∈ s) : k r = k t := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (hk.comp continuous_subtype_val) (continuous_const (y := k t))
    (funext (fun x : s => (he x x.prop).trans (he t ht).symm))
    (⟨t, ht⟩ : s) rfl) ⟨r, hr⟩

lemma PhaseLogPiecewiseSmooth.ct {K : P → LogField Y} (hK : PhaseLogPiecewiseSmooth h .spaced P K) :
    Continuous (fun z : P × Y.X × ℝ => K z.1 z.2.1 z.2.2) :=
  ct_of_plotFilter (hK.mono (fun _ h => h.ct))

lemma PhaseLogPiecewiseSmooth.phaseMark_inj {K L : P → LogField Y}
    (hK : PhaseLogPiecewiseSmooth h .spaced P K) (hL : PhaseLogPiecewiseSmooth h .spaced P L)
    (h : ∀ p, phaseMark (K p) = phaseMark (L p)) : K = L := by
  funext p y
  have c : Continuous (fun t : ℝ => (p,y,t)) := by fun_prop
  apply Circle.isCoveringMap_exp.eq_of_comp_eq
    (show Continuous (K p y) from hK.ct.comp c)
    (show Continuous (L p y) from hL.ct.comp c)
    _ (-1) ((hK.spaced p y).trans (hL.spaced p y).symm)
  exact funext fun t => congrArg (fun u : Field (infiniteCylinder Y) => Field.phase u (y, t)) (h p)

namespace BoundaryPrism

variable {b : BoundaryPrism h Y P}

/-- Real-height band name field. -/
def mark (w : ObjectFamily b.color) (p : P) : Field (infiniteCylinder Y) :=
  (DecoratedTangle.flat (e := b.get p) (w.get p)).field

lemma mark_inj {v w : ObjectFamily b.color} (e : ∀ p, mark v p = mark w p) : v = w :=
  ObjectFamily.ext (fun p => (ExtendedDecoration.equiv (b.get p)).symm.injective
      (ExtendedDecoration.ext (e p)))

lemma mark_forgetPhase (w : ObjectFamily b.color) (p : P) :
    mark (forgetPhaseName w) p = forgetPhase (mark w p) := by
  change (DecoratedTangle.flat (e := (b.get p).forget) (w.get p).forget).field = _
  rw [← extendedDecoration_forget (e := b.get p), ExtendedDecoration.forget_field]
  rfl

private lemma mark_piecewiseSmooth (w : ObjectFamily b.color) :
    ∀ᶠ Q : TestPlot P in plotFilter P.s, ExtendedDecorationFamily Q.P Q.s (fun x =>
      DecoratedTangle.flat (e := b.get (Q.r x)) (w.get (Q.r x))) :=
  extendedDecoration_plotFilter.mp (DecoratedTanglePlot.flat (e := b.get) w.pp)

lemma mark_left (w : ObjectFamily b.color) (p : P) (y : Y.X) :
    (mark w p).phase (y, -1) = (b.get p).src.phase y :=
  let e := west_eq (DecoratedTangle.flat (e := b.get p) (w.get p)).fixedEnds (y, -1) le_rfl
  congrArg Fiber.phase e

lemma mark_right (w : ObjectFamily b.color) (p : P) (y : Y.X) :
    (mark w p).phase (y, 1) = (b.get p).tgt.phase y :=
  let e := east_eq (DecoratedTangle.flat (e := b.get p) (w.get p)).fixedEnds (y, 1) le_rfl
  congrArg Fiber.phase e

variable {a b' : BoundaryPrism .lifted Y P} (v : ObjectFamily a.color) (w : ObjectFamily b'.color)

private lemma div_mark_ct (s : a.src = b'.src)
    (e : ∀ p, (mark v p).frame = (mark w p).frame) :
    Continuous (fun z : P × Y.X × ℝ => (mark w z.1).phase z.2 / (mark v z.1).phase z.2) := by
  apply ct_of_plotFilter
  filter_upwards [mark_piecewiseSmooth v, mark_piecewiseSmooth w] with Q hv hw
  have l :=
    (gauge_compatibleFamily hv.phaseCondition hw.phaseCondition (funext (fun _ => e _))).phased rfl
  have eq : (fun x => (a.get (Q.r x)).src.phases ∘ (Prod.fst : (infiniteCylinder Y).X → _)) =
      (fun x => (b'.get (Q.r x)).src.phases ∘ Prod.fst) :=
    congrArg (fun u : EndpointFamily .lifted Y P =>
      fun x => (u.get (Q.r x)).phases ∘ (Prod.fst : (infiniteCylinder Y).X → _)) s
  rw [eq, div_self'] at l
  exact Topology.HermitianLine.Line.on_one.mp l

private lemma logarithm_valid {K : P → LogField Y}
    (hk : Continuous (fun z : P × Y.X × ℝ => K z.1 z.2.1 z.2.2))
    (hz : ∀ p y, K p y (-1) = 0)
    (he : ∀ p y r, Circle.exp (K p y r) = (mark w p).phase (y, r) / (mark v p).phase (y, r)) :
    PhaseLogPiecewiseSmooth .lifted .spaced P K := by
  unfold PhaseLogPiecewiseSmooth
  have ct (p : P) (y : Y.X) : Continuous (K p y) :=
    hk.comp (show Continuous (fun r => (p, y, r)) from by fun_prop)
  filter_upwards [mark_piecewiseSmooth v, mark_piecewiseSmooth w, ct_plotFilter P] with Q hv hw c
  refine { ct := hk.comp_continuousOn
             ((c.comp continuousOn_fst (fun _ => id)).prodMk continuousOn_snd)
           small := ?_
           collar := ?_
           spaced := fun _ x _ => hz (Q.r x)
           unspaced := by simp
           bare := by simp }
  · filter_upwards [hv.small, hw.small] with y h h' x hx r
    refine Eq.trans (exp_const (ct _ y) isPreconnected_univ
      (c := 1) (fun t _ => ?_) trivial trivial) (hz (Q.r x) y)
    rw [he]
    exact div_eq_one.mpr (without_expected_type congrArg Fiber.phase
        ((h' x hx t).trans (h x hx t).symm))
  · obtain ⟨d, _, hd, m⟩ := hv.constantEnds
    obtain ⟨f, _, hf, n⟩ := hw.constantEnds
    have hdf := max_lt hd hf
    refine ⟨1-max d f, sub_pos.mpr hdf, fun x hx y t => ?_⟩
    let p := Q.r x
    have v' : ConstantEnds (a.get p) (mark v p) (max d f) :=
      (m x hx).mono (le_max_left ..)
    have w' : ConstantEnds (b'.get p) (mark w p) (max d f) :=
      (n x hx).mono (le_max_right ..)
    constructor
    · intro ht
      refine exp_const (ct p y) (isPreconnected_Iic (a := -max d f))
        (c := (b'.get p).src.phase y / (a.get p).src.phase y)
        (fun r hr => ?_) (show t ≤ _ by linarith) (neg_le_neg hdf.le)
      rw [he]
      change (mark w p (y, r)).phase / (mark v p (y, r)).phase = _
      rw [w'.west (y, r) hr, v'.west (y, r) hr, gaugePull_one, gaugePull_one]; rfl
    · intro ht
      refine exp_const (ct p y) (isPreconnected_Ici (a := max d f))
        (c := (b'.get p).tgt.phase y / (a.get p).tgt.phase y)
        (fun r hr => ?_) (show max d f ≤ t by linarith) hdf.le
      rw [he]
      change (mark w p (y, r)).phase / (mark v p (y, r)).phase = _
      rw [w'.east (y, r) hr, v'.east (y, r) hr, gaugePull_one, gaugePull_one]; rfl

lemma phaseAdjustment_mark (s : a.src = b'.src) (t : a.t = b'.t)
    (e : ∀ p, (mark v p).frame = (mark w p).frame) :
    ∃ K, PhaseAdjustment a b' K ∧ ∀ p, mark w p = mark v p + phaseMark (K p) := by
  have s' (p : P) : (a.get p).src = (b'.get p).src :=
    congrArg (fun x => x.get p) s
  obtain ⟨K, hk, hz, he⟩ := verticalLog (div_mark_ct v w s e)
    (fun p y => by rw [mark_left, mark_left, s', div_self'])
  refine ⟨K, ⟨logarithm_valid v w hk hz he, congrArg EndpointFamily.forget s.symm, t.symm, ?_⟩,
      fun p => Field.ext ?_ ?_⟩
  · intro p; funext y
    change (b'.get p).tgt.phase y / (b'.get p).src.phase y =
      (a.get p).tgt.phase y / (a.get p).src.phase y * Circle.exp (K p y 1)
    rw [he, mark_right, mark_right, s', mul_comm, div_mul_div_cancel]
  · rw [Field.frame_add, e, show (phaseMark (K p)).frame = 0 from rfl, add_zero]
  · funext ⟨y, r⟩
    change _ = (mark v p).phase (y, r) * Circle.exp (K p y r)
    rw [he, mul_div_cancel]

end BoundaryPrism

namespace Composition
open BoundaryPrism (mark forgetPhaseName)

variable {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2} {a : ∀ i, BoundaryPrism h (X i) P}
  {b c : BoundaryPrism h Y P}

/-- Set up the initial term over the bare layout. -/
lemma exists_lift_zeroLog {m : Mode}
    (t : Composition m (fun i => (a i).forget) b.forget) :
    ∃ c : BoundaryPrism h Y P, c.src = b.src ∧ c.t = b.t ∧
      ∃ u : Composition m a c, u.tiles = t.tiles ∧ u.phaseLog = 0 := by
  have hw : ComposableAlong
      (fun i => (pushedBoundary a Subtype.val t.box i).s)
      (fun i => (pushedBoundary a Subtype.val t.box i).t)
      b.src.forget t.line b.t := by
    simp only [pushedBoundary, PlacementPrism.s_boundaryPrism, PlacementPrism.t_boundaryPrism]
    have k := t.inputList.composableAlong
    simp only [pushedBoundary, PlacementPrism.s_boundaryPrism, PlacementPrism.t_boundaryPrism] at k
    exact k
  obtain ⟨_, c, _, s, h, _, g⟩ := BoundaryPrism.stitch_tail _ b.src t.line b.t t.inputList.nodup hw
  refine ⟨c, s, h,
    { tiles := t.tiles
      phaseLog := 0
      fit := t.fit
      composableAlong := by rw [h,show c.s = b.s from congrArg EndpointFamily.forget s]; exact t.composableAlong
      valid := .zero
      phase_eq := fun p y => by
        rw [g, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, Circle.exp_zero, mul_one,
            InputRect.phases]
        conv => rhs; rw [t.inputList.tiles, List.map_map]
        rfl }, rfl, rfl⟩

lemma replacement {m : Mode} (u : Composition m a c) (hu : u.phaseLog = 0)
    (s : b.s = c.s) (t : b.t = c.t)
    {K : P → LogField Y} (hk : PhaseLogPiecewiseSmooth h m P K)
    (e : ∀ p, b.phase p = c.phase p * (K p).endPhase) :
    ∃ v : Composition m a b, v.tiles = u.tiles ∧ v.phaseLog = K :=
  ⟨⟨u.tiles,K,u.fit,by rw [t,s]; exact u.composableAlong,hk,fun p y => by
      rw [e, Pi.mul_apply, u.phase_eq, hu, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply,
        Circle.exp_zero, mul_one]; rfl⟩, rfl, rfl⟩

variable [Finite ι] (t : Composition .spaced a b) (n : ∀ i, ObjectFamily (a i).color)

lemma evaluate_forgetPhase :
    t.forget.operation.evaluate (fun i => forgetPhaseName (n i)) = forgetPhaseName
      (t.operation.evaluate n) := by
  rw [operation_forget]
  exact ObjectFamily.ext (fun p => (t.pointwise p).forget_decoratedTangle (fun i => (n i).get p))

private def sumPart (p : P) : Field (infiniteCylinder Y) :=
  ∑ᶠ i : t.used, ((t.box i).rect p).push
    (mark (n i) p - ((a i).get p).sourceMark)

private lemma mark_evaluate (p : P) :
    mark (t.operation.evaluate n) p = (b.get p).sourceMark + (phaseMark (t.phaseLog p) +
        sumPart t n p) :=
  (t.realizes p).act (fun i => (n i).get p)

omit [Finite ι] in
private lemma sumPart_eq (u : Composition .spaced a c) (e : t.tiles = u.tiles) (p : P) :
    sumPart t n p = sumPart u n p := by
  cases t; cases u; cases e
  rfl

lemma operation_evaluate_inj {t t' : Composition .spaced a b} (e : t.tiles = t'.tiles)
    (g : t.operation.evaluate n = t'.operation.evaluate n) : t = t' := by
  apply Composition.ext e
  refine t.valid.phaseMark_inj t'.valid (fun p => ?_)
  have k := congrArg (fun w : ObjectFamily b.color => mark w p) g
  rw [mark_evaluate, mark_evaluate, t.sumPart_eq n t' e] at k
  exact add_right_cancel (add_left_cancel k)

private lemma mark_evaluate_bare_eq {a : ∀ i, BoundaryPrism h (X i) P}
    (n : ∀ i, ObjectFamily (a i).color)
    {b c : BoundaryPrism h Y P}
    (u : Composition .spaced a c) (t : Composition .spaced (fun i => (a i).forget) b.forget)
    (s : c.src = b.src) (k : c.t = b.t) (e : u.tiles = t.tiles)
    (w : ObjectFamily b.color) (f : t.operation.evaluate (fun i => forgetPhaseName (n i)) =
        forgetPhaseName w)
    (p : P) :
    (mark (u.operation.evaluate n) p).frame = (mark w p).frame := by
  suffices h : forgetPhase (mark (u.operation.evaluate n) p) = forgetPhase (mark w p) from
    without_expected_type congrArg Field.frame h
  rw [← BoundaryPrism.mark_forgetPhase, ← BoundaryPrism.mark_forgetPhase, ← f,
      ← evaluate_forgetPhase]
  have d : c.forget = b.forget :=
    BoundaryPrism.bare_ext (without_expected_type congrArg EndpointFamily.forget s) k
  rw [mark_evaluate, mark_evaluate, u.forget.sumPart_eq _ t e,
    t.valid.bare, u.forget.valid.bare, d]

theorem unique_lift {a : ∀ i, BoundaryPrism .lifted (X i) P} {b : BoundaryPrism .lifted Y P}
    (t : Composition .spaced (fun i => (a i).forget) b.forget)
    (n : ∀ i, ObjectFamily (a i).color)
    (w : ObjectFamily b.color)
    (h : t.operation.evaluate (fun i => forgetPhaseName (n i)) = forgetPhaseName w) :
    ∃! v : Composition .spaced a b, v.forget = t ∧ v.operation.evaluate n = w := by
  obtain ⟨c, s, k, u, e, q⟩ := t.exists_lift_zeroLog
  obtain ⟨K, m, f⟩ :=
    BoundaryPrism.phaseAdjustment_mark _ w s k (mark_evaluate_bare_eq n u t s k e w h)
  obtain ⟨v, l, r⟩ := u.replacement q m.s m.t m.valid m.phase
  have a' : v.forget = t := Composition.bare_ext (l.trans e)
  have g : v.operation.evaluate n = w := by
    refine BoundaryPrism.mark_inj (fun p => ?_)
    rw [f, mark_evaluate, mark_evaluate, v.sumPart_eq n u l, q, r, Pi.zero_apply, map_zero,
        zero_add]
    have d : (c.get p).sourceMark = (b.get p).sourceMark :=
      congrArg (fun x : EndpointFamily .lifted Y P => constantInTime (x.get p).field) s
    rw [d, add_comm (phaseMark _), add_assoc]
  exact ⟨v, ⟨a', g⟩, fun v' h' =>
    operation_evaluate_inj n (without_expected_type congrArg tiles (h'.1.trans a'.symm)) (h'.2.trans g.symm)⟩

end Composition

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open SpatialAlgebra BoundaryPrism

variable {X Y : Manifold.Collars.OrientedManifold 2} {P : Topology.Prism} {colorHue : PhaseMode}

def PlacementPrism.rect (r : PlacementPrism P X Y) (p : P) : Rect X Y :=
  ⟨r.atPt p, 1⟩

lemma PlacementPrism.root (r : PlacementPrism P X Y) (a : BoundaryPrism colorHue X P) (p : P) :
    ((r.boundaryPrism a).get p).sourceMark = (r.rect p).push ((a.get p).sourceMark) := by
  let m := DisjointPlacements.single (r.atPt p)
  let d (_ : Unit) := (a.get p).src
  funext y
  by_cases k : y ∈ range (r.rect p).post.f
  · obtain ⟨x, rfl⟩ := k
    rw [← pull_cancel ((r.rect p).post.smoothAt x).bij.2, Rect.push, OpenInclusion.pull_push]
    exact congrFun (m.pick_markedPoint d ()) x
  · have e : y.1 ∉ m.images := fun hz =>
      k ((Rect.post_range ..).mpr (by obtain ⟨_, colorHue⟩ := mem_iUnion.mp hz; exact colorHue))
    exact (pull_zero (m.markedPoint_off d e).1).trans ((r.rect p).post.push_off _ k).symm

lemma PlacementPrism.fixedEnds (r : PlacementPrism P X Y) (a : BoundaryPrism colorHue X P)
    (n : ObjectFamily a.color) (p : P) :
    FixedEnds ((r.boundaryPrism a).get p) ((r.rect p).push (mark n p)) := by
  have k := (r.realizes a p).fixedEnds (u := fun _ => mark n p) (fun _ =>
    (DecoratedTangle.flat (e := a.get p) (n.get p)).fixedEnds)
  change FixedEnds _ (((r.boundaryPrism a).get p).sourceMark +
    (0 + ∑ᶠ _ : Unit, (r.rect p).push (mark n p - (a.get p).sourceMark))) at k
  rwa [zero_add, finsum_eq_sum_of_fintype, Fintype.sum_unique, map_sub, r.root,
    add_sub_cancel] at k

lemma RectPrism.push (r : RectPrism P X Y) (w) (p : P) :
    (r.rect p).push w =
      CylinderReparam.Interval.pushMark (r.height.get p) ((r.placementPrism.rect p).push w) := by
  have e : r.rect p = (r.placementPrism.rect p).seq (ramp Y (r.height.get p)) := by
    change r.rect p = ⟨_, r.height.get p * 1⟩
    rw [mul_one]
    rfl
  rw [e, Rect.push_seq, ramp_push]

namespace Composition

variable {ι κ : Type} {D : ι → Manifold.Collars.OrientedManifold 2}
  {a : ∀ i, BoundaryPrism .bare (D i) P} {b : BoundaryPrism .bare Y P} {t : Composition .spaced a b}
  {f : κ → ι} {r : ∀ j, RectPrism P (D (f j)) Y} {l : List κ}

abbrev movedInputs (a : ∀ i, BoundaryPrism .bare (D i) P)
    (f : κ → ι) (r : ∀ j, RectPrism P (D (f j)) Y)
    (p : P) (j : κ) := (pushedBoundary a f r j).get p

lemma InputList.orderedStack (h : t.InputList f r l) (p : P) :
    OrderedStack (movedInputs a f r p) (b.get p) l (fun j => (r j).height.get p) :=
  orderedStack_of_composableBoundaries h.full (h.spaced rfl) (by
    have s (x : BoundaryPrism .bare Y P) : x.s = x.src := EndpointFamily.bare_ext rfl
    have t' (x : BoundaryPrism .bare Y P) : x.t = x.tgt := EndpointFamily.bare_ext rfl
    simpa only [s, t'] using h.composableAlong) p

variable (h : t.InputList f r l) [Finite ι] (n : ∀ i, ObjectFamily (a i).color)
include h

lemma InputList.gluedMark (p : P) :
    BoundaryPrism.mark (t.operation.evaluate n) p =
      stackMarks (movedInputs a f r p) (b.get p) (fun j => (r j).height.get p)
        (fun j => ((r j).placementPrism.rect p).push (BoundaryPrism.mark (n (f j)) p)) := by
  let := h.finite
  rw [h.operation]
  refine ((h.operationFamily_realizes p).act (fun j => (n (f j)).get p)).trans ?_
  unfold stackMarks glueMarks
  rw [t.valid.bare, Pi.zero_apply, map_zero]
  refine congrArg (fun z => _ + (0 + z)) (finsum_congr (fun j => ?_))
  unfold movedInputs pushedBoundary
  rw [PlacementPrism.root, ← map_sub, comp_apply, ramp_push, RectPrism.push]
  rfl

lemma InputList.slot (p : P) (i : κ) (z : (infiniteCylinder Y).X)
    (hz : z.2 ∈ Icc ((r i).height.get p).lo ((r i).height.get p).hi) :
    BoundaryPrism.mark (t.operation.evaluate n) p z = ((r i).rect p).push
      (BoundaryPrism.mark (n (f i)) p) z := by
  let := h.finite
  rw [h.gluedMark, RectPrism.push]
  exact (h.orderedStack p).on_slot
    (fun j => (r j).placementPrism.fixedEnds (a (f j)) (n (f j)) p) i hz

lemma InputList.gap (p : P) {ls rs} (e : l = ls ++ rs)
    {d} (w : ExactComposableAlong (movedInputs a f r p) (b.get p).src ls d)
    (z : (infiniteCylinder Y).X)
    (L : ∀ i ∈ ls, ((r i).height.get p).hi ≤ z.2)
    (R : ∀ i ∈ rs, z.2 ≤ ((r i).height.get p).lo) :
    BoundaryPrism.mark (t.operation.evaluate n) p z = constantInTime d.field z := by
  let := h.finite
  rw [h.gluedMark]
  exact (h.orderedStack p).gap_at e w
    (fun j => (r j).placementPrism.fixedEnds (a (f j)) (n (f j)) p) L R

end Composition

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc OAI.Topology.AffinePlot
variable {P : Topology.Prism} {Y : Manifold.Collars.OrientedManifold 2}

lemma EndpointFamily.tail (a : EndpointFamily .lifted Y P) :
    ∀ᶠ y in cocompact Y.X, ∀ p, (a.get p).phase y = 1 := by
  obtain ⟨ρ, hρ⟩ := exists_retract P.cell.nonempty
  have h : ∀ᶠ y in cocompact Y.X, ∀ x ∈ P.s, (a.get (ρ x)).phase y = 1 :=
    cover_tail P.cell ((hρ.boundaryPlot.mp a.piecewiseSmooth).mono fun _ k => k.trivialAtInfinity.mono fun _ w _ hx =>
      without_expected_type congrArg Fiber.phase (w _ hx).2)
  exact h.mono fun _ k p => by rw [← hρ p]; exact k p p.prop

lemma EndpointFamily.div_ct {a b : EndpointFamily .lifted Y P} (e : a.p = b.p) (d : a.L = b.L) :
    Continuous (fun z : P × Y.X => (b.get z.1).phase z.2 / (a.get z.1).phase z.2) := by
  apply ct_of_plotFilter
  filter_upwards [markedPoint_plotFilter.mp a.piecewiseSmooth,
      markedPoint_plotFilter.mp b.piecewiseSmooth] with Q ha hb
  have h := (markedPoint_phaseCompat_family ha hb (fun _ => congrFun e _)).phased rfl
  rw [show (fun z : Q.P.X × Y.X => (a.get (Q.r z.1)).phases z.2) =
        (fun z => (b.get (Q.r z.1)).phases z.2) from funext (fun z => congrFun (congrFun d _) _),
      div_self'] at h
  exact Line.on_one.mp h

private lemma logarithm (hs : Subsingleton (Hc Y.X 1))
    {f : P × Y.X → Circle} (hf : Continuous f)
    (t : ∀ᶠ y in cocompact Y.X, ∀ p, f (p, y) = 1) :
    ∃ K : P → LogField Y, PhaseLogPiecewiseSmooth .lifted .unspaced P K ∧ ∀ p y, (K p).endPhase y =
      f (p, y) := by
  let := locallyCompact_interior Y
  let : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  let : ContractibleSpace P := P.cell.convex.contractibleSpace P.cell.nonempty
  have k : f =ᶠ[cocompact _] 1 :=
    ((proper_tail isProperMap_snd_of_compactSpace).eventually t).mono fun z h => h z.1
  obtain ⟨w, c, j, g⟩ := phase_eq_zero.mp (show phase f hf k = 0 by
    obtain ⟨x, hx⟩ := contractible_snd.2 (phase f hf k)
    rw [← hx, hs.allEq x 0, map_zero])
  refine ⟨fun p y _ => w (p, y), (ct_plotFilter P).mono (fun Q h =>
    { ct := c.comp_continuousOn ((h.comp continuousOn_fst (fun _ => id)).prodMk
        (continuous_fst.comp continuous_snd).continuousOn)
      small := ?_
      collar := ⟨1, one_pos, fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
      spaced := by simp
      unspaced := fun _ _ _ _ _ => rfl
      bare := by simp }), fun p y => congrFun g (p,y)⟩
  obtain ⟨u, hu, l⟩ := mem_cocompact.mp j
  filter_upwards [(hu.image continuous_snd).compl_mem_cocompact] with y hy x _ _
  exact l (a := (Q.r x, y)) (fun hz => hy ⟨_, hz, rfl⟩)

lemma BoundaryPrism.end_logarithm (hs : Subsingleton (Hc Y.X 1)) (m : Mode)
    {a b : BoundaryPrism .lifted Y P} (s : a.src = b.src) (e : a.t = b.t) :
    ∃ K, PhaseLogPiecewiseSmooth .lifted m P K ∧ ∀ p, b.phase p = a.phase p * (K p).endPhase := by
  have u : a.tgt.p = b.tgt.p := without_expected_type congrArg EndpointFamily.p e
  obtain ⟨K, h, f⟩ := logarithm hs
    (EndpointFamily.div_ct u (by rw [a.same, b.same, s]))
    ((a.tgt.tail.and b.tgt.tail).mono (fun _ t _ => div_eq_one.mpr
      ((t.2 _).trans (t.1 _).symm)))
  have w (p : P) : b.phase p = a.phase p * (K p).endPhase := by
    funext y
    rw [Pi.mul_apply, f]
    change (b.tgt.get p).phase y / (b.src.get p).phase y =
      ((a.tgt.get p).phase y / (a.src.get p).phase y) * _
    rw [s, mul_comm, div_mul_div_cancel]
  cases m
  case unspaced => exact ⟨K,h,w⟩
  case spaced =>
    exact ⟨_, h.standardLog, fun p => by
      rw [show (K p).standardLog.endPhase = (K p).endPhase from funext (fun y =>
        congrArg Circle.exp (LogField.standardLog_endPhase _ y)), w]⟩

/-- Lift an arbitrary layout. -/
theorem Composition.any_lift (hs : Subsingleton (Hc Y.X 1)) {m : Mode}
    {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2} {a : ∀ i, BoundaryPrism .lifted
        (X i) P} {b : BoundaryPrism .lifted Y P}
    (t : Composition m (fun i => (a i).forget) b.forget) :
    ∃ v : Composition m a b, v.forget = t := by
  obtain ⟨c, s, k, u, e, q⟩ := t.exists_lift_zeroLog
  obtain ⟨_, h, f⟩ := BoundaryPrism.end_logarithm hs m s k
  obtain ⟨v, l, -⟩ := u.replacement q (congrArg EndpointFamily.forget s.symm) k.symm h f
  exact ⟨v, bare_ext (l.trans e)⟩

lemma compactSupportH1_disk_subsingleton : Subsingleton (Hc Manifold.Collars.planeDisk.X 1) := by
  have w := (OpenPartialHomeomorph.univUnitBall
    (E := Skein.Euclidean 2)).toHomeomorphSourceTarget.symm
  rw [OpenPartialHomeomorph.univUnitBall_source,
    OpenPartialHomeomorph.univUnitBall_target] at w
  exact vanish_homeo (w.trans (Homeomorph.Set.univ _)) (vanish_vector (by simp [Skein.Euclidean]))

end

end OAI.Geometry.Skein.Cylinder
