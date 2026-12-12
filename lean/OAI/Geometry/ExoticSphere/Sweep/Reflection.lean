import OAI.Geometry.ExoticSphere.Sweep.GraphDescent
import OAI.Geometry.ExoticSphere.Sweep.SideBends
import OAI.Geometry.Skein.WeightedTangle.BareReflection

/-!
Compare the two bends of a torus sweep by reflection and reparametrization.
-/

/-! ## Mirror geometry -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open FramedRing (ann tor)
open PosedTrace

namespace SideBends
set_option backward.isDefEq.lazyProjDelta false
open Sweep (blackSite blackTerm ColoredLink)
open Reparametrization

variable {O : OrdinaryTheory} {T : TwistedTheory O} {p : Configuration tor}

private abbrev I := Topology.Prism.interval

open _root_.CategoryTheory

private def reverseTime : I ⟶ I :=
  Topology.Prism.interpolationMap (Topology.Prism.const I 1) (Topology.Prism.const I 0) (𝟙 _)

private lemma reverseTime_val (t : I) : (reverseTime t).val = 1 - t.val := by
  change max (1 - t.val*(1-0)) (min 0 (1 + t.val*(1-0))) = _
  rw [sub_zero, mul_one, max_eq_left]
  exact (min_le_left ..).trans (sub_nonneg.mpr t.2.2)

variable (m : Pose p) (cen : m.k.c = 0)

private lemma spin_neg (x : ℝ) : FramedCurve.spin (-x) = (FramedCurve.spin x)⁻¹ := by
  simp [FramedCurve.spin]

include cen in
private lemma clear : PosedTrace.Clear (gammaTarget p) m.k := by
  intro z hz
  obtain ⟨z, rfl⟩ := (gamma p).bi.surjective z
  have hx : z ∈ p.sites := by
    rw [← Finset.mem_coe, ← spot_support, ← (gamma p).frames]
    rw [← Finset.mem_coe, ← spot_support] at hz
    exact fun h => hz (((gamma p).here z).cancel (b' := 0) |>.mp h)
  rintro ⟨t, h, e⟩
  apply m.clear z hx
  refine ⟨-t, ?_, ?_⟩
  · rw [LittleDisks.Homothety.lo_eq, LittleDisks.Homothety.hi_eq, cen, mem_Icc] at h ⊢
    constructor <;> linarith
  · rw [spin_neg, e, gamma_f]
    exact inv_inv _

private lemma nv {s} (hs : s ∈ Band) : -s ∈ Band :=
  ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Reverse all three spatial coordinates. -/
def reflectedPose (cen : m.k.c = 0) : Pose (gammaTarget p) where
  k := m.k
  s := -m.s
  a := -m.a
  b := -m.b
  short := m.short
  clear := clear m cen
  height := nv m.height
  height_ne_zero := neg_ne_zero.mpr m.height_ne_zero
  a_ne_zero := neg_ne_zero.mpr m.a_ne_zero
  b_ne_zero := neg_ne_zero.mpr m.b_ne_zero

lemma reflectedPose_hand : (reflectedPose m cen).hand = m.hand := by
  unfold Pose.hand; simp [reflectedPose]

abbrev torusPair (m : Pose p) (t : Topology.Prism.interval) :=
  (m.movingRing t.val).torusFrame + m.spectator.torusFrame

abbrev annularPair (m : Pose p) :=
  m.localMovingRing.annularFrame + m.spectatorA.annularFrame

private lemma torusPair_carry (t : I) :
    FramedCurve.pushFrame FramedRing.reverseT (torusPair m (reverseTime t)) =
      torusPair (reflectedPose m cen) t := by
  have a : (m.movingRing (reverseTime t).val).Toroidal :=
    ⟨m.height, by unfold Pose.movingRing; rw [det_pin]; exact mul_ne_zero m.a_ne_zero m.b_ne_zero⟩
  have b : m.spectator.Toroidal :=
    ⟨nv m.height, by unfold Pose.spectator; rw [det_pin]; exact mul_ne_zero m.a_ne_zero (neg_ne_zero.mpr m.b_ne_zero)⟩
  rw [torusPair, FramedCurve.pushesFrame_add, FramedRing.carry_reverseT a,
      FramedRing.carry_reverseT b]
  apply congrArg₂ (· + ·)
  all_goals apply FramedRing.deck <;>
    simp [FramedRing.rev, FramedRing.turn, FramedRing.flip, Pose.movingRing, Pose.spectator, axisRing,
        reflectedPose,
      cen]
  exact FramedCurve.spin_eq.mpr ⟨1, by rw [reverseTime_val]; push_cast; ring⟩

lemma aperture_carry :
    FramedCurve.pushFrame FramedRing.reverseA (annularPair m) = annularPair
      (reflectedPose m cen) := by
  have zero : (0 : ℝ) ∈ Band := ⟨neg_one_lt_zero, zero_lt_one⟩
  have d := mul_ne_zero m.k.pos.ne' m.a_ne_zero
  have a : m.localMovingRing.Annular :=
    ⟨zero, m.height, by unfold Pose.localMovingRing; rw [det_pin]; exact mul_ne_zero d m.b_ne_zero⟩
  have b : m.spectatorA.Annular :=
    ⟨zero, nv m.height, by unfold Pose.spectatorA; rw [det_pin]; exact mul_ne_zero d (neg_ne_zero.mpr m.b_ne_zero)⟩
  rw [annularPair, FramedCurve.pushesFrame_add, FramedRing.carry_reverseA a,
      FramedRing.carry_reverseA b]
  apply congrArg₂ (· + ·)
  all_goals apply congrArg FramedRing.annularFrame; apply FramedRing.ext <;>
    simp [FramedRing.rev, FramedRing.turn, FramedRing.flip, Pose.localMovingRing, Pose.spectatorA,
        axisRing, reflectedPose]

lemma reverseT_chartAt (z) :
    FramedRing.reverseT.f ((FramedRing.chartAt m.k).onCylinder.f z) =
    (FramedRing.chartAt (reflectedPose m cen).k).onCylinder.f (FramedRing.reverseA.f z) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change ((FramedRing.chartAt m.k).f z.1).1⁻¹ = ((FramedRing.chartAt m.k).f
        (FramedRing.reverseA.f z).1).1
    rw [FramedRing.chartAt_f m.short, FramedRing.chartAt_f m.short]; rfl
  · change ((FramedRing.chartAt m.k).f z.1).2⁻¹ = ((FramedRing.chartAt m.k).f
        (FramedRing.reverseA.f z).1).2
    rw [FramedRing.chartAt_f m.short, FramedRing.chartAt_f m.short]
    change (FramedCurve.spin (m.k.f z.1.2))⁻¹ = FramedCurve.spin (m.k.f (-z.1.2.val))
    rw [← spin_neg]; simp [LittleDisks.Homothety.f, cen]

local instance : Nonempty tor.X := ⟨(1,1)⟩
local instance : Nonempty ann.X := ⟨(1,0)⟩
variable {X : Labels}

private lemma thin_pre {M N R : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
    {t : WeightedTangle.Site N} {r : WeightedTangle.Site R}
    (A : Context X True t r) (B : Context X True s t) (g : Prop) :
    thinLocalDiagram g (A.pre B) = (thinLocalDiagram g A).pre (thinLocalDiagram g B) :=
  rfl

abbrev reversePlacement (X : Labels) (p : Configuration tor) :
    Context X True (blackSite (throughWire p)).minus (blackSite (throughWire p)) :=
  toBlackDiagram (edge p).flip nondegenerate_negative_band (throughWire p).opposite
    (Site.minus_weightZero _ _) X

abbrev twistPlacement (X : Labels) (p : Configuration tor) :
    Context X True (blackSite (throughWire p)) (blackSite (throughWire (gammaTarget p))) :=
  Term.weightZero X (fun _ => ⟨throughWire p⟩) ⟨throughWire (gammaTarget p)⟩
    (gamma p).op nondegenerate_band

def mirrorPlacement (X : Labels) (p : Configuration tor) :
    Context X True (blackSite (throughWire p)).minus (blackSite (throughWire (gammaTarget p))) :=
  (twistPlacement X p).pre (reversePlacement X p)

lemma mirrorPlacement_e : (mirrorPlacement X p).placements () = FramedRing.reverseT := by
  rw [mirrorPlacement, Context.pre_e, reversePlacement, toBlackDiagram_e]
  rfl

lemma FramedExtension.mirrorPlacement (k : OppositeLabels X X) {g : Prop}
    {x : ClosedTerm X g (blackSite (throughWire p))} {w}
    (h : FramedExtension x (throughWire p) w) :
    FramedExtension ((thinLocalDiagram g (mirrorPlacement X p)).fill (k.closedTerm x))
      (throughWire (gammaTarget p))
      (FramedCurve.pushFrame FramedRing.reverseT w) := by
  rw [SideBends.mirrorPlacement, thin_pre, Context.fill_pre, FramedRing.reverseT,
      FramedCurve.pushesFrame_then]
  have a :
      FramedExtension ((thinLocalDiagram g (reversePlacement X p)).fill (k.closedTerm x))
        (throughWire p).mirror _ :=
    (h.mirror k).toBlackDiagram (edge p).flip nondegenerate_negative_band (throughWire p).opposite (Site.minus_weightZero _ _)
  erw [mirror_blackSite] at a
  have b := a.toBlackDiagram (gamma p).op nondegenerate_band (throughWire p) rfl
  erw [show (gamma p).op.insert (fun _ => throughWire p) = _ from (gamma p).hit] at b
  exact b

lemma mirrorPlacement_rod (k : OppositeLabels X X) :
    (mirrorPlacement X p).fill (k.closedTerm (blackTerm X (throughWire p))) =
      blackTerm X (throughWire (gammaTarget p)) := by
  have a := (FramedExtension.dark (g := True) (throughWire p)).mirrorPlacement k
  erw [FramedCurve.pushesFrame_zero] at a
  exact a.eq (FramedExtension.dark _)

section apron

private def reflectionData :
    InsertionSample (fun _ : Unit => stripSite.boundary.opposite) stripSite.boundary where
  placements _ := FramedRing.reverseA
  disjoint_ranges _ _ h := (h rfl).elim
  inputs _ := (WeightedTangle.emptyTangle _).opposite
  output := WeightedTangle.emptyTangle _
  frame _ := rfl

def reflectedStrip (X : Labels) :
    Context X True stripSite.minus stripSite :=
  toBlackDiagram reflectionData.insertion nondegenerate_negative_band
    (WeightedTangle.emptyTangle _).opposite (Site.minus_weightZero _ _) X

lemma reflectedStrip_e : (reflectedStrip X).placements () = FramedRing.reverseA :=
  toBlackDiagram_e _ _ _ _ _

lemma FramedExtension.reflectedStrip (k : OppositeLabels X X) {x : ClosedTerm X True stripSite} {w}
    (h : FramedExtension x (WeightedTangle.emptyTangle _) w) :
    FramedExtension ((reflectedStrip X).fill (k.closedTerm x)) (WeightedTangle.emptyTangle _)
      (FramedCurve.pushFrame FramedRing.reverseA w) := by
  have a :=
    (h.mirror k).toBlackDiagram reflectionData.insertion nondegenerate_negative_band
      (WeightedTangle.emptyTangle _).opposite (Site.minus_weightZero _ _)
  erw [show reflectionData.insertion.insert (fun _ => (WeightedTangle.emptyTangle _).opposite) =
      _ from reflectionData.insert_inputs] at a
  exact a

lemma reflectedStrip_nil (k : OppositeLabels X X) :
    (reflectedStrip X).fill (k.closedTerm (nil X)) = nil X := by
  have a := (FramedExtension.dark (WeightedTangle.emptyTangle _)).reflectedStrip k
  erw [FramedCurve.pushesFrame_zero] at a
  exact a.eq (FramedExtension.dark _)

private lemma blank_framedExtension {x : ClosedTerm X True stripSite} {w} (h : ColoredLink x 1 w) :
    FramedExtension x (WeightedTangle.emptyTangle _) w :=
  ⟨h.plain, h.alone 0 zero_ne_one, h.wire, fun c n _ => h.alone c n⟩

lemma reflectedStrip_pair (k : OppositeLabels X X)
    {x x' : ClosedTerm X True stripSite}
    (h : ColoredLink x 1 (annularPair m))
    (h' : ColoredLink x' 1 (annularPair (reflectedPose m cen))) :
    (reflectedStrip X).fill (k.closedTerm x) = x' := by
  have a := (blank_framedExtension h).reflectedStrip k
  rw [aperture_carry m cen] at a
  exact a.eq (blank_framedExtension h')

end apron

lemma tube_square (k : OppositeLabels X X)
    {f : Context X True stripSite (blackSite (throughWire p))}
    {f' : Context X True stripSite (blackSite (throughWire (gammaTarget p)))}
    (t : PosedTrace.Tube p m.k f)
    (t' : PosedTrace.Tube (gammaTarget p) (reflectedPose m cen).k f') :
    (mirrorPlacement X p).pre (k.term f) = f'.pre (reflectedStrip X) := by
  refine Context.test (k.closedTerm (nil X)) (k.closedTerm (nil X)) ?_ ?_
  · rw [Context.pre_e, Context.pre_e, mirrorPlacement_e, t'.map, reflectedStrip_e]
    apply Manifold.Collars.OrientedEmbedding.ext_fun
    funext z
    change FramedRing.reverseT.f ((f.placements ()).f z) = _
    rw [t.map]; exact reverseT_chartAt m cen z
  · rw [Context.fill_pre, Context.fill_pre, ← OppositeLabels.fill, t.fill, mirrorPlacement_rod,
      reflectedStrip_nil, t'.fill]

private lemma congr_run {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
    (W : CollisionTransport T)
    {x y : I} (hx : x = reverseTime 0) (hy : y = reverseTime 1)
    (a : ClosedPath T.labels False (fun _ : I => s) x y)
    (b : ClosedPath T.labels False (fun _ : I => s) 0 1)
    (eq : ∀ t, a.atP (reverseTime t) = b.atP t) :
    W.transportId a = W.transportId b := by
  subst x y
  rw [← W.transportId_pull reverseTime a]
  exact congrArg W.transportId (TermPath.ext (funext eq))

lemma reversed_run (W : CollisionTransport T) (F : ReflectionEquivalence T)
    {v : RingSweepPath T.labels p} {v' : RingSweepPath T.labels (gammaTarget p)}
    (h : FollowsPair m v) (h' : FollowsPair (reflectedPose m cen) v') :
    (T.action true).applyContext (mirrorPlacement T.labels p) (W.transportId (reversePath F v)) =
      W.transportId v' := by
  rw [← W.carry_const _ (1 : I) 0, W.carry_transportId]
  apply congr_run
  · exact (Topology.Prism.interpolation_zero ..).symm
  · exact (Topology.Prism.interpolation_one ..).symm
  intro t
  have a := (framedExtension_movingRing h (reverseTime t)).mirrorPlacement F.minus
  erw [torusPair_carry m cen t] at a
  exact a.eq (framedExtension_movingRing h' t)

end SideBends
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open FramedRing (ann tor)
open PosedTrace

namespace SideBends
set_option backward.isDefEq.lazyProjDelta false
open Sweep (blackSite blackTerm ColoredLink)
open Reparametrization

variable {O : OrdinaryTheory} {T : TwistedTheory O} {p : Configuration tor}

section algebra

variable {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
  {t : WeightedTangle.Site N}

/-- Preservation of integral images. -/
def MirrorCompatibleLifts (F : ReflectionEquivalence T) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
    {x y : ClosedTerm T.labels True s} (u : T.integral.homology x y),
    ∃ v, T.localizeHom v = F.map (T.localizeHom u)

private lemma strata {X Y : Cochain} (f : Morita.CohomologyMap X Y) {y : Morita.Cohomology Y} {d}
    (h : ∃ x, f x = y) (hy : Morita.Homogeneous d y) :
    ∃ x, Morita.Homogeneous d x ∧ f x = y := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, X.coh.cx.mem_component.mpr (X.coh.cx.proj_idempotent ..),
    (X.coh.cx.map_proj Y.coh.cx.toGrading f.toLinearMap (fun _ _ => f.map_degree) d x).trans
      (Y.coh.cx.mem_component.mp hy)⟩

variable (F : ReflectionEquivalence T)

def mirrorStroke (j : Context T.labels True s.minus t) (u : Arrow T.laurent s) :=
  (T.action true).applyContext j (F.over u)

lemma mirrorStroke_mul (j : Context T.labels True s.minus t) {u v : Arrow T.laurent s}
    (e : u.src = v.tgt) (hu : u.grade 0) (hv : v.grade 0) :
    mirrorStroke F j (u * v) = mirrorStroke F j v * mirrorStroke F j u := by
  rw [mirrorStroke, over_mul F e hu hv]
  exact (T.action true).applyContext_mul j _ _ (congrArg F.minus.closedTerm e.symm)

lemma mirrorStroke_localize (hf : MirrorCompatibleLifts F)
    (j : Context T.labels True s.minus t) {x y : ClosedTerm T.labels True s}
      {u : Arrow T.integral s}
    (e : u.Route x y) (hu : u.grade 0) :
    ∃ v : Arrow T.integral t,
      v.Route (j.fill (F.minus.closedTerm y)) (j.fill (F.minus.closedTerm x)) ∧
      v.grade 0 ∧ mirrorStroke F j (T.localizedArrow u) = T.localizedArrow v := by
  obtain ⟨f, rfl⟩ := e.write
  obtain ⟨g, hg, k⟩ := strata T.localizeHom (hf f) (F.map.map_degree (T.localizeHom.map_degree hu))
  let v := T.integral.arrow _ _ g
  refine ⟨(T.action false).applyContext j v, ⟨rfl, rfl⟩, (T.action false).grade_applyContext _ hg,
      ?_⟩
  have k' : F.over (T.localizedArrow (T.integral.arrow _ _ f)) = T.localizedArrow v :=
    congrArg (T.laurent.arrow _ _) k.symm
  rw [mirrorStroke, k']
  exact (T.localizationMap.action j v).symm

def localizePlaced (j : Context T.labels True s t) (u : Arrow T.integral s) :=
  (T.action true).applyContext j (T.localizedArrow u)

lemma wrap_grade (j : Context T.labels True s t) {u : Arrow T.integral s} (h : u.grade 0) :
    (localizePlaced j u).grade 0 :=
  (T.action true).grade_applyContext _ (T.localizeHom.map_degree h)

lemma wrap_scale (j : Context T.labels True s t) (u : Arrow T.integral s) (c : ℂ) :
    localizePlaced j (c • u) = c • localizePlaced j u :=
  (congrArg ((T.action true).applyContext j) (T.localization.mapArrow_smul c u)).trans
    ((T.action true).applyContext_smul ..)

variable {m : Pose p} (cen : m.k.c = 0) {W : CollisionTransport T}
  {u : Arrow T.laurent (blackSite (throughWire p))}
  {u' : Arrow T.laurent (blackSite (throughWire (gammaTarget p)))}
  (a : RingSweepFactorization W m u) (a' : RingSweepFactorization W (reflectedPose m cen) u')

lemma compare_bend (hf : MirrorCompatibleLifts F)
    {x y x' y' : ClosedTerm T.labels True stripSite}
    {b b' : Arrow T.integral stripSite}
    (hx : (reflectedStrip T.labels).fill (F.minus.closedTerm x) = x')
    (hy : (reflectedStrip T.labels).fill (F.minus.closedTerm y) = y')
    (l : IntegralBend x y b) (l' : IntegralBend y' x' b') :
    ∃ c : ℂ, mirrorStroke F (mirrorPlacement T.labels p) (localizePlaced a.F b) =
      c • localizePlaced a'.F b' := by
  obtain ⟨v, hv, d, e⟩ := mirrorStroke_localize F hf (reflectedStrip T.labels) l.route l.grade
  rw [hx, hy] at hv
  obtain ⟨c, rfl⟩ := l'.degreeZero_span _ hv d
  refine ⟨c, ?_⟩
  rw [← wrap_scale, mirrorStroke, localizePlaced, F.action, ← FunctorialAction.applyContext_pre,
      tube_square m cen F.minus a.tube a'.tube, FunctorialAction.applyContext_pre]
  exact congrArg ((T.action true).applyContext a'.F) e

lemma compare_circuit (fair : MirrorCompatible W F a.v) :
    ∃ c : ℂ, mirrorStroke F (mirrorPlacement T.labels p) (W.transportId a.v) =
      c • W.transportId a'.v := by
  obtain ⟨c, _, e⟩ := fair
  refine ⟨c, ?_⟩
  rw [mirrorStroke, e, ContextAction.applyContext_smul, reversed_run m cen W F a.followsPair
      a'.followsPair]

lemma close_eq :
    u = localizePlaced a.F a.nu * W.transportId a.v * localizePlaced a.F a.mu :=
  a.evaluate

include a a' in

theorem rebound (hf : MirrorCompatibleLifts F) (fair : MirrorCompatible W F a.v) :
    ∃ c : ℂ, mirrorStroke F (mirrorPlacement T.labels p) u = c • u' := by
  have z := reflectedStrip_pair m cen F.minus a.coloredLink a'.coloredLink
  obtain ⟨c, hc⟩ := compare_bend F cen a a' hf (reflectedStrip_nil F.minus) z a.left a'.right
  obtain ⟨d, hd⟩ := compare_bend F cen a a' hf z (reflectedStrip_nil F.minus) a.right a'.left
  obtain ⟨r, hr⟩ := compare_circuit F cen a a' fair
  have gc := wrap_grade a.F a.left.grade
  have gd := wrap_grade a.F a.right.grade
  have gr := W.grade_transportId a.v
  have e : (localizePlaced a.F a.nu * W.transportId a.v).src = (localizePlaced a.F a.mu).tgt :=
    a.lo.trans (congrArg a.F.fill a.left.route.2.symm)
  have e' : (localizePlaced a.F a.nu).src = (W.transportId a.v).tgt :=
    (congrArg a.F.fill a.right.route.1).trans a.hi.symm
  refine ⟨c * (r*d), ?_⟩
  rw [close_eq a, close_eq a', mirrorStroke_mul F _ e (by simpa using Arrow.grade_mul gd gr) gc,
    mirrorStroke_mul F _ e' gd gr, hc, hd, hr, Arrow.smul_left, Arrow.smul_left,
    Arrow.smul_right, Arrow.smul_right, Arrow.smul_right,
    Arrow.action_mul, Arrow.action_mul, mul_assoc]

end algebra

open Skein.SpatialAlgebra Skein.CupCap Skein.CupCap.CyclicTrace Skein.SweepTrace

variable {S : PhasePair} {r : Mirror (S.globalDiagram .bare)}
  {R : DenseEmbedding (bareTheory (S.isLocal .bare)) O}
  {F : ReflectionEquivalence T} (H : LaurentExpansion R T)

local instance : Nonempty tor.X := ⟨(1,1)⟩

private lemma land {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M}
    {t : WeightedTangle.Boundary N}
    (j : PhasedTangle.Unary s t) (big : NondegenerateInputs (fun _ : Unit => M) N)
    {x : DecoratedTangle s} {y : DecoratedTangle t} (h : CylinderMovie.applyUnary j x = y)
      (u : T.laurentHom x x) :
    ∃ v : T.laurentHom y y,
      (T.action true).applyContext (Term.weightZero T.labels (fun _ => ⟨x⟩) ⟨y⟩ j big)
        (T.arrow _ _ u) =
        T.arrow _ _ v ∧
      ∀ i : ℤ,
        H.expand v i = CupSystem.castEndpoints h h (CupSystem.mapHom j (H.expand u i)) := by
  subst y
  obtain ⟨v, e, ev⟩ := H.push j big u
  refine ⟨v, e, fun i => (ev i).trans ?_⟩
  exact Morita.toQuasiFunctor_cohomology (CategoryTheory.DG.toFun (push (S.globalDiagram .bare) j))
    x x _

private lemma flick (r : Mirror (S.globalDiagram .bare)) {U : Manifold.Collars.OrientedManifold 2}
    {e : Cylinder.Boundary .bare U}
    {x y : DecoratedTangle e.signature} (f : CupSystem.Hom (S.globalDiagram .bare) x y) :
    CupSystem.mapHom e.flip ((mirrorFlip (S.isLocal .bare) r).map f) = CupSystem.reflect r f :=
  (mapHom_comp (r.flip e.signature) (CategoryTheory.DG.DGCat.opp.map (push _ e.flip)) f).symm

lemma lands_reversePlacement (echo : F.PreservesExpansion H (mirrorFlip (S.isLocal .bare) r))
    (u : T.laurentHom (throughWire p) (throughWire p)) :
    ∃ v : T.laurentHom (throughWire p) (throughWire p),
      mirrorStroke F (reversePlacement T.labels p) (T.arrow _ _ u) = T.arrow _ _ v ∧
      ∀ i : ℤ, H.expand v i = CyclicTrace.rev r (H.expand u i) := by
  obtain ⟨f, hf, ef⟩ := echo u
  have h : CylinderMovie.applyUnary (edge p).flip (throughWire p).opposite = throughWire p :=
    mirror_blackSite _
  obtain ⟨v, hv, ev⟩ :=
    land (t := (edge p).signature) H (edge p).flip nondegenerate_negative_band h f
  refine ⟨v, (toBlackDiagram_draw _ _ _ _ _ _ _ hf).trans hv, ?_⟩
  intro i
  rw [ev, ef, CyclicTrace.rev]
  exact congrArg (CupSystem.castEndpoints h h) (flick r _)

private lemma carry_reclip {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M}
    {x y : DecoratedTangle s}
    (e : x = y) (f : CupSystem.Hom (S.globalDiagram .bare) x x) :
    CupSystem.castEndpoints e e f = Morita.castEnd e f := by subst y; rfl

lemma lands_twistPlacement (u : T.laurentHom (throughWire p) (throughWire p)) :
    ∃ v : T.laurentHom (throughWire (gammaTarget p)) (throughWire (gammaTarget p)),
      (T.action true).applyContext (twistPlacement T.labels p) (T.arrow _ _ u) = T.arrow _ _ v ∧
      ∀ (i : ℤ) (x : throughWireEnd S p), H.expand u i = x.val →
        H.expand v i = (port S (gamma p).op (gamma p).hit x).val := by
  obtain ⟨v, hv, ev⟩ := land H (gamma p).op nondegenerate_band (gamma p).hit u
  refine ⟨v, hv, fun i x ex => ?_⟩
  rw [ev, ex, carry_reclip, port_apply]

lemma expand_mirrorStroke (echo : F.PreservesExpansion H (mirrorFlip (S.isLocal .bare) r))
    {u : T.laurentHom (throughWire p) (throughWire p)}
    {v : T.laurentHom (throughWire (gammaTarget p)) (throughWire (gammaTarget p))}
    {c : ℂ}
    (e : mirrorStroke F (mirrorPlacement T.labels p) (T.arrow _ _ u) = c • T.arrow _ _ v)
    (i : ℤ) (x : throughWireEnd S p) (ex : CyclicTrace.rev r (H.expand u i) = x.val) :
    (port S (gamma p).op (gamma p).hit x).val = c • H.expand v i := by
  obtain ⟨f, hf, ef⟩ := lands_reversePlacement H echo u
  obtain ⟨g, hg, eg⟩ := lands_twistPlacement H f
  rw [mirrorStroke] at hf
  rw [mirrorStroke, mirrorPlacement, FunctorialAction.applyContext_pre, hf, hg] at e
  have k : g = c • v := T.laurent.arrow_injective _ _ e
  rw [← eg i x ((ef i).trans ex), k, map_smul]
  rfl

open _root_.OAI.Geometry.ExoticSphere.Sweep.Graph.WidthReduction

variable {flash : SweepTrace.Sweep S.places} {W : CollisionTransport T} {H}

abbrev reflect (r : Mirror (S.globalDiagram .bare)) (p : Configuration tor)
    (x : throughWireEnd S p) :
    throughWireEnd S p :=
  CyclicTrace.rev r x.val

lemma headway
    (echo : F.PreservesExpansion H (mirrorFlip (S.isLocal .bare) r))
    (folds : MirrorCompatibleLifts F) (tune : TraceComparison flash H W)
    {m : Pose p} (cen : m.k.c = 0) (hand : m.hand = true)
    (a : RingSweepFactorization W m (T.arrow _ _ (tune.fn p true)))
    (fair : MirrorCompatible W F a.v) :
    ∃ c : ℂ, ∀ i, SideBends.reflect r p (theta flash p true i) = c • theta flash p true i := by
  have trace := tune.realizesTrace.loop (reflectedPose m cen)
  rw [reflectedPose_hand, hand] at trace
  obtain ⟨a'⟩ := trace
  obtain ⟨c, h⟩ := rebound F cen a a' folds fair
  refine ⟨c, fun i => (gamma p).port_injective S ?_⟩
  rw [map_smul, (gamma p).port_theta tune.chart]
  have k := expand_mirrorStroke H echo h i (SideBends.reflect r p (theta flash p true i))
    (congrArg (CyclicTrace.rev r) (tune.coeff_eq p true i))
  rw [tune.coeff_eq] at k
  exact k

lemma buoy [CylinderReparam.IntervalOperations] (shear : ReflectionScalar W F)
    (g : CrossingPoleOrders T)
    (nonemptyCrossingCircuit : ∀ m, [CrossingBounds.EvenSize m] → Nonempty
        (CrossingBounds.CrossingCircuit AnnularWords.models m))
    (tune : TraceComparison flash H W) (h : StandardFeet p) :
    ∃ m : Pose p, m.k.c = 0 ∧ m.hand = true ∧
    ∃ (a : RingSweepFactorization W m (T.arrow _ _ (tune.fn p true))), ∃ v,
      ReducedTransport W F a.v ((WidthReduction.width p : ℤ)/2) v := by
  cases h with
  | vac =>
    have hv := tune.realizesTrace.loop vacant
    rw [vacant_hand] at hv
    obtain ⟨a⟩ := hv
    refine ⟨vacant, rfl, vacant_hand, a, ?_⟩
    rw [show WidthReduction.width (emptyConfig tor) = 0 by rfl, Nat.cast_zero, Int.zero_ediv]
    exact vacant_reducedTransport W F a.followsPair
  | pos m =>
    have hv := tune.realizesTrace.loop (pose m)
    rw [pose_hand] at hv
    obtain ⟨a⟩ := hv
    obtain ⟨t⟩ := nonemptyCrossingCircuit m
    obtain ⟨_, _, _, hTransport⟩ := reducedTransport_circuit W F g shear t a.followsPair
    refine ⟨pose m, rfl, pose_hand m, a, ?_⟩
    rw [show WidthReduction.width (points m) = m from CrossingBounds.feet_card ..]
    exact ⟨_, hTransport⟩

/-- Canonical bare through estimates and reflection, given travels. -/
theorem comparisonLaws [CylinderReparam.IntervalOperations]
    (echo : F.PreservesExpansion H (mirrorFlip (S.isLocal .bare) r))
    (folds : MirrorCompatibleLifts F) (shear : ReflectionScalar W F) (g : CrossingPoleOrders T)
    (nonemptyCrossingCircuit : ∀ m, [CrossingBounds.EvenSize m] → Nonempty
        (CrossingBounds.CrossingCircuit AnnularWords.models m))
    (tune : TraceComparison flash H W) :
    Bounded flash ∧ MirrorInvariant flash (SideBends.reflect r) := by
  constructor
  · intro p canon i high
    obtain ⟨_, _, _, a, _, hTransport⟩ := buoy shear g nonemptyCrossingCircuit tune canon
    exact (tune.coeff_eq p true i).symm.trans ((wave a hTransport.clearsPole H).1 high)
  · intro p canon
    obtain ⟨_, cen, hand, a, _, hTransport⟩ := buoy shear g nonemptyCrossingCircuit tune canon
    exact headway echo folds tune cen hand a hTransport.mirrorCompatible

end SideBends
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
