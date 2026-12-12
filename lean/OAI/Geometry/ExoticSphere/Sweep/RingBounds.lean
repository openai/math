import OAI.Geometry.ExoticSphere.Sweep.ColoredLink
import OAI.Geometry.ExoticSphere.Sweep.RingPlacement
import OAI.Geometry.Skein.CylinderSpacing
import OAI.Geometry.Skein.WeightedTangle.CollisionTransport

/-!
Relate bounds on the graded morphisms of a ring to the degree-zero line containing its bend.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

namespace PosedTrace

open FramedRing (ann tor)
open Sweep (blackSite blackTerm vacuumStrip empty)

abbrev edge (p : Configuration tor) : Cylinder.Boundary .bare tor :=
  .bare p p

abbrev throughWire (p : Configuration tor) : DecoratedTangle (edge p).signature :=
  CylinderReparam.constantDecoration (edge p).src

abbrev stripSite := vacuumStrip ann

abbrev nil (X : Labels) : ClosedTerm X True stripSite :=
  empty X True ann.cylinder

def axisRing (x s a b : ℝ) : FramedRing :=
  ⟨x, s, a • FramedRing.e 0, b • FramedRing.e 1⟩

def Clear (p : Configuration tor) (k : Interval) : Prop :=
  ∀ z ∈ p.sites, z.2 ∉ FramedCurve.spin '' (Set.Icc k.lo k.hi)

/-- Parameters for a centered presentation. -/
structure Pose (p : Configuration tor) where
  k : Interval
  s : ℝ
  a : ℝ
  b : ℝ
  short : k.Short
  clear : Clear p k
  height : s ∈ Band
  height_ne_zero : s ≠ 0
  a_ne_zero : a ≠ 0
  b_ne_zero : b ≠ 0

variable {p : Configuration tor}

namespace Pose

variable (m : Pose p)

def hand : Bool := decide (m.a * m.b < 0)

def movingRing (t : ℝ) : FramedRing :=
  axisRing (m.k.c - t) m.s m.a m.b

def spectator : FramedRing :=
  axisRing m.k.c (-m.s) m.a (-m.b)

def localMovingRing : FramedRing :=
  axisRing 0 m.s (m.k.r * m.a) m.b

def spectatorA : FramedRing :=
  axisRing 0 (-m.s) (m.k.r * m.a) (-m.b)

end Pose

section

variable {X : Labels}

structure Tube (p : Configuration tor) (k : Interval) (F : Context X True stripSite
      (blackSite (throughWire p))) :
    Prop where
  map : F.placements () = (FramedRing.chartAt k).onCylinder
  frame_eq : F.profile = (blackTerm X (throughWire p)).profile
  plain : F.marks = ∅
  fill : F.fill (nil X) = blackTerm X (throughWire p)

abbrev RingSweepPath (X : Labels) (p : Configuration tor) :=
  ClosedPath X False (fun _ : Topology.Prism.interval => blackSite (throughWire p)) 0 1

structure FollowsPair (m : Pose p) (v : RingSweepPath X p) : Prop where
  plain t : (v.atP t).marks = ∅
  black t : (v.atP t).profile 0 = frame (throughWire p)
  pair t : (v.atP t).profile 1 = (m.movingRing t.val).torusFrame + m.spectator.torusFrame
  off t c : c ≠ 1 → c ≠ 0 → (v.atP t).profile c = 0

end

variable {O : OrdinaryTheory} {T : TwistedTheory O}

structure IntegralBend (x y : ClosedTerm T.labels True stripSite) (u : Arrow T.integral stripSite) :
    Prop where
  route : u.Route x y
  grade : u.grade 0
  reduction_ne_zero : (T.reducedArrow u).val ≠ 0
  degreeZero_span (v : Arrow T.integral stripSite) : v.Route x y → v.grade 0 → ∃ c : ℂ, v = c • u
  reduction_span (v : Arrow O.interpretation stripSite.forgetWeights) : v.Route (T.forgetfulLabels.closedTerm x) (T.forgetfulLabels.closedTerm y) →
    v.grade 0 → ∃ c : ℂ, v = c • T.reducedArrow u

/-- Trace data. -/
structure RingSweepFactorization (W : CollisionTransport T) (m : Pose p)
    (u : Arrow T.laurent (blackSite (throughWire p))) where
  F : Context T.labels True stripSite (blackSite (throughWire p))
  tube : Tube p m.k F
  z : ClosedTerm T.labels True stripSite
  coloredLink : ColoredLink z 1 (m.localMovingRing.annularFrame + m.spectatorA.annularFrame)
  v : RingSweepPath T.labels p
  followsPair : FollowsPair m v
  lo : v.lo = F.fill z
  hi : v.hi = F.fill z
  mu : Arrow T.integral stripSite
  nu : Arrow T.integral stripSite
  left : IntegralBend (nil T.labels) z mu
  right : IntegralBend z (nil T.labels) nu
  evaluate : u = (T.action true).applyContext F (T.localizedArrow nu) * W.transportId v * (T.action true).applyContext F (T.localizedArrow mu)

def switch (g : Band → Band) (hand : Bool) : Bool :=
  let d₀ : ℝ := derivAt openBand openBand g 0 (1 : ℝ)
  if 0 < d₀ then hand else !hand

abbrev TorusEndFamily (T : TwistedTheory O) :=
  ∀ (p : Configuration tor) (_ : Bool), T.laurentHom (throughWire p) (throughWire p)

structure RealizesTrace (W : CollisionTransport T) (theta : TorusEndFamily T) : Prop where
  grade p hand : Morita.Homogeneous 0 (theta p hand)
  chart {p q : Configuration tor} (F : Unary (edge p).signature (edge q).signature)
      (big : NondegenerateInputs (fun _ : Unit => tor.cylinder) tor.cylinder)
      (sends : F.insert (fun _ => throughWire p) = throughWire q)
      (f : tor.X → tor.X) (g : Band → Band)
      (map : (F.placements ()).f = Prod.map f g) (bi : Bijective (F.placements ()).f)
      (hand : Bool) :
    (T.action true).applyContext (Term.weightZero T.labels (fun _ => ⟨throughWire p⟩) ⟨throughWire q⟩ F big)
        (T.arrow _ _ (theta p hand)) =
      T.arrow _ _ (theta q (switch g hand))
  loop {p : Configuration tor} (m : Pose p) :
    Nonempty (RingSweepFactorization W m (T.arrow _ _ (theta p m.hand)))

end PosedTrace
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

/-! ## Hom-width and degree-zero bend lines -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

structure SlopeAndRay (C : Cochain) : Prop where
  slope (d) (u : Morita.Cohomology C) : Morita.Homogeneous d u → u ≠ 0 → -(2*d.1) ≤ d.2
  ray (u v : Morita.Cohomology C) : Morita.Homogeneous 0 u → u ≠ 0 → Morita.Homogeneous 0 v → ∃ c : ℂ, v = c • u

open AnnularWords Skein.EnhancedSewing in

def TotalWidthTwo {R : PhasedCategories} {b : CylinderOps} {m : Models}
    (D : AnnularModelAt R b m .bare) :
    Prop :=
  ∀ x y, x.n + y.n = 2 →
    SlopeAndRay ((SurfaceCategory R .bare m.annulus).homComplex (D.words.obj x) (D.words.obj y))

namespace SlopeAndRay
variable {C D : Cochain}

lemma pull (h : SlopeAndRay D) (f : Morita.CohomologyMap C D) (inj : Injective f) :
    SlopeAndRay C where
  slope d u gr nz :=
    h.slope d _ (f.map_degree gr) (fun v => nz (inj (v.trans (map_zero _).symm)))
  ray u v gr nz k := by
    obtain ⟨c, e⟩ := h.ray _ _ (f.map_degree gr)
      (fun b => nz (inj (b.trans (map_zero _).symm))) (f.map_degree k)
    exact ⟨c, inj (e.trans (map_smul f.toLinearMap _ _).symm)⟩

lemma push (h : SlopeAndRay C) (f : Morita.CohomologyMap C D) (bij : Bijective f) :
    SlopeAndRay D :=
  h.pull (f.inv bij) (f.inv_bijective _).injective

lemma self {I : Type} {A : Morita.IndexedCategory I} {x : I} (h : SlopeAndRay (A.homComplex x x))
    (u : A.cohomHom x x) (gr : Morita.Homogeneous 0 u) :
    ∃ c : ℂ, u = c • A.one x := by
  rcases eq_or_ne (A.one x) 0 with z|n
  · refine ⟨0, ?_⟩
    calc
      u = u ⋄ A.one x := (Morita.cohomComp_id _).symm
      _ = _ := by rw [z,map_zero,zero_smul]
  exact h.ray _ u (A.one_degree x) n gr

end SlopeAndRay

namespace SlopeAndRay

variable {M : Manifold.Collars.CollaredPiece 2} {O : OrdinaryTheory} {T : TwistedTheory O}

abbrev HoldsAfterReduction {s : WeightedTangle.Site M} (T : TwistedTheory O)
    (x y : ClosedTerm T.labels True s) :=
  SlopeAndRay (O.interpretation.complex (T.forgetfulLabels.closedTerm x)
      (T.forgetfulLabels.closedTerm y))

lemma alongClosedPaths {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p q : P}
    (x y : ClosedPath T.labels True s p q) (h : HoldsAfterReduction T x.lo y.lo) :
    HoldsAfterReduction T x.hi y.hi :=
  h.push _ (O.transport.move_bijective (T.forgetfulLabels.termMap.closedPath x)
      (T.forgetfulLabels.termMap.closedPath y))

variable {s : WeightedTangle.Site M} {x y : ClosedTerm T.labels True s}

lemma vanishes_of_reduction (h : HoldsAfterReduction T x y) {d : Degree} (fine : d.2 ≤ -(2*d.1))
    {u : T.integral.homology x y} (g : Morita.Homogeneous d u) (z : T.reduceHom u = 0) : u = 0 :=
  T.liftingAxioms.detect (by
    intro n neg f gr
    by_contra nz
    have le := h.slope _ _ gr nz
    change -(2*(d.1+2*n)) ≤ d.2 + -2*n at le
    omega) u g z

lemma integral_bound (h : HoldsAfterReduction T x y) :
    SlopeAndRay (T.integral.complex x y) where
  slope d u gr nz := by
    by_contra! lt
    exact lt.not_ge (h.slope _ _ (T.reduceHom.map_degree gr)
        (fun z => nz (h.vanishes_of_reduction lt.le gr z)))
  ray u v g nz k := by
    obtain ⟨c, e⟩ := h.ray _ _ (T.reduceHom.map_degree g)
      (fun z => nz (h.vanishes_of_reduction le_rfl g z)) (T.reduceHom.map_degree k)
    exact ⟨c, sub_eq_zero.mp (h.vanishes_of_reduction le_rfl (k.sub (g.smul c)) (by
      rw [map_sub, e, sub_eq_zero]
      exact (map_smul T.reduceHom.toLinearMap _ _).symm))⟩

lemma line_self (h : HoldsAfterReduction T x x) {u : Arrow T.integral s}
    (route : u.Route x x) (g : u.grade 0) :
    ∃ c : ℂ, u = c • T.integral.idArrow x := by
  obtain ⟨_, rfl⟩ := route.write
  obtain ⟨c, e⟩ := (h.integral_bound).self _ g
  exact ⟨c, congrArg (T.integral.arrow x x) e⟩

lemma q_nonneg (h : HoldsAfterReduction T x y) {u : Arrow T.integral s}
    (route : u.Route x y) (nz : u.val ≠ 0) {q : ℤ} (g : u.grade (0, q)) :
    0 ≤ q := by
  obtain ⟨_, rfl⟩ := route.write
  exact h.integral_bound.slope _ _ g nz

open PosedTrace

lemma integralBend {x y : ClosedTerm T.labels True stripSite} (h : HoldsAfterReduction T x y)
    {u : Arrow T.integral stripSite} (route : u.Route x y)
    (g : u.grade 0) (nz : u.val ≠ 0) :
    IntegralBend x y u := by
  obtain ⟨_, rfl⟩ := route.write
  have k := (fun z => nz (h.vanishes_of_reduction le_rfl g z))
  refine ⟨route, g, k, ?_, ?_⟩
  · intro _ r gv
    obtain ⟨_, rfl⟩ := r.write
    obtain ⟨c, e⟩ := h.integral_bound.ray _ _ g nz gv
    exact ⟨c, congrArg (T.integral.arrow x y) e⟩
  · intro _ r gv
    obtain ⟨_, rfl⟩ := r.write
    obtain ⟨c, e⟩ := h.ray _ _ (T.reduceHom.map_degree g) k gv
    exact ⟨c, congrArg (O.interpretation.arrow _ _) e⟩

end SlopeAndRay

open PosedTrace

structure RingBounds {O : OrdinaryTheory} (T : TwistedTheory O) : Prop where
  one (x : ClosedTerm T.labels True stripSite) (g : FramedRing) :
    g.Annular → ColoredLink x 1 g.annularFrame → SlopeAndRay.HoldsAfterReduction T x x
  two (x : ClosedTerm T.labels True stripSite) (g h : FramedRing) :
    g.Annular → h.Annular → g.s ≠ h.s → ColoredLink x 1 (g.annularFrame + h.annularFrame) →
      SlopeAndRay.HoldsAfterReduction T (PosedTrace.nil T.labels) x ∧ SlopeAndRay.HoldsAfterReduction T x (PosedTrace.nil T.labels)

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
open Sweep (blackSite blackTerm)
set_option backward.isDefEq.lazyProjDelta false

variable {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {X Y : Labels}
  {g : Prop} {a : WeightedTangle.Boundary M}

structure FramedExtension (x : ClosedTerm X g s) (p : DecoratedTangle a) (u : Frame (Inner M)) :
    Prop where
  plain : x.marks = ∅
  black : x.profile 0 = frame p
  lit : x.profile 1 = u
  off (c : ℝ) : c ≠ 1 → c ≠ 0 → x.profile c = 0

namespace FramedExtension
variable {x y : ClosedTerm X g s} {p : DecoratedTangle a} {u : Frame (Inner M)}

lemma eq (h : FramedExtension x p u) (h' : FramedExtension y p u) : x = y := by
  refine ClosedTerm.ext (funext fun c => ?_) (h.plain.trans h'.plain.symm)
  rcases eq_or_ne c 0 with rfl|n
  · rw [h.black, h'.black]
  rcases eq_or_ne c 1 with rfl|m
  · rw [h.lit, h'.lit]
  rw [h.off c m n, h'.off c m n]

lemma dark (p : DecoratedTangle a) : FramedExtension (ClosedTerm.weightZero (g := g) X p) p 0 :=
  ⟨rfl, RegularTangle.weightZero_w p, RegularTangle.weightZero_weightZero p 1 one_ne_zero,
      fun c _ => RegularTangle.weightZero_weightZero p c⟩

lemma mirror (h : FramedExtension x p u) (k : OppositeLabels X Y) :
    FramedExtension (k.closedTerm x) p.opposite u :=
  ⟨by change k.mark '' x.marks = _; rw [h.plain, image_empty], h.black, h.lit, h.off⟩

open Skein.FramedCurve

variable {I : Type} [Fintype I] {L : I → Manifold.Collars.CollaredPiece 2}
  {d : ∀ i, WeightedTangle.Boundary (L i)}
variable (A : Insertion d a) (big : NondegenerateInputs L M)

lemma plug {q : ∀ i, DecoratedTangle (d i)} {z : ∀ i, ClosedTerm X g (blackSite (q i))}
    {v : ∀ i, Frame (Inner (L i))}
    (h : ∀ i, FramedExtension (z i) (q i) (v i)) :
    FramedExtension ((Term.weightZero X _ ⟨A.insert q⟩ A big).plug z) (A.insert q)
      (∑ i, pushFrame (A.placements i) (v i)) := by
  classical
  let B := Term.weightZero (g := g) X (fun i => ⟨q i⟩) ⟨A.insert q⟩ A big
  let defl (i) := ClosedTerm.weightZero (g := g) X (q i)
  have w0 : FramedExtension (B.plug defl) (A.insert q) 0 := by dsimp only [B,defl]; rw [Term.plug_weightZero]; exact dark _
  have rd (z : ∀ i, ClosedTerm X g (blackSite (q i))) i c :
      pullFrame (Inner (L i)) (A.placements i).f ((B.plug z).profile c) = (z i).profile c :=
    B.pasted_read _ _ _
  have out (c) {y} (hy : y ∈ Exterior A.placements) :
      (B.plug z).profile c y = (B.plug defl).profile c y :=
    (B.pasted_out _ _ hy).trans (B.pasted_out _ _ hy).symm
  have cmp (c) (e : ∀ i, (z i).profile c = (defl i).profile c) :
      (B.plug z).profile c = (B.plug defl).profile c := by
    funext y
    by_cases hy : y ∈ ⋃ i, range (A.placements i).f
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.mp hy
      apply (placeHere (A.placements i) p).cancel.mp
      rw [rd, rd, e]
    exact out c hy
  change FramedExtension (B.plug z) _ _
  have d0 (i) : FramedExtension (defl i) (q i) 0 := dark _
  constructor
  · simp only [Term.plug_marks, fun i => (h i).plain, image_empty, iUnion_empty, union_empty]
    rfl
  · exact (cmp 0 (fun i => (h i).black.trans (d0 i).black.symm)).trans w0.black
  · funext y
    rw [Finset.sum_apply]
    by_cases hy : y ∈ ⋃ i, range (A.placements i).f
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.mp hy
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · apply (placeHere (A.placements i) p).cancel.mp
        rw [rd, (h i).lit, (PushesFrame.canonical ..).back']
      · exact fun j _ n =>
          (PushesFrame.canonical _ _).off _ (fun k => disjoint_left.mp (A.disjoint_ranges n) k ⟨p, rfl⟩)
    · rw [out 1 hy, w0.lit, Pi.zero_apply]
      exact (Finset.sum_eq_zero (fun i _ =>
        (PushesFrame.canonical _ _).off _ (fun k => hy (mem_iUnion.mpr ⟨i, k⟩)))).symm
  · intro c one zero
    exact (cmp c (fun i => ((h i).off c one zero).trans
      ((d0 i).off c one zero).symm)).trans (w0.off _ one zero)

end FramedExtension

abbrev thinLocalDiagram {t : WeightedTangle.Site N} (g : Prop) (F : Context X True s t) :
    Context X g s t :=
  F.changeConstraint (fun _ => F.disjointWeights)

section rewrite
variable {b : WeightedTangle.Boundary N} (A : Unary a b)
  (big : NondegenerateInputs (fun _ : Unit => M) N)
  (p : DecoratedTangle a) (same : s = blackSite p)

def toBlackDiagram (X : Labels) : Context X True s (blackSite (A.insert (fun _ => p))) :=
  same.symm ▸ Term.weightZero X (fun _ => ⟨p⟩) ⟨A.insert (fun _ => p)⟩ A big

lemma toBlackDiagram_e (X : Labels) :
    (toBlackDiagram A big p same X).placements () = A.placements () := by
  subst s; rfl

lemma toBlackDiagram_draw {O : OrdinaryTheory} (T : TwistedTheory O) (u : Arrow T.laurent s)
    (v : Arrow T.laurent (blackSite p)) (e : HEq u v) :
    (T.action true).applyContext (toBlackDiagram A big p same T.labels) u =
      (T.action true).applyContext (Term.weightZero T.labels (fun _ => ⟨p⟩)
          ⟨A.insert (fun _ => p)⟩ A big) v := by
  subst s; cases e; rfl

lemma FramedExtension.toBlackDiagram {x : ClosedTerm X g s} {u : Frame (Inner M)}
    (h : FramedExtension x p u) :
    FramedExtension ((thinLocalDiagram g (toBlackDiagram A big p same X)).fill x)
      (A.insert (fun _ => p)) (FramedCurve.pushFrame (A.placements ()) u) := by
  subst s
  have k := FramedExtension.plug A big (z := fun _ => x) (fun _ => h)
  rw [Fintype.sum_unique] at k
  exact k

lemma forgetWeights_black {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2}
    {d : ∀ i, WeightedTangle.Boundary (L i)}
    (A : Insertion d a) (big : NondegenerateInputs L M) (cod : Nonempty (DecoratedTangle a))
      (dom : ∀ i, Nonempty (DecoratedTangle (d i)))
    (k : ForgetfulLabels X Y) :
    k.term (Term.weightZero X dom cod A big) = Term.weightZero Y dom cod A big :=
  Term.ext (forgetWeight_fixed (RegularOp.weightZero_weightZero dom cod A big)) (image_empty _)
    (fun _ => rfl)

lemma toBlackDiagram_dim (k : ForgetfulLabels X Y)
    (x : ClosedTerm X True s) (q : DecoratedTangle a)
    (h : HEq (k.closedTerm x) (blackTerm Y q)) :
    k.closedTerm ((toBlackDiagram A big p same X).fill x) = blackTerm Y
      (A.insert (fun _ => q)) := by
  subst s
  rw [ForgetfulLabels.fill]
  change Context.fill (k.term (Term.weightZero X (fun _ => ⟨p⟩) ⟨A.insert (fun _ => p)⟩ A big)) _ =
    _
  erw [forgetWeights_black, eq_of_heq h]
  exact Term.plug_weightZero A big _

lemma mirror_dim (k : ForgetfulLabels X Y) (F : OppositeLabels X X)
    (x : ClosedTerm X True (blackSite p)) (empty : x.marks = ∅) (q : DecoratedTangle a)
    (h : k.closedTerm x = blackTerm Y q) :
    k.closedTerm (F.closedTerm x) = blackTerm Y q.opposite := by
  refine ClosedTerm.ext ?_ ?_
  · funext c
    change (k.closedTerm x).profile c = _
    rw [h]
    rcases eq_or_ne c 0 with rfl|n
    · rw [blackTerm_w, blackTerm_w]; rfl
    rw [blackTerm_asleep Y q c n, blackTerm_asleep Y q.opposite c n]
  · change _ '' (_ '' x.marks) = ∅
    rw [empty, image_empty, image_empty]

end rewrite

open Skein.CylinderReparam Skein.Cylinder
variable {U : Manifold.Collars.OrientedManifold 2}

abbrev BlackSite (p : PhasedTangle.Boundary .bare U.toOpenManifold) :=
  blackSite (constantDecoration p)

abbrev lowSlot : Sweep.Interval := OrderedPair.half.l.toHomothety

abbrev highSlot : Sweep.Interval := OrderedPair.half.r.toHomothety

lemma slot_low : lowSlot ≤ 1 := by
  rw [Interval.le_iff, Interval.one_lo, Interval.one_hi,
    LittleDisks.Homothety.lo_eq, LittleDisks.Homothety.hi_eq]
  norm_num [lowSlot, OrderedPair.half]

lemma slot_high : highSlot ≤ 1 := by
  rw [Interval.le_iff, Interval.one_lo, Interval.one_hi,
    LittleDisks.Homothety.lo_eq, LittleDisks.Homothety.hi_eq]
  norm_num [highSlot, OrderedPair.half]

variable [Nonempty U.X] (p : PhasedTangle.Boundary .bare U.toOpenManifold)

omit [Nonempty U.X] in
lemma mirror_blackSite :
    (constantDecoration p).mirror = constantDecoration p := by
  rw [DecoratedTangle.mirror, constantDecoration_flat, ExtendedDecoration.mirror_through]
  rfl

lemma nondegenerate_band {I : Type} : NondegenerateInputs (fun _ : I => U.cylinder) U.cylinder :=
  fun _ => Or.inl ⟨(Classical.ofNonempty, 0)⟩

lemma nondegenerate_negative_band :
    NondegenerateInputs (fun _ : Unit => U.cylinder.neg) U.cylinder :=
  fun _ => Or.inl ⟨(Classical.ofNonempty, 0)⟩

def spectator (F : OppositeLabels X X) (x : ClosedTerm X True (BlackSite p)) :
    ClosedTerm X True (BlackSite p) :=
  (toBlackDiagram (Boundary.unit p).flip nondegenerate_negative_band (constantDecoration p).opposite
      (Site.minus_weightZero _ _) X).fill (F.closedTerm x)

lemma FramedExtension.spectator (F : OppositeLabels X X) {x : ClosedTerm X True (BlackSite p)} {u}
    (h : FramedExtension x (constantDecoration p) u) :
    FramedExtension (spectator p F x) (constantDecoration p) (FramedCurve.pushFrame
        (flipPlacement U) u) := by
  have t : FramedExtension _ (constantDecoration p).mirror _ :=
    (h.mirror F).toBlackDiagram (Boundary.unit p).flip nondegenerate_negative_band (constantDecoration p).opposite
      (Site.minus_weightZero _ _)
  rw [mirror_blackSite] at t
  exact t

lemma spectator_dim (k : ForgetfulLabels X Y) (F : OppositeLabels X X)
    {x : ClosedTerm X True (BlackSite p)} {u} (h : FramedExtension x (constantDecoration p) u)
    (q : DecoratedTangle (Boundary.unit p).signature)
    (val : k.closedTerm x = blackTerm Y q) :
    k.closedTerm (spectator p F x) = blackTerm Y q.mirror :=
  toBlackDiagram_dim (Boundary.unit p).flip nondegenerate_negative_band
    (constantDecoration p).opposite
    (Site.minus_weightZero _ _) k (F.closedTerm x) q.opposite
      (heq_of_eq (mirror_dim (constantDecoration p) k F x h.plain q val))

variable [IntervalOperations]

abbrev binaryStack := joinOp (e := Boundary.unit p) (d := Boundary.unit p) rfl .half

omit [Nonempty U.X] in
lemma binaryStack_l : (binaryStack p).placements false = rescaleSlot U lowSlot := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  rw [(joinSpec (e := Boundary.unit p) (d := Boundary.unit p) rfl .half).placeL]
  exact funext fun z => Prod.ext rfl (Subtype.ext (rescaleSlot_snd U slot_low z).symm)

omit [Nonempty U.X] in
lemma binaryStack_r : (binaryStack p).placements true = rescaleSlot U highSlot := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  rw [(joinSpec (e := Boundary.unit p) (d := Boundary.unit p) rfl .half).placeR]
  exact funext fun z => Prod.ext rfl (Subtype.ext (rescaleSlot_snd U slot_high z).symm)

omit [Nonempty U.X] in
lemma binaryStack_base :
    (binaryStack p).insert (pair (constantDecoration p) (constantDecoration p)) =
      constantDecoration p :=
  (constantDecoration_concat (constantDecoration p) .half).trans (rescale_constantDecoration ..)

private def stackThroughWires (X : Labels) (g : Prop) :=
  Term.weightZero (g := g) X
    (fun i => ⟨pair (constantDecoration p) (constantDecoration p) i⟩) ⟨constantDecoration p⟩
    (binaryStack p) nondegenerate_band

def tensorRight (z : ClosedTerm X True (BlackSite p)) :
    Context X True (BlackSite p) (BlackSite p) :=
  (stackThroughWires p X True).low z

lemma FramedExtension.fill_tensorRight {x : ClosedTerm X False (BlackSite p)}
    {z : ClosedTerm X True (BlackSite p)}
    {u v} (h : FramedExtension x (constantDecoration p) u) (k : FramedExtension z
        (constantDecoration p) v) :
    FramedExtension ((thinLocalDiagram False (tensorRight p z)).fill x) (constantDecoration p)
      (FramedCurve.pushFrame (rescaleSlot U lowSlot) u + FramedCurve.pushFrame
          (rescaleSlot U highSlot) v) := by
  let zz : ClosedTerm X False (BlackSite p) := z.changeConstraint (fun _ => z.disjointWeights)
  have kk : FramedExtension zz (constantDecoration p) v := ⟨k.plain, k.black, k.lit, k.off⟩
  have e :
      (thinLocalDiagram False (tensorRight p z)).fill x =
        (stackThroughWires p X False).binaryFunctor x zz := by
    change Context.fill (tensorRight p z).allowCollisions x = _
    rw [tensorRight, Term.low, Term.partialSubstitution_allowCollisions]
    exact (stackThroughWires p X False).fill_partialSubstitution_at _ false (both x zz) (by rintro (_|_) n; exact False.elim (n rfl); rfl)
  rw [e]
  have t := FramedExtension.plug (binaryStack p) nondegenerate_band
    (q := pair (constantDecoration p) (constantDecoration p))
    (z:=both x zz) (v:=both u v) (by rintro (_|_); exact h; exact kk)
  rw [binaryStack_base, Fintype.sum_bool, add_comm, binaryStack_l, binaryStack_r] at t
  exact t

private lemma twoTier_dim (k : ForgetfulLabels X Y) :
    k.term (stackThroughWires p X True) = stackThroughWires p Y True :=
  forgetWeights_black ..

abbrev leftSlot (v : DecoratedTangle (Boundary.unit p).signature) :=
  CylinderMovie.slotL (binaryStack p) v

abbrev leftTensor (X : Labels) (v : DecoratedTangle (Boundary.unit p).signature) :
    Context X True (BlackSite p) (BlackSite p) :=
  Term.weightZero X (fun _ => ⟨constantDecoration p⟩) ⟨constantDecoration p⟩
    (leftSlot p v) nondegenerate_band

lemma leftTensor_hit (X : Labels) (u v : DecoratedTangle (Boundary.unit p).signature) :
    (leftTensor p X v).fill (blackTerm X u) = blackTerm X (concat u v rfl .half) :=
  Term.plug_weightZero (leftSlot p v) nondegenerate_band _

lemma tensorRight_dim (k : ForgetfulLabels X Y) (z : ClosedTerm X True (BlackSite p))
    (v : DecoratedTangle (Boundary.unit p).signature) (value : k.closedTerm z = blackTerm Y v) :
    k.term (tensorRight p z) = leftTensor p Y v := by
  rw [tensorRight, Term.low, ForgetfulLabels.partialSubstitution, twoTier_dim]
  apply Context.test (blackTerm Y (constantDecoration p)) (blackTerm Y (constantDecoration p))
  · exact Term.partialSubstitution_placements ..
  rw [leftTensor_hit]
  have e := Term.plug_weightZero (X := Y) (g := True) (binaryStack p) nondegenerate_band
    (pair (constantDecoration p) v)
  exact (Term.fill_partialSubstitution_at (stackThroughWires p Y True) _ false
    (fun i => blackTerm Y (pair (constantDecoration p) v i))
    (by rintro (_|_) n; exact False.elim (n rfl); exact value.symm)).trans e

lemma tensorRight_fill_dim (k : ForgetfulLabels X Y) (x z : ClosedTerm X True (BlackSite p))
    (u v : DecoratedTangle (Boundary.unit p).signature)
    (hx : k.closedTerm x = blackTerm Y u) (hz : k.closedTerm z = blackTerm Y v) :
    k.closedTerm ((tensorRight p z).fill x) = blackTerm Y (concat u v rfl .half) := by
  rw [ForgetfulLabels.fill, tensorRight_dim p k z v hz, hx, leftTensor_hit]

end SideBends
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
