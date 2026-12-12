import OAI.Geometry.ExoticSphere.Sweep.AdditiveTrace

/-!
Nest two cup and cap pairs to compute the trace of stacked wires as a product.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {K : I → Manifold.Collars.CollaredPiece 2}
  {sites : ∀ i, Skein.WeightedTangle.Site (K i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}
  {C : Interpretation X} {W : FunctorialAction C}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

/-! Multiplication by stacking. -/

abbrev OrderedIntervals.outer (T : OrderedIntervals) (i j : Interval) := i*T.l ⊔ j*T.r

abbrev OrderedIntervals.inner (T : OrderedIntervals) (i j : Interval) := i*T.r ⊔ j*T.l

abbrev fold (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] (e : i.Before j) :=
  pairSlots U le_sup_left le_sup_right e

namespace OrderedIntervals

variable (T : OrderedIntervals) (e : i.Before j)

lemma outer_le : T.outer i j ≤ i ⊔ j :=
  sup_le_sup (T.low _) (T.high _)

lemma inner_le : T.inner i j ≤ i ⊔ j :=
  sup_le_sup (T.high _) (T.low _)

include e

lemma edgeO : (i*T.l).Before (j*T.r) := e.mono (T.low _) (T.high _)

lemma edgeI : (i*T.r).Before (j*T.l) := e.mono (T.high _) (T.low _)

variable (a b : ClosedTerm X True (vacuumStrip U))

def outerSlot :=
  (inside U (i ⊔ j) (T.outer i j)).up
    ((fold U (T.edgeO e)).pair a b)

lemma markedWire_outerSlot :
    markedWire (T.outerSlot e a b) =
      markedWire ((inside U (i ⊔ j) (i*T.l)).up a) +
      markedWire ((inside U (i ⊔ j) (j*T.r)).up b) :=
  (base U _).push_pair T.outer_le _ _ _ _ _

omit e [Nonempty U.X] in
lemma pair_separated {F : SupportPair U.cylinder.inside.X} (D : VacuumStripPair U)
    {x : ClosedTerm X True (vacuumStrip U)}
    (hp : markedWire x = markedWire (D.l.up a) + markedWire (D.r.up b))
    (hl : Separated D.l.support F) (hr : Separated D.r.support F) :
      Separated (fullSupport x) F := by
  have eq := markedWire_ext (hp.trans (D.markedWire_pair a b).symm)
  rw [eq, D.fullSupport_pair]
  exact (hl.mono (D.l.fullSupport_up a) le_rfl).sup_left (hr.mono (D.r.fullSupport_up b) le_rfl)

lemma core_backgroundSlot :
    BackgroundSlot (base U (i ⊔ j)) (T.outerSlot e a b) (T.inner i j) := by
  refine ⟨vacuumStrip_portless _, T.inner_le, ?_⟩
  have lo := (T.low i).trans (le_sup_left (b := j))
  have hi := (T.high j).trans (le_sup_right (a := i))
  exact pair_separated a b (pairSlots U lo hi (T.edgeO e)) (T.markedWire_outerSlot e a b)
    (inside_separated U lo T.inner_le ((T.before i).supR (e.mono (T.low _) (T.low _))))
    (inside_separated U T.inner_le hi ((e.mono (T.high _) (T.high _)).supL (T.before j))).symm

def core := (T.core_backgroundSlot e a b).slot

lemma core_empty :
    (T.core e a b).fill (empty X True _) = T.outerSlot e a b :=
  (T.core_backgroundSlot e a b).add_empty

lemma core_fill (c d) :
    (T.core e a b).fill ((fold U (T.edgeI e)).pair c d) =
      (fold U e).pair (T.stack a c) (T.stack d b) := by
  let base' := base U (i ⊔ j)
  apply markedWire_ext
  rw [core, BackgroundSlot.slot, Window.markedWire_load, markedWire_outerSlot]
  have eq := base'.push_pair T.inner_le le_sup_left le_sup_right (T.edgeI e) c d
  erw [eq]
  rw [WindowPair.markedWire_pair]

  simp only [Window.markedWire_up]
  erw [T.push base' le_sup_left a c, T.push base' le_sup_right d b]
  abel

end OrderedIntervals

abbrev OrderedTriple.low (t : OrderedTriple) (T : OrderedIntervals) := t.child T.left T.right

abbrev OrderedTriple.high (t : OrderedTriple) (T : OrderedIntervals) := t.child T.right T.left

lemma OrderedTriple.low_sub (t : OrderedTriple) (T : OrderedIntervals) : (t.low T).Sub t :=
  t.child_sub ..

lemma OrderedTriple.high_sub (t : OrderedTriple) (T : OrderedIntervals) : (t.high T).Sub t :=
  t.child_sub ..

structure NestedDuals (C : Interpretation X) (t : OrderedTriple) (T : OrderedIntervals)
    (x y : ClosedTerm X True (vacuumStrip U)) where
  L : DualPair C (t.low T) x
  R : DualPair C (t.high T) y

lemma hole_draw (A : Window N M)
    {f : Arrow C (vac N)} {a b} (h : f.Route a b) (W : FunctorialAction C) :
    (W.applyContext (A.hole X True) f).Route (A.up a) (A.up b) := by
  have r := h.applyContext W.toContextAction (A.hole X True)
  rwa [Window.fill, Window.fill] at r

namespace NestedDuals
variable {T : OrderedIntervals} {x y : ClosedTerm X True (vacuumStrip U)}
    (A : NestedDuals C t T x y) (W : FunctorialAction C)

def spectator := T.stack A.R.spectator A.L.spectator

def etaO := W.applyContext ((inside U t.first (t.low T).first).hole X True) A.L.eta

def etaI := W.applyContext (T.core t.lm x A.L.spectator) A.R.eta

lemma etaO_route :
    (A.etaO W).Route (empty X True _) (T.outerSlot t.lm x A.L.spectator) := by
  have h := hole_draw (inside U t.first (t.low T).first) A.L.birth W
  rw [Window.up_empty] at h
  exact h

lemma etaI_route :
    (A.etaI W).Route (T.outerSlot t.lm x A.L.spectator)
      ((t.birth U).pair (T.stack x y) A.spectator) := by
  have h := A.R.birth.applyContext W.toContextAction (T.core t.lm x A.L.spectator)
  exact ⟨h.1.trans (T.core_empty ..), h.2.trans (T.core_fill ..)⟩

def epsI := W.applyContext (T.core t.mr A.R.spectator y) A.L.eps

def epsO := W.applyContext ((inside U t.last (t.high T).last).hole X True) A.R.eps

lemma epsO_route :
    (A.epsO W).Route (T.outerSlot t.mr A.R.spectator y) (empty X True _) := by
  have h := hole_draw (inside U t.last (t.high T).last) A.R.death W
  rw [Window.up_empty] at h
  exact h

lemma epsI_route :
    (A.epsI W).Route ((t.death U).pair A.spectator (T.stack x y))
      (T.outerSlot t.mr A.R.spectator y) := by
  have h := A.L.death.applyContext W.toContextAction (T.core t.mr A.R.spectator y)
  exact ⟨h.1.trans (T.core_fill ..), h.2.trans (T.core_empty ..)⟩

def dualPair : DualPair C t (T.stack x y) where
  spectator := A.spectator
  eta := A.etaI W * A.etaO W
  eps := A.epsO W * A.epsI W
  birth := (A.etaI_route W).mul (A.etaO_route W)
  death := (A.epsO_route W).mul (A.epsI_route W)
  degree := A.R.degree + A.L.degree
  homDegree_zero := by simp [A.R.homDegree_zero,A.L.homDegree_zero]
  grade_eta :=
    Arrow.grade_mul (W.grade_applyContext _ A.R.grade_eta) (W.grade_applyContext _ A.L.grade_eta)
  grade_eps := by
    rw [neg_add]
    exact Arrow.grade_mul (W.grade_applyContext _ A.R.grade_eps)
      (W.grade_applyContext _ A.L.grade_eps)

variable {W : FunctorialAction C} {c : Sweep.Slots U M}
    (G : StepContext W g c s)

lemma start_le (o : c.ok t.first) :
    G.start (A.dualPair W) ≤ G.start A.R * G.start A.L := by
  change G.localStroke _ (A.etaI W * A.etaO W) ≤ _
  rw [G.localStroke_mul _ ((A.etaI_route W).join (A.etaO_route W))]
  apply Step.mul_mono
  · exact G.inner o (t.high_sub T).first
      (Window.mem_step _ _ _ _ _ (T.core_backgroundSlot t.lm x A.L.spectator).separated)
  · exact G.inner o (t.low_sub T).first (Window.hole_mem ..)

lemma stop_le (o : c.ok t.last) :
    G.stop (A.dualPair W) ≤ G.stop A.R * G.stop A.L := by
  change G.localStroke _ (A.epsO W * A.epsI W) ≤ _
  rw [G.localStroke_mul _ ((A.epsO_route W).join (A.epsI_route W))]
  apply Step.mul_mono
  · exact G.inner o (t.high_sub T).last (Window.hole_mem ..)
  · exact G.inner o (t.low_sub T).last
      (Window.mem_step _ _ _ _ _ (T.core_backgroundSlot t.mr A.R.spectator y).separated)

lemma disjoint (t : OrderedTriple) (T : OrderedIntervals) :
    (t.high T).first.Before (t.low T).last :=
  ((t.lm.mono (T.high _) (T.high _)).supR (t.lr.mono (T.high _) (T.low _))).supL
    ((T.before t.m).supR (t.mr.mono (T.low _) (T.low _)))

lemma commutesUpTo (o : c.ok t.hull) :
    CommutesUpTo (G.stop A.L) (G.start A.R) 1 :=
  (G.stop_admissibleStep _).commutesUpTo_left (G.start_admissibleStep _)
    (c.separated o ((t.high_sub T).first.trans t.first_le)
      ((t.low_sub T).last.trans t.last_le) (disjoint t T)).symm

end NestedDuals

def shortStepContext (D : Transport W g) (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X]
    (t : OrderedTriple) :
    StepContext W g (base U t.hull) (vacuumStrip U) :=
  ⟨D, vacuumStrip_portless U⟩

lemma DualPair.snake_mem (D : Transport W g)
    {x : ClosedTerm X True (vacuumStrip U)} (A : DualPair C t x) :
    A.snake W ∈ (shortStepContext D U t).stop A * (shortStepContext D U t).start A :=
  Step.mul_mem ((pairSlots U t.lh t.last_le t.l_last).right_step x W A.eps)
    ((pairSlots U t.first_le t.rh t.first_r).left_step x W A.eta) (A.join W)

lemma OrderedTriple.directPath_mem (D : Transport W g) (t : OrderedTriple)
    (h : AdmissibleInterval (base U t.hull) ⊤ t.hull) (x : ClosedTerm X True (vacuumStrip U)) :
    D.transportId (t.directPath g x) ∈ h.shortLeg.walk D (vacuumStrip_portless U)
      (AdmissibleSweepTerm.top x) := by
  let b := empty X True U.cylinder
  have e : Separated (fullSupport b) (totalSupportSupport (base U t.hull) ⊤ t.r t.l) := by
    rw [show fullSupport b = ⊥ from fullSupport_empty ..]; exact Separated.bot.symm
  refine ⟨b, e, congrArg D.transportId (TermPath.ext (funext fun p => markedWire_ext ?_))⟩
  unfold b; rw [Leg.path_markedWire, markedWire_empty, zero_add, OrderedTriple.directPath, movingWindowPath_markedWire]

lemma StepContext.short_snakeIdentity {c : Sweep.Slots U M} {V}
    (G : StepContext W g c s) (h : AdmissibleInterval c V t.hull)
    {x : ClosedTerm X True (vacuumStrip U)}
    (hx : AdmissibleSweepTerm c V g x) {A : DualPair C t x} (n : A.SnakeIdentity G.transport) :
    h.shortLeg.walk G.transport G.portless hx ≤ G.stop A * G.start A := by
  have m := G.short_le h hx ((A.scaledSnake_one _).mpr n)
  rwa [one_smul] at m

lemma NestedDuals.snakeIdentity {T : OrderedIntervals} {x y : ClosedTerm X True (vacuumStrip U)}
    (A : NestedDuals C t T x y) (D : Transport W g)
    (l : A.L.SnakeIdentity D) (r : A.R.SnakeIdentity D) :
    (A.dualPair W).SnakeIdentity D := by
  let G := shortStepContext D U t
  have h : AdmissibleInterval (base U t.hull) ⊤ t.hull := .top le_rfl

  have a := Step.mono (Step.mul_mono (A.stop_le G t.last_le) (A.start_le G t.first_le))
    ((A.dualPair W).snake_mem D)
  rw [mul_assoc, (A.commutesUpTo G le_rfl).commute_assoc, ← mul_assoc] at a
  have b :=
    Step.mono (h.shortLeg.stagger T t.lr (vacuumStrip_portless U) D (AdmissibleSweepTerm.top x)
        (AdmissibleSweepTerm.top y))
    (t.directPath_mem D h _)
  have w := Step.mono (Step.mul_mono
    (G.short_snakeIdentity (h.mono (t.high_sub T).hull) (AdmissibleSweepTerm.top y) r)
    (G.short_snakeIdentity (h.mono (t.low_sub T).hull) (AdmissibleSweepTerm.top x) l)) b
  exact Step.unique _ a w (((A.dualPair W).snake_route W).1.trans (t.directPath_lo ..).symm)

namespace OrderedTriple
variable (t : OrderedTriple) (T : OrderedIntervals)

abbrev lap := t.l ⊔ t.r.dn

lemma forward (s : t.hull.Short) : t.r.dn.Before t.l :=
  (t.lr.pair s t.lh t.rh).dn.1

lemma lap_pair {S : OrderedTriple} {i : Interval}
    (s : t.hull.Short) (g : S.Sub t)
    (a : S.l.Before i) (b : i.Before S.r) :
    S.lap.Pair i :=
  have j := g.hull
  have e : i ≤ t.hull := (a.between b).trans j
  (a.pair s (S.lh.trans j) e).supL (b.pair s e (S.rh.trans j)).dn

lemma lap_low (s : t.hull.Short) :
    (t.low T).lap.Pair (t.high T).first :=
  t.lap_pair s (t.low_sub T)
    ((T.before t.l).supR (t.lm.mono (T.low _) (T.low _)))
    ((NestedDuals.disjoint t T).right (t.low T).right_le_last)

lemma lap_high (s : t.hull.Short) :
    (t.high T).lap.Pair (t.low T).last :=
  t.lap_pair s (t.high_sub T)
    ((NestedDuals.disjoint t T).left (t.high T).left_le_first)
    ((t.mr.mono (T.high _) (T.high _)).supL (T.before t.r))

end OrderedTriple

namespace StepContext
variable {c : AnnularChart U M} {V : SupportPair M.inside.X}
    (G : StepContext W g c.slots s)

def throughGap (h : AdmissibleInterval c.slots V t.hull) (x : ClosedTerm X True (vacuumStrip U)) :=
  G.transportStep h.long.span x

lemma throughGap_admissible (h : AdmissibleInterval c.slots V t.hull)
    (x : ClosedTerm X True (vacuumStrip U)) :
    G.AllowedSteps t.lap 0 (G.throughGap h x) :=
  G.transportStep_admissible h.long.span x

/-- Whole trace expression. -/
def completeTrace (h : AdmissibleInterval c.slots V t.hull)
    {x : ClosedTerm X True (vacuumStrip U)} (A : DualPair C t x) :=
  G.stop A * G.throughGap h x * G.start A

lemma throughGap_le (h : AdmissibleInterval c.slots V t.hull)
    {j : Interval} (L : Leg c.slots V t.l j) (e : j = t.r.dn)
    {x : ClosedTerm X True (vacuumStrip U)}
    (hx : AdmissibleSweepTerm c.slots V g x) :
    L.walk G.transport G.portless hx ≤ G.throughGap h x := by
  subst j
  exact L.walk_le ..

end StepContext

lemma AdmissibleInterval.low {c : Sweep.Slots U M} {V} (h : AdmissibleInterval c V t.hull)
    (T : OrderedIntervals) :
    AdmissibleInterval c V (t.low T).hull :=
  h.mono (t.low_sub T).hull

lemma AdmissibleInterval.high {c : Sweep.Slots U M} {V} (h : AdmissibleInterval c V t.hull)
    (T : OrderedIntervals) :
    AdmissibleInterval c V (t.high T).hull :=
  h.mono (t.high_sub T).hull

namespace NestedDuals

variable {T : OrderedIntervals} {x y : ClosedTerm X True (vacuumStrip U)}
    (A : NestedDuals C t T x y)

lemma round_le
    {c : AnnularChart U M} {V}
    (G : StepContext W g c.slots s)
    (h : AdmissibleInterval c.slots V t.hull)
    (hx : AdmissibleSweepTerm c.slots V g x)
    (hy : AdmissibleSweepTerm c.slots V g y) :
    G.stop (A.dualPair W) * h.long.walk G.transport G.portless (hx.stack hy T) *
      G.start (A.dualPair W) ≤
      G.completeTrace (h.high T) A.R * G.completeTrace (h.low T) A.L := by
  have split := (h.long.stagger T (t.forward h.short) G.portless G.transport hx hy).trans
    (Step.mul_mono
      (G.throughGap_le (h.high T) (h.long.high T) (mul_assoc _ _ _) hy)
      (G.throughGap_le (h.low T) (h.long.low T) (mul_assoc _ _ _) hx))
  refine (Step.mul_mono (Step.mul_mono (A.stop_le G (h.short.mono t.last_le)) split)
    (A.start_le G (h.short.mono t.first_le))).trans_eq ?_
  have a := (G.throughGap_admissible (h.low T) x).commutesUpTo_left (G.start_admissibleStep A.R)
    (c.separated (t.lap_low T h.short))
  have b := (G.stop_admissibleStep A.L).commutesUpTo_left (G.throughGap_admissible (h.high T) y)
    (c.separated (t.lap_high T h.short)).symm
  simp only [StepContext.completeTrace, mul_assoc]
  rw [a.commute_assoc, b.commute_assoc, (A.commutesUpTo G h.ok).commute_assoc]

/-- Stack equation on raw readings, no sharpness needed. -/
lemma traceStroke (D : Transport W g) (B : SweepRegion X U s) (h : B.admissibleInterval t.hull)
    (hx : B.Allows g x) (hy : B.Allows g y) :
    (A.dualPair W).traceStroke D B h (hx.stack hy T) =
      A.R.traceStroke D B (h.high T) hy * A.L.traceStroke D B (h.low T) hx := by
  have k := hx.stack hy T
  have r := A.R.traceStroke_route D B (h.high T) hy
  have l := A.L.traceStroke_route D B (h.low T) hx
  let S := A.dualPair W
  exact Step.unique _
    (Step.mono (A.round_le (B.stepContext D) h hx hy)
      (S.traceStroke_chain D B h k (S.enter_mem W (B.backgroundSlot h))
        (h.long.walk_mem D B.portless k _ (B.long_separated h S.spectator)) (S.exit_mem W (B.backgroundSlot h))))
    (Step.mul_mem (A.R.traceStroke_mem ..) (A.L.traceStroke_mem ..) (r.join l))
    ((S.traceStroke_route D B h k).1.trans l.1.symm)

end NestedDuals

/-- Multiplicative rule. The left (lower) factor is run first. -/
lemma TraceExists.stack {D : Transport W g} {B : SweepRegion X U s}
    (v : TraceExists D B)
    {x y : ClosedTerm X True (vacuumStrip U)}
    (hx : B.Allows g x) (hy : B.Allows g y)
    (T : OrderedIntervals) :
    sweepTrace D B (T.stack x y) = sweepTrace D B y * sweepTrace D B x := by
  obtain ⟨t, h⟩ := v.exists_gap
  obtain ⟨l, w⟩ := v.hasDuals (t.low T) x
  obtain ⟨r, p⟩ := v.hasDuals (t.high T) y
  let A : NestedDuals C t T x y := ⟨l, r⟩
  apply B.endStroke_injective
  rw [← v.traceStroke (hx.stack hy T) h (A.snakeIdentity D w p), B.endStroke_mul,
    ← v.traceStroke hy (B.network.mono h (t.high_sub T).hull) p,
    ← v.traceStroke hx (B.network.mono h (t.low_sub T).hull) w]
  exact A.traceStroke D B h.admissibleInterval hx hy

end Sweep

end

end OAI.Geometry.ExoticSphere
