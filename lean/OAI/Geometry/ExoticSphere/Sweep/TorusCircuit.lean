import OAI.Geometry.ExoticSphere.CrossingBounds.LeadingAction
import OAI.Geometry.ExoticSphere.Sweep.IntegralSideBends

/-!
Compute the value of a torus circuit by subdividing it into crossings and regular intervals.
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

namespace SideBends
set_option backward.isDefEq.lazyProjDelta false
open CrossingBounds

private abbrev I := Topology.Prism.interval

variable (X : Labels) (M : AnnularWords.Models) {m : ℕ} [EvenSize m]

abbrev RegularProfile (m : ℕ) := {p : CrossingBounds.Profile // CrossingBounds.Regular m p}

def regularProfile (m : ℕ) [EvenSize m] : RegularProfile m :=
  ⟨.level 0, fun i e => by
    have k : 0 = transversePosition i :=
      angle_inj m e (abs_lt.mpr (by constructor <;> linarith [limits_X i]))
    linarith [limits_X i]⟩

def lap (r : RegularProfile m) : RegularProfile m :=
  ⟨r.val.subtractPeriod m, fun i e => r.prop i ((angle_sub_length m _).symm.trans e)⟩

def regularProfileZ (r : RegularProfile m) : RegularTangle (ambientBoundary M m) :=
  ⟨linkWithLoop M m r.val, linkWithLoop_disjointWeights_iff.mpr r.prop⟩

lemma lap_Z (r : RegularProfile m) : regularProfileZ M (lap r) = regularProfileZ M r :=
  by
    unfold regularProfileZ
    have key : ∀ (u v : ColoredTangle (ambientBoundary M m)) (h k), u = v →
        (⟨u, h⟩ : RegularTangle (ambientBoundary M m)) = ⟨v, k⟩ := by
      rintro u v h k rfl; rfl
    exact key _ _ _ _ (linkWithLoop_subtractPeriod M m r.val)

def seg (a b : RegularProfile m) : ClosedPath X False (fun _ => ambientBoundary M m) (0 : I) 1 :=
  ⟨_, TermPlot.ofColoredTangle _ (.const _) ((SmoothProfiles.segment a.val b.val).low M m)
      (fun _ => False.elim),
      linkWithLoop_disjointWeights_iff.mpr (by rw [Profile.segment_zero]; exact a.prop),
      linkWithLoop_disjointWeights_iff.mpr (by rw [Profile.segment_one]; exact b.prop)⟩

lemma seg_lo (a b : RegularProfile m) :
    (seg X M a b).lo = ClosedTerm.of X (regularProfileZ M a) :=
  ClosedTerm.ext (congrArg (fun p => (linkWithLoop M m p).profile)
    (Profile.segment_zero a.val b.val)) rfl

lemma seg_hi (a b : RegularProfile m) :
    (seg X M a b).hi = ClosedTerm.of X (regularProfileZ M b) :=
  ClosedTerm.ext (congrArg (fun p => (linkWithLoop M m p).profile)
    (Profile.segment_one a.val b.val)) rfl

def looseTerm (z : ColoredTangle (ambientBoundary M m)) :
    ClosedTerm X False (ambientBoundary M m) :=
  ClosedTerm.ofColoredTangle X z False.elim

lemma seg_at (a b : RegularProfile m) t :
    (seg X M a b).atP t = looseTerm X M (linkWithLoop M m (a.val.segment b.val t)) :=
  rfl

lemma seg_lap (a b : RegularProfile m) :
    seg X M (lap a) (lap b) = seg X M a b := by
  apply TermPath.ext
  funext t
  rw [seg_at, seg_at]
  have H (c : RegularProfile m) : (lap c).val = c.val.subtractPeriod m := rfl
  rw [H, H, ← Profile.thickenedPage_segment, linkWithLoop_subtractPeriod]

variable {X M}
variable {O : OrdinaryTheory} {T : TwistedTheory O} (W : CollisionTransport T)
  (F : ReflectionEquivalence T)

def SegmentOrder (a b : RegularProfile m) (n : ℤ) (u : Arrow O.interpretation
      (ambientBoundary M m).forgetWeights) :=
  ReducedTransport W F (seg T.labels M a b) n u

private lemma val_add (a b : SmoothGraph) y : (a+b).val y = a y + b y := rfl

private lemma val_sub (a b : SmoothGraph) y : (a-b).val y = a y - b y := rfl

variable {W F} in
lemma SegmentOrder.trans {a b c : RegularProfile m} {n n' : ℤ}
    {u u' : Arrow O.interpretation (ambientBoundary M m).forgetWeights}
    (h : SegmentOrder W F a b n u) (h' : SegmentOrder W F b c n' u') :
    SegmentOrder W F a c (n'+n) (u'*u) := by
  let tri (x : I.prod I) : CrossingBounds.Profile :=
    let p := a.val.segment b.val (Topology.Prism.left x)
    let q := b.val.segment c.val (Topology.Prism.right x)
    ⟨p.position-b.val.position+q.position, p.tilt-b.val.tilt+q.tilt⟩
  have l := (SmoothProfiles.segment a.val b.val).reindex (Topology.Prism.fst I I)
  have r := (SmoothProfiles.segment b.val c.val).reindex (Topology.Prism.snd I I)
  have pp : SmoothProfiles tri :=
    ⟨(l.position.sub (.const _)).add r.position, (l.tilt.sub (.const _)).add r.tilt⟩
  have lp (s t : I) : Topology.Prism.left (Topology.Prism.pair s t) = s := rfl
  have rp (s t : I) : Topology.Prism.right (Topology.Prism.pair s t) = t := rfl
  have fst (t) : tri (Topology.Prism.pair t 0) = a.val.segment b.val t := by
    simp only [tri, lp, rp, Profile.segment_zero]
    apply Profile.ext <;> intro y <;> rw [val_add, val_sub, sub_add_cancel]
  have snd (t) : tri (Topology.Prism.pair 1 t) = b.val.segment c.val t := by
    simp only [tri, lp, rp, Profile.segment_one]
    apply Profile.ext <;> intro y <;> rw [val_add, val_sub, sub_self, zero_add]
  have diag (t) : tri (Topology.Prism.pair t t) = a.val.segment c.val t := by
    apply Profile.ext <;> intro y
    all_goals
      simp only [tri, lp, rp, Profile.segment, Profile.blend,
        val_add, val_sub, SmoothGraph.blend_val]
      ring
  have pp' : TermPlot (fun t => looseTerm T.labels M (linkWithLoop M m (tri t))) :=
    TermPlot.ofColoredTangle _ (.const _) (pp.low M m) (fun _ => False.elim)
  apply ReducedTransport.triangle _ h h' pp' <;> intro t <;> rw [seg_at]
  · rw [fst]
  · rw [snd]
  · rw [diag]

section reverse
open _root_.CategoryTheory

private lemma pull_gently {P Q : Topology.Prism} {p q : P} {p' q' : Q}
    {s : WeightedTangle.Site M.torus.cylinder} {n : ℤ} {u : Arrow O.interpretation s.forgetWeights}
    (x : ClosedPath T.labels False (fun _ => s) p q)
    {y : ClosedPath T.labels False (fun _ => s) p' q'} (j : P ⟶ Q)
    (h : ReducedTransport W F y n u) (hp : j p = p') (hq : j q = q')
    (e : ∀ t, x.atP t = y.atP (j t)) :
    ReducedTransport W F x n u := by
  subst p' q'
  rw [show x = y.pull j from TermPath.ext (funext e)]
  exact (ReducedTransport.pull j y).mpr h

private def backward : I ⟶ I :=
  ⟨fun t => ⟨(1 : ℝ)-t.val, sub_nonneg.mpr t.prop.2, sub_le_self _ t.prop.1⟩,
    (Topology.AffinePlot.isPL_const I.cell 1).sub (Topology.AffinePlot.IsPlot.coord I.cell)⟩

variable {W F} in
lemma reverse {a b : RegularProfile m} {n} {u}
    (h : ReducedTransport W F (seg T.labels M a b).symm n u) :
    SegmentOrder W F b a n u := by
  apply pull_gently W F (seg T.labels M b a) backward h
    (Subtype.ext (sub_zero (1 : ℝ))) (Subtype.ext (sub_self (1 : ℝ)))
  intro t
  change _ = (seg T.labels M a b).atP _
  have e : a.val.segment b.val (backward t) = b.val.segment a.val t := by
    change a.val.blend b.val (1-(t.val : ℝ)) = _
    apply Profile.ext <;> simp only [Profile.segment, Profile.blend, SmoothGraph.blend_val] <;>
      intro y <;> ring
  rw [seg_at, seg_at, e]

end reverse

lemma both {a b : RegularProfile m}
    (x : ClosedPath T.labels True (fun _ => ambientBoundary M m) (0 : I) 1)
    (e : seg T.labels M a b = x.loosen) :
    let y := T.forgetfulLabels.termMap.closedPath x
    SegmentOrder W F a b 0 (O.transport.transportId y) ∧ SegmentOrder W F b a 0
      (O.transport.transportId y.symm) := by
  constructor
  · unfold SegmentOrder; rw [e]
    exact ReducedTransport.regular ..
  · apply SideBends.reverse
    rw [e]
    exact ReducedTransport.regular W F x.symm

section station

variable {i : Fin m}

def beginAt (s : Station M i) : RegularProfile m := ⟨s.start, s.start_regular⟩

def endAt (s : Station M i) : RegularProfile m := ⟨s.finish, s.finish_regular⟩

def throughSweep (X : Labels) (i : Fin m) :
    ClosedPath X False (fun _ => CrossingBounds.site i) (0 : I) 1 :=
  Crossing.sweep X (wt_ne i) Crossing.standardFraming (interpolate_smoothFamily
      (incomingResolution i) (outgoingResolution i))
    (by rw [interpolate_zero]; exact incomingResolution_ne i)
    (by rw [interpolate_one]; exact outgoingResolution_ne i)

omit [EvenSize m] in
lemma through_lo : (throughSweep X i).lo = ClosedTerm.of X (before i) :=
  ClosedTerm.ext (congrArg (fun t => (stop i t).profile) (interpolate_zero (incomingResolution i)
        (outgoingResolution i))) rfl

omit [EvenSize m] in
lemma through_hi : (throughSweep X i).hi = ClosedTerm.of X (after i) :=
  ClosedTerm.ext (congrArg (fun t => (stop i t).profile) (interpolate_one (incomingResolution i)
        (outgoingResolution i))) rfl

def poleOrder (i : Fin m) : ℤ := if oddIndex i then 1 else 0

omit [EvenSize m] in
lemma crossingDegree_eq_shift (i : Fin m) :
    crossingDegree i = Algebra.LaurentSeriesAtInfinity.degreeShift (poleOrder i) := by
  unfold crossingDegree poleOrder; split <;> rfl

omit [EvenSize m] in
lemma through_reducedTransport (g : CrossingPoleOrders T) (w : ReflectionScalar W F) (i : Fin m) :
    ∃ u, ReducedTransport W F (throughSweep T.labels i) (poleOrder i) u ∧
      AdmissibleCrossing O i u := by
  suffices H : ∃ u, ReducedTransport W F (throughSweep T.labels i) (poleOrder i) u ∧
      u.grade (Algebra.LaurentSeriesAtInfinity.degreeShift (poleOrder i)) ∧ u.val ≠ 0 by
    obtain ⟨u, h, d, z⟩ := H
    have k := h.clearsPole.reduced
    change u.Route (T.forgetfulLabels.closedTerm (throughSweep T.labels i).lo)
      (T.forgetfulLabels.closedTerm (throughSweep T.labels i).hi) at k
    rw [through_lo, through_hi, ForgetfulLabels.of, ForgetfulLabels.of] at k
    exact ⟨u, h, k, (crossingDegree_eq_shift i).symm ▸ d, z⟩
  unfold throughSweep poleOrder; split
  · rename_i e
    exact crossing.negative _ _ _ g w
      (by rw [interpolate_zero, incomingResolution, ite_eq_left e]; exact Crossing.plus_pos)
      (by rw [interpolate_one, outgoingResolution, ite_eq_left e]; exact Crossing.minus_neg)
  · rename_i e
    exact crossing.positive _ _ _ g w
      (by rw [interpolate_zero, incomingResolution, ite_eq_right e]; exact Crossing.minus_neg)
      (by rw [interpolate_one, outgoingResolution, ite_eq_right e]; exact Crossing.plus_pos)

private lemma forgetWeightsOperationPath {a : I → OneSlotMotion M i} (pp : RegularOpPlot a) :
    ForgetfulLabels.movingContext T.forgetfulLabels (StationMotions.air T.labels false pp) =
      StationMotions.air O.labels true pp :=
  TermPath.ext (funext fun t => ForgetfulLabels.pure T.forgetfulLabels (a t))

lemma stationSegmentOrder (s : Station M i) (g : CrossingPoleOrders T) (w : ReflectionScalar W F) :
    ∃ u, AdmissibleCrossing O i u ∧
      SegmentOrder W F (beginAt s) (endAt s) (poleOrder i) (s.pushCrossing true O.transport u) := by
  obtain ⟨u, h, k⟩ := through_reducedTransport W F g w i
  refine ⟨u, k, ?_⟩
  have e := h.fill (StationMotions.air T.labels false s.smoothFamily)
  rw [forgetWeightsOperationPath] at e
  have t :
      MovingContext.fill (StationMotions.air T.labels false s.smoothFamily).loosen
        (throughSweep T.labels i) =
      seg T.labels M (beginAt s) (endAt s) := by
    apply TermPath.ext; funext t
    have segT := seg_at T.labels M (beginAt s) (endAt s) t
    change _ = looseTerm T.labels M (linkWithLoop M m (s.start.segment s.finish t)) at segT
    rw [segT, ← s.clear t]
    exact Term.plug_ofColoredTangle (s.op t).toAdmissibleOp False.elim
      (fun _ => stop i (resolutionPath i t)) (fun _ => False.elim)
  rw [t] at e
  exact e

private lemma legSegmentOrder {a : I → OneSlotMotion M i} (pp : RegularOpPlot a)
    (y z : RegularProfile m) (x : RegularTangle (CrossingBounds.site i))
    (clear : ∀ t, ((a t).filled (fun _ => x)).toColoredTangle =
        linkWithLoop M m (y.val.segment z.val t)) :
    SegmentOrder W F y z 0 (O.transport.transportId ((StationMotions.air O.labels true pp).fill
      (TermPath.const _ _ (StationMotions.mark O.labels true x)))) := by
  have H := (SideBends.both W F (a := y) (b := z) ((StationMotions.air T.labels false pp).fill
    (TermPath.const _ _ (StationMotions.mark T.labels false x))) (by
      apply TermPath.ext; funext t
      rw [seg_at, ← clear]
      exact (Term.plug_ofColoredTangle (a t).toAdmissibleOp False.elim
        (fun _ => x.toColoredTangle) (fun _ => False.elim)).symm)).1
  have e :
      T.forgetfulLabels.termMap.closedPath (TermPath.const (0 : I) 1 (StationMotions.mark T.labels false x)) =
        TermPath.const _ _ (StationMotions.mark O.labels true x) :=
    TermPath.ext (funext fun _ => ForgetfulLabels.of T.forgetfulLabels x)
  rwa [← ForgetfulLabels.movingContext_fill, forgetWeightsOperationPath, e] at H

def nextProfile (i : Fin m) (p : RegularProfile m) : RegularProfile m := if seam i then lap p else p

lemma nextProfile_val (p : RegularProfile m) :
    (nextProfile i p).val = p.val.carry i := by
  unfold nextProfile Profile.carry; split <;> rfl

lemma bridgeSegmentOrder {s : Station M i} {r : Station M (successor i)}
    (b : Transition s r) :
    SegmentOrder W F (endAt s) (nextProfile i (beginAt r)) 0 (b.span true O.transport) := by
  let p : RegularProfile m := ⟨b.center, by
    rw [← linkWithLoop_disjointWeights_iff (M := M), ← b.clear]
    exact RegularTangle.disjointWeights _⟩
  exact (legSegmentOrder W F b.left_smoothFamily (endAt s) p (after i) b.clear_left).trans
    (legSegmentOrder W F b.right_smoothFamily p (nextProfile i (beginAt r)) (before (successor i))
      (fun t => by rw [nextProfile_val]; exact b.clear_right t))

end station

variable (t : CrossingCircuit M m)

private abbrev startRegularProfile := beginAt (t.station (first m))

private def rooted (X : Labels) :
    ClosedPath X True (fun _ => ambientBoundary M m) (0 : I) 1 :=
  TermPath.reg _ _ (.ofColoredTangle _ (.const _)
    ((SmoothProfiles.segment (regularProfile m).val (startRegularProfile t).val).low M m)
    (fun i _ => linkWithLoop_disjointWeights_iff.mpr (t.anchor i)))

private lemma anchors :
    ∃ x : ClosedPath O.labels True (fun _ => (ambientBoundary M m).forgetWeights) (0 : I) 1,
      x.lo = ClosedTerm.of O.labels (regularProfileZ M (regularProfile m)).forgetWeights ∧
      x.hi = startT O.labels t ∧
      SegmentOrder W F (regularProfile m) (startRegularProfile t) 0 (O.transport.transportId x) ∧
      SegmentOrder W F (lap (startRegularProfile t)) (lap (regularProfile m)) 0
        (O.transport.transportId x.symm) := by
  have a := seg_lo T.labels M (regularProfile m) (startRegularProfile t)
  have b := seg_hi T.labels M (regularProfile m) (startRegularProfile t)
  have h :=
    SideBends.both W F (a := regularProfile m) (b := startRegularProfile t) (rooted t T.labels) rfl
  refine ⟨_, ?_, ?_, h.1, by unfold SegmentOrder; rw [seg_lap]; exact h.2⟩
  · exact (congrArg T.forgetfulLabels.closedTerm a).trans (ForgetfulLabels.of ..)
  · unfold startT; rw [Station.source_eq]
    exact ((congrArg T.forgetfulLabels.closedTerm b).trans (ForgetfulLabels.of ..)).trans
      (StationMotions.eq O.labels true (t.station (first m)).clear_start.symm)

private def toRegularProfile (n : ℕ) : RegularProfile m :=
  if h : n < m then beginAt (t.station ⟨n, h⟩) else lap (startRegularProfile t)

private lemma toRegularProfile_val (i : Fin m) :
    toRegularProfile t i.val = beginAt (t.station i) :=
  dite_eq_left i.isLt

private lemma toRegularProfile_next (i : Fin m) :
    toRegularProfile t (i.val + 1) = nextProfile i (beginAt (t.station (successor i))) := by
  unfold toRegularProfile nextProfile seam
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    have e : successor i = ⟨i.val+1, h⟩ :=
      Fin.ext ((val_successorIndex i).trans (ite_eq_right h.ne))
    rw [ite_eq_right h.ne, e]
  · have h : i.val+1=m := by omega
    have e : successor i = first m := Fin.ext ((val_successorIndex i).trans (ite_eq_left h))
    rw [ite_eq_left h, e]

private lemma nextProfile_segmentOrder
    (i : Fin m) (v : Arrow O.interpretation (ambientBoundary M m).forgetWeights)
      (u : Arrow O.interpretation (CrossingBounds.site i).forgetWeights)
    (h : SegmentOrder W F (regularProfile m) (toRegularProfile t i.val) ((i.val/2 : ℕ) : ℤ) v)
    (k : SegmentOrder W F (beginAt (t.station i)) (endAt (t.station i)) (poleOrder i)
      ((t.station i).pushCrossing true O.transport u)) :
    SegmentOrder W F (regularProfile m) (toRegularProfile t (i.val+1)) (((i.val+1)/2 : ℕ) : ℤ)
      ((t.transition i).span true O.transport * (t.station i).pushCrossing true O.transport u *
          v) := by
  rw [toRegularProfile_val] at h
  have eq : (((i.val+1)/2 : ℕ) : ℤ) = 0 + poleOrder i + ((i.val/2 : ℕ) : ℤ) := by
    simp only [poleOrder, oddIndex, decide_eq_true_eq]
    split <;> omega
  rw [toRegularProfile_next, eq]
  exact h.trans (k.trans (bridgeSegmentOrder W F (t.transition i)))

private def loop (u : ∀ i : Fin m, Arrow O.interpretation (CrossingBounds.site i).forgetWeights)
    (α : Arrow O.interpretation (ambientBoundary M m).forgetWeights) : ℕ → Arrow O.interpretation
      (ambientBoundary M m).forgetWeights
  | 0 => α
  | n+1 => if h : n < m then
      (t.transition ⟨n, h⟩).span true O.transport * (t.station ⟨n, h⟩).pushCrossing true O.transport (u ⟨n, h⟩)
      * loop u α n
    else α

abbrev circuit (X : Labels) (M : AnnularWords.Models) (m : ℕ) [EvenSize m] :=
  seg X M (regularProfile m) (lap (regularProfile m))

abbrev initialPair (M : AnnularWords.Models) (m : ℕ) [EvenSize m] :=
  regularProfileZ M (regularProfile m)

lemma circuit_lo :
    (circuit X M m).lo = ClosedTerm.of X (initialPair M m) :=
  seg_lo ..

lemma circuit_hi :
    (circuit X M m).hi = ClosedTerm.of X (initialPair M m) := by
  rw [circuit, seg_hi, lap_Z]

theorem circuit_reducedTransport (g : CrossingPoleOrders T) (w : ReflectionScalar W F) :
    ∃ f : Arrow O.interpretation (ambientBoundary M m).forgetWeights,
      ReducedTransport W F (circuit T.labels M m) ((m/2 : ℕ) : ℤ) f ∧
      Nonempty (ReducedEvaluation O t (ClosedTerm.of O.labels (initialPair M m).forgetWeights)
          f) := by
  obtain ⟨x, lo, hi, hα, hω⟩ := anchors W F t
  choose u allowed k using (fun i => stationSegmentOrder W F (t.station i) g w)
  have h (n : ℕ) (hn : n ≤ m) :
      SegmentOrder W F (regularProfile m) (toRegularProfile t n) ((n/2 : ℕ) : ℤ) (loop t u (O.transport.transportId x) n) := by
    induction n with
    | zero =>
      rw [loop, toRegularProfile, dite_eq_left EvenSize.pos]
      exact hα
    | succ n ih =>
      have hn' : n < m := hn
      rw [loop, dite_eq_left hn']
      exact nextProfile_segmentOrder W F t ⟨n, hn'⟩ _ _ (ih hn'.le) (k _)
  have h' := h m le_rfl
  rw [toRegularProfile, dite_eq_right (lt_irrefl _)] at h'
  have last := h'.trans hω
  rw [zero_add] at last
  refine ⟨_, last, ⟨{
    enter := O.transport.transportId x
    exit := O.transport.transportId x.symm
    enter_route := ⟨lo, hi⟩
    exit_route := ⟨hi, lo⟩
    enter_degree := O.transport.grade_transportId x
    cancel := by rw [O.transport.transportId_cancel',hi]
    factors := u
    admissibleCrossing := allowed
    partialProduct := loop t u (O.transport.transportId x)
    zero := by rw [loop]
    succ := ?_
    finish := rfl }⟩⟩
  intro i; rw [loop, dite_eq_left i.isLt]

end SideBends
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
