import OAI.Geometry.ExoticSphere.Pages.DefiningFunctions
import OAI.Geometry.ExoticSphere.Sweep.ChartPullback
import OAI.Geometry.ExoticSphere.Sweep.LocalSweepLaws
import OAI.Geometry.ExoticSphere.Sweep.ReflectedDuals
import OAI.Geometry.Skein.GaugeShifts

/-!
Lift products of local readings for balanced words and extend the lifted series across gaps.
-/

/-! ## Descend balanced sweep products -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep
open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory FramedLink
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing Skein.SweepTrace
  Sweep
open Manifold.Surface (smoothCircle)

variable {M N : Manifold.Collars.CollaredPiece 2} {U V : Manifold.Collars.OrientedManifold 2}

/-- Charge group used to test for ballast. -/
abbrev StripCohomology (U : Manifold.Collars.OrientedManifold 2) :=
  Topology.HermitianLine.Hc U.cylinder.inside.X 2

def BalancedLifts : Prop :=
  ∀ {U : Manifold.Collars.OrientedManifold 2} {x : U.X} (l : List (FramedLink.PathClass x x)),
    (∀ m : FramedLink.PathClass x x → StripCohomology U, (∀ g h, m (g.trans h) = m g + m h) →
        (l.map m).sum = 0) →
    LiftsLoops U (l.map fun g => ⟨x, g⟩)

variable {I : Type} [DecidableEq I]

private def keys (w : SignedWord I) : List I := w.map Prod.fst

private def used (l : List (SignedWord I)) := (l.flatMap keys).toFinset

private lemma key_mem {l : List (SignedWord I)} {w : SignedWord I} {i : I} (hw : w ∈ l)
    (hi : i ∈ keys w) :
    i ∈ used l :=
  List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, hw, hi⟩)

lemma BalancedLifts.word (B : BalancedLifts) {x : U.X} (g : I → FramedLink.PathClass x x)
    (l : List (SignedWord I)) (h : ∀ i, (l.map fun w => exponent w i).sum = 0) :
    LiftsLoops U (l.map fun w => ⟨x, evaluate g w⟩) := by
  suffices LiftsLoops U ((l.map (evaluate g)).map fun z => ⟨x, z⟩) from
    by simpa [Function.comp_def] using this
  apply B
  intro m hm
  have hz : m (.refl x) = 0 := by
    simpa using (hm (.refl x) (.refl x)).symm
  have hs (f : FramedLink.PathClass x x) : m f.symm = -m f := by
    rw [eq_neg_iff_add_eq_zero, ← hm, Path.Homotopic.Quotient.symm_trans, hz]
  let s := used l
  have cost (w : SignedWord I) (hw : ∀ i ∈ keys w, i ∈ s) :
      m (evaluate g w) = ∑ i ∈ s, exponent w i • m (g i) := by
    induction w with
    | nil => simp [evaluate,exponent,hz]
    | cons a w ih =>
      rcases a with ⟨i, t⟩
      have hi := hw i (by simp [keys])
      rw [evaluate, hm, ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))]
      cases t <;> simp [exponent, add_smul, Finset.sum_add_distrib, ite_smul, hi, hs]
  have sumcost (u : List (SignedWord I)) (hu : u ⊆ l) :
      ((u.map (evaluate g)).map m).sum =
        ∑ i ∈ s, (u.map fun w => exponent w i).sum • m (g i) := by
    induction u with
    | nil => simp
    | cons w u ih =>
      simp only [List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib]
      rw [cost w (fun i => key_mem (hu (List.mem_cons_self ..))),
        ih (fun _ t => hu (List.mem_cons_of_mem _ t))]
  simp only [sumcost l (fun _ => id), h, zero_smul, Finset.sum_const_zero]

omit [DecidableEq I] in
private lemma relatedLoops_word {p : Manifold.Collars.OrientedEmbedding V U} {x : V.X} {y : U.X}
    {r : FramedLink.PathClass (p.f x) y}
    {f : I → FramedLink.PathClass x x} {g : I → FramedLink.PathClass y y}
    (w : SignedWord I) (h : ∀ i ∈ keys w, RelatedLoops p r (f i) (g i)) :
    RelatedLoops p r (evaluate f w) (evaluate g w) := by
  induction w with
  | nil => exact .refl
  | cons a w ih =>
    rcases a with ⟨i, t⟩
    have hi := h i (by simp [keys])
    have k := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    cases t
    · exact hi.symm.trans k
    · exact hi.trans k

namespace LiftsProducts
variable {P : TangleCategories} {F : LocalSeries P} {L : PhaseLift P}
variable {s : PhasedSite .lifted} (a : PhasedTangle s) {i : Interval}

lemma local_lift (q : LiftsProducts L F) (u : Nonempty U.X)
    (c : AnnularChart U s.piece) (h : c.CollaredGap a.tangle.w i)
    (l : List (BasedLoopClass U.X × ℤ)) (b : LiftsLoops U (l.map Prod.fst)) :
    (l.map fun r => (F.reading a.tangle).read c ⟨_, h.short, h.blank⟩ r.1 r.2).prod ∈
      ((L.drop s).onEnd a).range := by
  apply unmix_list (fun r => (F.reading a.tangle).read c ⟨_, h.short, h.blank⟩ r.1) Prod.snd l
    ((L.drop s).onEnd a).range.toSubmodule
  rintro w rfl hw k
  let f := fun t : (BasedLoopClass U.X × ℤ) × ℝ => (t.1.1, t.2)
  have t := q a u c h (w.map f) (by
      intro _ h'
      rcases List.mem_map.mp h' with ⟨x, hx, rfl⟩
      exact zero_lt_one.trans (hw x hx))
    (by rw [List.map_map] at b ⊢; exact b)
  rw [List.map_map] at t
  exact (Algebra.LaurentSeriesAtInfinity.mem_range_mapAlg ..).mp t k

lemma extend_lift (q : LiftsProducts L F) (W : GapExistence) (B : BalancedLifts)
    (c : AnnularChart U s.piece) {x : U.X} (g : I → FramedLink.PathClass x x)
    (l : List (SignedWord I × ℤ)) (bal : ∀ i, (l.map fun r => exponent r.1 i).sum = 0) :
    (l.map fun r => F.extend W a.tangle c ⟨x, evaluate g r.1⟩ r.2).prod ∈
      ((L.drop s).onEnd a).range := by
  let k := used (l.map Prod.fst)
  obtain ⟨V, p, i, h, y, r, f, H⟩ := W.based c (fun j : k => g j) (regularFrameAt_tangle a.tangle)
  let u := fun j => if hj : j ∈ k then f ⟨j, hj⟩ else .refl y
  let d := fun v : SignedWord I × ℤ => ((⟨y, evaluate u v.1⟩ : BasedLoopClass V.X), v.2)
  have b : LiftsLoops V ((l.map d).map Prod.fst) := by
    have := B.word u (l.map Prod.fst) (fun i => by rw [List.map_map]; exact bal i)
    rw [List.map_map] at this ⊢
    exact this
  let read := (F.reading a.tangle).read (c.pre p) ⟨_, h.short, h.blank⟩
  have eq : (l.map fun v => F.extend W a.tangle c ⟨x, evaluate g v.1⟩ v.2) =
      ((l.map d).map fun z => read z.1 z.2) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    have t : RelatedLoops p r (evaluate u v.1) (evaluate g v.1) :=
      relatedLoops_word _ fun j hj => by
      have z : j ∈ k := key_mem (List.mem_map_of_mem hv) hj
      dsimp only [u]
      rw [dite_eq_left z]
      exact H ⟨_, z⟩
    rw [F.relatedLoops W a.tangle ⟨_, h.short, h.blank⟩ t]
    rfl
  rw [eq]
  exact local_lift a q ⟨y⟩ _ h _ b

theorem carries (q : LiftsProducts L F) (W : GapExistence) (B : BalancedLifts) :
    LiftsBalancedProducts L (F.bareSweep W) := by
  intro s U c a x I _ g l bal
  exact extend_lift a q W B (OrientationTransfer.annularChart c) g l bal

end LiftsProducts
end Sweep

end

end OAI.Geometry.ExoticSphere

/-! ## Balanced words have ballast -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep
open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory FramedLink
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing Skein.SweepTrace
  Sweep
open Manifold.Surface (smoothCircle)

variable {M N : Manifold.Collars.CollaredPiece 2} {U V : Manifold.Collars.OrientedManifold 2}

lemma framedSupportRegular {w : Frame M.inside.toOpenManifold}
    (h : CompactFraming M.inside.toOpenManifold w)
    (e : cohomologyClass _ w = 0) :
    ∃ x : PhasedTangle (nil .lifted M), x.tangle.w = w :=
  let ⟨_, a, b⟩ := h.pic.eq_zero.mp e
  ⟨Pages.PlanarCurves.phasedTangle (Pages.PlanarCurves.tangleOfFrame M h.frameRegularity h.compact)
      a b, rfl⟩

lemma balancedLifts (t : LinkClassification) : BalancedLifts := by
  intro U x l h w tale
  apply framedSupportRegular tale.tidy
  rw [t.charge_eq_sum tale, List.map_map, List.map_map]
  apply h
  let r : C(U.X, U.cylinder.inside.X) :=
    ⟨fun y => (y, 0), continuous_id.prodMk continuous_const⟩
  intro g h
  change t.loopClass ⟨_, (g.trans h).map r⟩ = _
  rw [Conjugate.map_trans]
  exact t.loopClass_add ..

end Sweep

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

open Skein.WeightedTangle.EnhancedComparison

variable {s : Background .lifted M} {a : DecoratedTangle s} {n : Background .lifted N}
  {b : DecoratedTangle n}
  {A : OrdinaryTheory} {T : TwistedTheory A} {W : CollisionTransport T}
  {G : BareTheory} {E : DenseEmbedding G A} {H : LaurentExpansion E T} {d : ForgetfulTheory G}
  {J : LiftCompatibility d H}

def FullyFaithfulOfLowVanishing (d : ForgetfulTheory G) :=
  ∀ {M : Manifold.Collars.CollaredPiece 2}, LowCohomologyVanishes M → ∀ s : Background .lifted M,
    d.FF s

def Liftable (J : LiftCompatibility d H) (z : ClosedTerm T.labels True (vacuumStrip U))
    (m : LiftData T U.cylinder) :=
  AdmissibleLift J (liftedVacuum U.cylinder) m ∧ m.phrase = markedWire z

variable {z : ClosedTerm T.labels True (vacuumStrip U)} {u : LiftData T U.cylinder}

variable {l : Sweep.Slots U M}

lemma AdmissibleInterval.chartPullback (h : AdmissibleInterval l (freeSupport a.forget) i) :
    ChartPullback a (liftedVacuum U.cylinder) (l.slot i) where
  wide := cylinder_hasInterior U
  frame := by
    rw [liftedVacuum_wire]; funext x
    have e : frame a.forget ((l.slot i).f x) = 0 := h.support.2 ⟨_, rfl⟩
    unfold pullFrame
    rw [e]; rfl

lemma pure_portless (l : Sweep.Slots U M) (a : DecoratedTangle s) : Portless (profile a) :=
  ⟨(l.window 1).wide_target, rfl⟩

lemma Leg.pure_separated (l : Sweep.Slots U M) (i j : Interval) (T : TwistedTheory A)
    (a : DecoratedTangle s) :
    Separated (fullSupport (pureTerm T a)) (totalSupportSupport l (freeSupport a.forget) i j) := by
  refine Separated.mono ?_ le_rfl inf_le_left
  rw [pureTerm, blackTerm_fullSupport]
  exact ⟨empty_disjoint _, by simp, disjoint_left.mpr fun _ h e => h e⟩

def stripMotion (L : Leg l (freeSupport a.forget) i j)
    (hz : AdmissibleSweepTerm l (freeSupport a.forget) False z) :=
  L.path (pure_portless l a) hz (pureTerm T a) (Leg.pure_separated ..)

lemma stripMotion_markedWire (L : Leg l (freeSupport a.forget) i j)
    (hz : AdmissibleSweepTerm l (freeSupport a.forget) False z)
    (r) :
    markedWire ((stripMotion L hz).atP r) =
      markedWire (pureTerm T a) + (markedWire z).push (l.slot (i.move j r)) :=
  L.path_markedWire ..

lemma Liftable.run (W : CollisionTransport T) (g : Liftable J z u)
    (ff : d.FF s) (L : Leg l (freeSupport a.forget) i j)
    (hz : AdmissibleSweepTerm l (freeSupport a.forget) False z) :
    AdmissibleLiftPath J a (u.push (l.slot i)) (u.push (l.slot j))
      (W.transportId (stripMotion L hz)) := by
  refine (L.lo.chartPullback.admissibleLift g.1).link ff (L.hi.chartPullback.admissibleLift g.1) ?_
    ?_
  · rw [Transport.src_transportId, markedWire_lo, stripMotion_markedWire, Interval.move_zero, ← g.2]; rfl
  · rw [Transport.tgt_transportId, markedWire_hi, stripMotion_markedWire, Interval.move_one, ← g.2]; rfl

/-- Long slab cut. -/
structure LiftedGap (c : AnnularChart U M) (a : DecoratedTangle s) (k : Interval) where
  chamber : Manifold.Collars.CollaredPiece 2
  lowCohomologyVanishes : LowCohomologyVanishes chamber
  site : Background .lifted chamber
  base : DecoratedTangle site
  embedding : Skein.WeightedTangle.Placement chamber M
  chartPullback : ChartPullback a base embedding
  slots : Sweep.Slots U chamber
  region (i : Interval) : slots.ok i ↔ i ≤ k
  slot (i : Interval) : i ≤ k → (slots.slot i).comp embedding = c.slot i
  bound : range embedding.f ⊆ range (c.slot k).f

variable {c : AnnularChart U M}

namespace LiftedGap

lemma exists_cut (h : c.CollaredStrip (frame a.forget) k) (s : k.Short) :
    Nonempty (LiftedGap c a k) := by
  obtain ⟨_, e, _, b, f, slim, sur, fe, seat⟩ := h
  exact ⟨{
    chamber := _
    lowCohomologyVanishes := slim
    site := _
    base := addBackgroundDecoratedTangle b
    embedding := f
    chartPullback := ⟨⟨e.f (cylinder_hasInterior U).some⟩, seat⟩
    slots := (Sweep.base U k).post e
    region := fun _ => Iff.rfl
    slot := fun i l => by
      change ((Sweep.base U k).slot i).comp (e.comp f) = _
      rw [fe]
      exact (c.slots.sub s l).symm
    bound := by
      rw [← fe]
      rintro _ ⟨x, rfl⟩; obtain ⟨_, rfl⟩ := sur x; exact ⟨_, rfl⟩
  }⟩

variable (P : LiftedGap c a k)

omit [Nonempty U.X] in
lemma blank (x) (e : frame a.forget (P.embedding.f x) = 0) :
    frame P.base.forget x = 0 := by
  rw [← P.chartPullback.frame]
  unfold pullFrame
  rw [e]; rfl

omit [Nonempty U.X] in
lemma slot_blank {i} (l : i ≤ k) {x} (e : frame a.forget ((c.slot i).f x) = 0) :
    frame P.base.forget ((P.slots.slot i).f x) = 0 :=
  P.blank _ (by rw [← P.slot i l] at e; exact e)

lemma admissibleInterval (h : AdmissibleInterval c.slots (freeSupport a.forget) i) (l : i ≤ k) :
    AdmissibleInterval P.slots (freeSupport P.base.forget) i := by
  refine ⟨(P.region i).mpr l, subset_univ _, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact P.slot_blank l (h.support.2 ⟨x, rfl⟩)

lemma admissibleSweepTerm (s : k.Short) (hz : AdmissibleSweepTerm c.slots
      (freeSupport a.forget) False z) :
    AdmissibleSweepTerm P.slots (freeSupport P.base.forget) False z := by
  intro i g
  have l := (P.region i).mp g
  refine ⟨subset_univ _, ?_⟩
  rintro _ ⟨x, m, rfl⟩
  exact P.slot_blank l ((hz i (s.mono l)).2 ⟨x, m, rfl⟩)

end LiftedGap

abbrev liftedRegion (T : TwistedTheory A) (c : AnnularChart U M) (a : DecoratedTangle s) :=
  bareRegion T c a.forget

abbrev displacement (c : AnnularChart U M) (t : OrderedTriple) (u v : LiftData T U.cylinder)
    (i : Interval) :=
  u.push (c.slot i) + v.push (c.slot t.m)

abbrev OrderedTriple.sweepSpan (t : OrderedTriple) := t.l ⊔ t.r.dn

lemma walk_lit (W : CollisionTransport T)
    (p : LiftedGap c a t.sweepSpan)
    (ff : d.FF p.site)
    (h : (liftedRegion T c a).admissibleInterval t.hull)
    (hz : (liftedRegion T c a).Allows False z)
    {y : ClosedTerm T.labels True (vacuumStrip U)} {v}
    (g : Liftable J z u) (w : Liftable J y v) :
    AdmissibleLiftPath J a (displacement c t u v t.l) (displacement c t u v t.r)
      (W.transportId ((liftedRegion T c a).sweepPath h y hz)) := by
  have L : Leg p.slots (freeSupport p.base.forget) t.l t.r.dn :=
    ⟨p.admissibleInterval h.long.lo le_sup_left, p.admissibleInterval h.long.hi le_sup_right,
      (p.region _).mpr le_rfl⟩
  have lift := p.admissibleSweepTerm h.long.short hz
  obtain ⟨m, em, pm, go⟩ := p.chartPullback.through_pair (h.mono t.mh).chartPullback
    ((c.separated (t.long h.short)).low.mono p.bound (show range (c.slot t.m).f ⊆ _ from le_rfl))
    (g.run W ff L lift) w.1

  rw [LiftData.push_push, LiftData.push_push, p.slot _ le_sup_left, p.slot _ le_sup_right,
    c.dn, ← W.transportId_fill] at go
  suffices MovingContext.fill (TermPath.const _ _ m) (stripMotion L lift) =
      (liftedRegion T c a).sweepPath h y hz by rwa [this] at go
  refine TermPath.ext (funext fun r => markedWire_ext ?_)
  rw [SweepRegion.sweepPath_markedWire, Window.markedWire_up]
  change markedWire (Context.fill _ _) = _
  rw [markedWire_fill, stripMotion_markedWire]
  change markedWire m + _ = _
  rw [MarkedWire.push_add, ← add_assoc]
  change markedWire m + ((markedWire (pureTerm T p.base)).push (m.placements ())) +
    (((markedWire z).push _).push (m.placements ())) = _
  rw [← markedWire_fill, pm, w.2, em, MarkedWire.push_push, p.slot _
    (Interval.move_le le_sup_left le_sup_right r)]
  rfl

omit [Nonempty U.X] in
lemma Liftable.path {y : ClosedTerm T.labels True (vacuumStrip U)} {v : LiftData T U.cylinder}
    (g : Liftable J z u) (w : Liftable J y v)
    (ff : d.FF (liftedVacuumSite U.cylinder)) {f : Arrow T.laurent (vacuumStrip U)}
      (h : f.Route z y) :
    AdmissibleLiftPath J (liftedVacuum U.cylinder) u v f :=
  g.1.link ff w.1
    (by rw [h.1, liftedVacuum_pure, markedWire_empty, zero_add, g.2])
    (by rw [h.2, liftedVacuum_pure, markedWire_empty, zero_add, w.2])

lemma chartPullback_vacuum (f : Window M N) :
    ChartPullback (liftedVacuum N) (liftedVacuum M) f.e where
  wide := f.wide
  frame := by rw [liftedVacuum_wire,liftedVacuum_wire]; rfl

lemma liftable_empty (J : LiftCompatibility d H) (U : Manifold.Collars.OrientedManifold 2)
    [Nonempty U.X] :
    Liftable J (empty T.labels True U.cylinder) 0 :=
  ⟨admissibleLift_zero .., (markedWire_empty ..).symm⟩

omit [Nonempty U.X] in
lemma Liftable.windowPair {y : ClosedTerm T.labels True (vacuumStrip U)} {v : LiftData T U.cylinder}
    (g : Liftable J z u) (w : Liftable J y v) (A : WindowPair U.cylinder U.cylinder U.cylinder) :
    Liftable J (A.pair z y) (u.push A.l.e + v.push A.r.e) := by
  refine ⟨(chartPullback_vacuum A.l).admissibleLift_pair (chartPullback_vacuum A.r) A.separated.low
      g.1 w.1, ?_⟩
  rw [WindowPair.markedWire_pair, Window.markedWire_up, Window.markedWire_up, ← g.2, ← w.2]; rfl

lemma admissibleShift (h : (liftedRegion T c a).admissibleInterval i)
    {u v} {f} (g : AdmissibleLiftPath J (liftedVacuum U.cylinder) u v f) :
    AdmissibleLiftPath J a (u.push (c.slot i)) (v.push (c.slot i))
      ((T.action true).applyContext ((liftedRegion T c a).backgroundSlot h).slot f) :=
  h.chartPullback.through _ ((c.slots.window i).port_e ..)
    (((liftedRegion T c a).backgroundSlot h).add_empty) g

lemma liftData_slot (c : AnnularChart U M) (s : k.Short) (l : i ≤ k)
    (m : LiftData T U.cylinder) :
    (m.push (inside U k i).e).push (c.slot k) = m.push (c.slot i) := by
  rw [LiftData.push_push]
  exact congrArg _ (c.slots.sub s l).symm

lemma dualPair_lit (W : CollisionTransport T) (p : LiftedGap c a t.sweepSpan)
    (ff : d.FF p.site) (top : d.FF (liftedVacuumSite U.cylinder))
    (h : (liftedRegion T c a).admissibleInterval t.hull)
    (hz : (liftedRegion T c a).Allows False z)
    (S : DualPair T.laurent t z) {v}
    (g : Liftable J z u) (w : Liftable J S.spectator v) :
    AdmissibleLiftPath J a 0 0 (S.traceStroke W.toTransport (liftedRegion T c a) h hz) := by
  have h₁ := h.mono t.first_le
  have h₂ := h.mono t.last_le
  have start :=
    admissibleShift h₁ ((liftable_empty J U).path (g.windowPair w (t.birth U)) top S.birth)
  have end_ :=
    admissibleShift h₂ ((w.windowPair g (t.death U)).path (liftable_empty J U) top S.death)
  rw [LiftData.push_zero, LiftData.push_add] at start end_
  erw [liftData_slot _ h₁.short t.left_le_first, liftData_slot _ h₁.short
      t.middle_le_first] at start
  erw [liftData_slot _ h₂.short t.middle_le_last, liftData_slot _ h₂.short t.right_le_last,
      add_comm] at end_
  exact (end_.mul (walk_lit W p ff h hz g w)).mul start

lemma LiftedGap.has (g : c.CollaredGap (frame a.forget) i) (l : t.hull.Inset i) :
    Nonempty (LiftedGap c a t.sweepSpan) := by
  have s := g.short.mono l.le
  have e := (t.lr.pair s t.lh t.rh).dn.1
  have v : t.r.dn.lo + 1 = t.r.lo :=
    (t.r.dn.up_f (-1)).symm.trans (by rw [Interval.up_dn]; rfl)
  have k := t.long_short s
  refine exists_cut (g.long _ k ?_ ?_) k
  · rw [OrderedTriple.sweepSpan, sup_comm, e.lo, v, i.openBall_real]
    have a := l.mono t.rh
    exact ⟨a.1, t.r.lo_lt_hi.trans a.2⟩
  · rw [OrderedTriple.sweepSpan, sup_comm, e.hi, i.openBall_real]
    have a := l.mono t.lh
    exact ⟨a.1.trans t.l.lo_lt_hi, a.2⟩

lemma traceExpansion (box : IntegralDuals T)
    (g : c.CollaredGap (frame a.forget) i) (l : t.hull.Inset i)
    (ff : FullyFaithfulOfLowVanishing d)
    (hz : (liftedRegion T c a).Allows False z)
    {S : DualPair T.laurent t z} (r : S.SnakeIdentity W.toTransport) {v}
    (shines : Liftable J z u) (spectator : Liftable J S.spectator v)
    (n) :
    (termSeries H W c a.forget z n).val ∈ range (d.map (a := a) (b := a)) := by
  obtain ⟨p⟩ := LiftedGap.has g l
  have h := black_canEnlarge T.labels c a.forget g.short g.blank l
  have read := (box.traceExists W ⟨_, g.short, g.blank⟩).traceStroke hz h r
  have lit :=
    dualPair_lit W p (ff p.lowCohomologyVanishes _) (ff g.lowCohomologyVanishes _)
      h.admissibleInterval hz S shines spectator
  erw [read] at lit
  exact AdmissibleLiftPath.read (f := (termTrace W c a.forget z).val) lit n

end Sweep

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

open Skein.WeightedTangle.EnhancedComparison

variable {s : Background .lifted M} {a : DecoratedTangle s}
  {A : OrdinaryTheory} {T : TwistedTheory A} {W : CollisionTransport T}
  {G : BareTheory} {E : DenseEmbedding G A} {H : LaurentExpansion E T} {δ : ForgetfulTheory G}
  (J : LiftCompatibility δ H)

lemma liftReflected (a : DecoratedTangle (liftedVacuumSite U.cylinder))
    {b : DecoratedTangle (emptyBoundary U.cylinder)}
    (m : b.field = gaugePull (Inner U.cylinder) (Skein.Cylinder.flipBand U) 1 a.forget.field) :
    ∃ y : DecoratedTangle (liftedVacuumSite U.cylinder), y.forget = b := by
  have seat :
      ChartPullback (liftedVacuum U.cylinder) (liftedVacuum U.cylinder).opposite
        (Skein.Cylinder.flipPlacement U) := by
    refine ⟨cylinder_hasInterior U, ?_⟩
    rw [liftedVacuum_wire]
    exact (liftedVacuum_wire U.cylinder).symm
  obtain ⟨F, e, _⟩ := seat.unaryDiagram.op
  let y := F.insert (fun _ => a.opposite)
  have through :
      pullFrame (Inner U.cylinder) (Skein.Cylinder.flipBand U) (frame y.forget) = frame a.forget := by
    have i := congrArg Field.frame (F.pull_insert (fun _ => a.opposite) ())
    rw [e] at i
    exact i
  refine ⟨y, DecoratedTangle.unphased_ext (tangle_ext ?_)⟩
  have loop (w : Frame (Inner U.cylinder)) :
      pullFrame (Inner U.cylinder) (Skein.Cylinder.flipBand U) (pullFrame (Inner U.cylinder) (Skein.Cylinder.flipBand U) w) = w := by
    funext x
    erw [(Skein.Cylinder.flipBand_here _).smoothAt.pullFrame_comp (Skein.Cylinder.flipBand_here _).smoothAt w,
      Skein.Cylinder.flipBand_involutive.comp_self, pullFrame_id]

  exact (loop (frame y.forget)).symm.trans (by rw [through]; exact (congrArg Field.frame m).symm)

variable {c : AnnularChart U M} {z : ClosedTerm T.labels True (vacuumStrip U)}

omit [Nonempty U.X] in
lemma exists_liftable_of_iso (ff : δ.FF (liftedVacuumSite U.cylinder))
    (x : DecoratedTangle (liftedVacuumSite U.cylinder))
    (l : (A.interpretation.category (vacuumStrip U)).Isomorphic (A.interpretation.eval
          (T.forgetfulLabels.closedTerm z))
      (A.interpretation.eval (blackTerm A.labels x.forget))) :
    ∃ u, Liftable J z u := by
  let t : Lift T (liftedVacuumSite U.cylinder) := ⟨x, z⟩
  obtain ⟨i⟩ := l
  have fit : t.ReducesToTangle :=
    ⟨0, ⟨⟨i.val, i.inv, i.degree, by rw [neg_zero]; exact i.inv_degree, i.inverse_laws⟩⟩⟩
  exact ⟨_, ⟨_, liftDifference_liftedVacuum _, J.seed t ff fit⟩, rfl⟩

include J in
lemma trace_displacement (o : HasDualsWithReflections T)
    (g : c.CollaredGap (frame a.forget) i)
    (ff : FullyFaithfulOfLowVanishing δ)
    (hz : (liftedRegion T c a).Allows False z)
    (x : DecoratedTangle (liftedVacuumSite U.cylinder))
    (v : T.forgetfulLabels.closedTerm z = blackTerm A.labels x.forget) (n) :
    (termSeries H W c a.forget z n).val ∈ range (δ.map (a := a) (b := a)) := by
  obtain ⟨j, l⟩ := i.inset
  obtain ⟨t, rfl⟩ := OrderedTriple.onto j
  obtain ⟨s, r, mirrored⟩ := o U t z
  obtain ⟨y, m, like⟩ := mirrored x.forget v
  obtain ⟨b, rfl⟩ := liftReflected x m
  obtain ⟨_, spec⟩ := exists_liftable_of_iso J (ff g.lowCohomologyVanishes _) b like
  obtain ⟨_, self⟩ := exists_liftable_of_iso (z := z) J (ff g.lowCohomologyVanishes _) x (by rw [v]; exact .refl _ _)
  exact traceExpansion (fun _ _ => o.hasDuals _) g l ff hz (DualPair.localize_snakeIdentity W r)
    self spec n

open FramedLink (BasedLoopClass)

lemma forgetWeights_stack (C : OrderedIntervals) (z y : ClosedTerm T.labels True (vacuumStrip U)) :
    T.forgetfulLabels.closedTerm (C.stack z y) =
      C.stack (T.forgetfulLabels.closedTerm z) (T.forgetfulLabels.closedTerm y) :=
  (Recoloring.forgetWeights.dualCompatibility T.reductionMap).pair ..

lemma forgetWeights_empty (T : TwistedTheory A) (U : Manifold.Collars.OrientedManifold 2)
    [Nonempty U.X] :
    T.forgetfulLabels.closedTerm (empty T.labels True U.cylinder) =
      empty A.labels True U.cylinder :=
  (Recoloring.forgetWeights.dualCompatibility (U := U) T.reductionMap).empty'

omit [Nonempty U.X] in
lemma forgetWeights_coloredLink {r : ℝ} {w} (h : ColoredLink z r w) :
    ColoredLink (T.forgetfulLabels.closedTerm z) 0 w :=
  Recoloring.forgetWeights.coloredLink T.reductionMap (Recoloring.forgetWeights.vacuum_fixed _) h

variable {B : OrdinaryTheory} {S : TwistedTheory B} {V : CollisionTransport S}
    {D : CollisionRetraction W V}

def liftDataForSeries (H : LaurentExpansion E T) (W : CollisionTransport T)
    (a : DecoratedTangle s) (c : AnnularChart U M)
    (l : List (BasedLoopClass U.X × ℝ)) :=
  (l.map fun r => rescaleSeries r.2 (loopSeries H W c a.forget r.1)).prod

lemma LocalSweepLaws.product_formula (p : LocalSweepLaws D H)
    (e : c.Gap (frame a.forget))
    {l : List (BasedLoopClass U.X × ℝ)}
    (pos : ∀ r ∈ l, 0 < r.2) :
    ∃ (z : ClosedTerm T.labels True (vacuumStrip U)),
      (liftedRegion T c a).Allows False z ∧
      termSeries H W c a.forget z = liftDataForSeries H W a c l ∧
      ∃ w, ColoredLink (T.forgetfulLabels.closedTerm z) 0 w ∧ Sweep.RepresentsLoops U w
        (l.map Prod.fst) := by
  induction l with
  | nil =>
    refine ⟨empty T.labels True _, AdmissibleSweepTerm.empty, ?_, 0, ?_, FramedLink.RepresentsLink.zero _⟩
    · rw [termSeries, termTrace, (p.integralDuals.traceExists W e).empty, map_one]
      simp [liftDataForSeries]
    · rw [forgetWeights_empty]
      exact coloredLink_empty ..
  | cons b l ih =>
    obtain ⟨z, hz, yz, w, k, t⟩ := ih (fun _ h => pos _ (List.mem_cons_of_mem _ h))
    let C := OrderedIntervals.has_pair.some
    have r := pos b (by simp)
    have kite := weightedRepresentative_coloredLink p.linkTools T.labels b.1 b.2
    have hl := kite.admissibleSweepTerm a.forget c r.ne'

    refine ⟨_, hz.stack hl C, ?_, C.pair w (linkRepresentative b.1), ?_, ?_⟩
    · change _ = rescaleSeries _ _ * liftDataForSeries H W a c l
      rw [p.rescale_loopSeries e _ r, ← yz, termSeries, termSeries, termSeries, ← map_mul]
      exact congrArg (toSeries H _) ((p.integralDuals.traceExists W e).stack hz hl C)
    · rw [forgetWeights_stack]
      exact k.stack (forgetWeights_coloredLink kite) C
    · exact (t.pair (linkRepresentative_representsLoops p.linkTools b.1) C).perm
        ((List.perm_append_comm (l₁ := l.map Prod.fst) (l₂ := [b.1])).map centerLoop)

include J in
lemma LocalSweepLaws.liftsProducts_in (p : LocalSweepLaws D H)
    (o : HasDualsWithReflections T) (ff : FullyFaithfulOfLowVanishing δ)
    (g : c.CollaredGap (frame a.forget) i)
    (l : List (BasedLoopClass U.X × ℝ))
    (pos : ∀ r ∈ l, 0 < r.2)
    (bal : LiftsLoops U (l.map Prod.fst))
    (n) :
    (liftDataForSeries H W a c l n).val ∈ range (δ.map (a := a) (b := a)) := by
  obtain ⟨z, h, y, w, k, t⟩ := p.product_formula (a := a) ⟨_, g.short, g.blank⟩ pos
  obtain ⟨x, wiring⟩ := bal w t
  rw [← y]
  refine trace_displacement J o g ff h (x := decoratedTangle x) ?_ n
  exact k.eq (by rw [← wiring]; exact coloredLink_blackTerm ..)

end Sweep

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

/-! Carry local products in the stage and globally. -/
open Skein.WeightedTangle.EnhancedComparison Skein.TangleCategory Skein.EnhancedSewing
  Skein.SpatialAlgebra Skein.SweepTrace

variable {Z : PhasePair} (ρ : Z.Reflection) (v : ρ.GaugeDecomposition)

lemma reduction_fullyFaithful_of_lowVanishing (q : Z.PhaseDecomposition) :
    FullyFaithfulOfLowVanishing (forgetEnhancement Z) := by
  intro M h s a b
  have := h.2
  exact (quasi_iff_total _).mp (q.ff (noCompactInteriorComponent_iff.mpr h.1) s a b)

lemma reduction_hom_eq {s : PhasedSite .lifted} {a b : PhasedTangle s}
    (x : (ρ.diskAction.C s).cohomHom a b) :
    (ρ.drop s).mapCohomology x = (forgetEnhancement Z).map (a := decoratedTangle a)
      (b := decoratedTangle b) x := by
  exact Morita.toQuasiFunctor_cohomology (CategoryTheory.DG.toFun (Z.lower s)) a b x

variable {A B : OrdinaryTheory}
  {R : DenseEmbedding (bareTheory (Z.isLocal .bare)) A}
  {T : TwistedTheory A} {S : TwistedTheory B}
  {W : CollisionTransport T} {V : CollisionTransport S} {D : CollisionRetraction W V}
    {H : LaurentExpansion R T}
  (J : LiftCompatibility (forgetEnhancement Z) H)
include J

lemma LocalSweepLaws.liftsProducts (p : LocalSweepLaws D H)
    (o : HasDualsWithReflections T) (q : Z.PhaseDecomposition) :
    LiftsProducts (ρ.reflectionData v) p.localSeries := by
  intro s a U n c i g l pos bal
  apply (Algebra.LaurentSeriesAtInfinity.mem_range_mapAlg ..).mpr
  intro k
  obtain ⟨x, hx⟩ :=
    p.liftsProducts_in J (a := decoratedTangle a) (c := c) o
      (reduction_fullyFaithful_of_lowVanishing q) g l pos bal k
  exact ⟨x, (reduction_hom_eq ρ (a := a) (b := a) x).trans hx⟩

lemma LocalSweepLaws.carries (p : LocalSweepLaws D H)
    (o : HasDualsWithReflections T) (q : Z.PhaseDecomposition) :
    LiftsBalancedProducts (ρ.reflectionData v) p.bareSweep :=
  LiftsProducts.carries (p.liftsProducts ρ v J o q) p.gaps (balancedLifts p.linkTools)

end Sweep

end

end

end

end OAI.Geometry.ExoticSphere
