import OAI.Geometry.ExoticSphere.Sweep.Naturality
import OAI.Geometry.Skein.WeightedTangle.OppositeLabels

/-!
Relabeling the colors of a wire transports its support, the admissible motion and the resulting
trace.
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

open Skein.FramedCurve (pushFrame)

lemma term_reducedSupport (x : Term X g sites s) : FiniteWeights x.profile := by
  obtain ⟨_, A, a⟩ := x.rep
  rw [← a.profile]
  exact A.finiteWeights

namespace WeightChange

def selectWeight (r : ℝ → ℝ) (w : Profile M) (b c : ℝ) :=
  if r c = b then w c else 0

def pushWeights (r : ℝ → ℝ) (w : Profile M) : Profile M :=
  fun b => ∑ᶠ c, selectWeight r w b c

variable {v w : Profile M}

lemma finiteSupport_select (r : ℝ → ℝ) (hw : FiniteWeights w) (b : ℝ) :
    FiniteWeights (selectWeight r w b) :=
  Set.Finite.subset hw (fun c hc e => hc (by simp [selectWeight, e]))

def pushColors (e : Skein.WeightedTangle.Placement M N) (w : Profile M) : Profile N :=
  fun c => pushFrame e (w c)

lemma finiteSupport_push (hw : FiniteWeights w) (e : Skein.WeightedTangle.Placement M N) :
    FiniteWeights (pushColors e w) :=
  Set.Finite.subset hw (fun c hc h => hc (by rw [pushColors, h, Skein.FramedCurve.pushesFrame_zero]))

lemma single (r : ℝ → ℝ) {a} (h : SupportedAt a w) (b) :
    pushWeights r w b = if r a = b then w a else 0 := by
  change ∑ᶠ c, selectWeight r w b c = selectWeight r w b a
  exact finsum_eq_single _ _ (fun c n => by simp [selectWeight, h c n])

lemma add (r : ℝ → ℝ) (hv : FiniteWeights v) (hw : FiniteWeights w) :
    pushWeights r (v+w) = pushWeights r v + pushWeights r w := by
  funext b
  simp only [pushWeights, Pi.add_apply]
  rw [← finsum_add_distrib (finiteSupport_select r hv b) (finiteSupport_select r hw b)]
  apply finsum_congr
  intro c
  unfold selectWeight
  split
  · rfl
  · rw [zero_add]

lemma move (r : ℝ → ℝ) (hw : FiniteWeights w) (e : Skein.WeightedTangle.Placement M N) :
    pushWeights r (pushColors e w) = pushColors e (pushWeights r w) := by
  let f : Frame (Inner M) →+ Frame (Inner N) :=
    { toFun := pushFrame e, map_zero' := Skein.FramedCurve.pushesFrame_zero _, map_add' := Skein.FramedCurve.pushesFrame_add _ }
  funext b
  change ∑ᶠ c, selectWeight r (pushColors e w) b c = f (∑ᶠ c, selectWeight r w b c)
  rw [map_finsum f (finiteSupport_select r hw b)]
  apply finsum_congr
  intro c
  unfold selectWeight
  split
  · rfl
  · rw [map_zero]

lemma point (r : ℝ → ℝ) (hw : FiniteWeights w) (b x) :
    pushWeights r w b x = ∑ᶠ c, selectWeight r w b c x :=
  map_finsum (Pi.evalAddMonoidHom _ x) (finiteSupport_select r hw b)

lemma forgetWeights (hm : DisjointWeights w) (hw : FiniteWeights w) :
    pushWeights (fun _ => 0) w = forgetWeight w := by
  funext b
  rcases eq_or_ne b 0 with rfl|n
  · rw [forgetWeight_center]
    funext x
    rw [point _ hw]
    simp only [selectWeight,↓reduceIte]
    by_cases h : ∀ c, w c x = 0
    · rw [hm.mergesWeights.none x h]
      simp [h]
    push Not at h
    obtain ⟨c, h⟩ := h
    rw [hm.mergesWeights.any x c h]
    exact finsum_eq_single (fun d => w d x) c (fun d n => by_contradiction fun k => n
        (hm _ _ _ k h))
  rw [forgetWeight_weightZero _ b n]
  simp [pushWeights, selectWeight, Ne.symm n]

lemma select_push (r : ℝ → ℝ) (i : Injective r) (w : Profile M) (a : ℝ) :
    pushWeights r w (r a) = w a := by
  rw [pushWeights, finsum_eq_single _ (a := a)]
  · exact ite_eq_left rfl
  · exact fun d n => ite_eq_right (fun h => n (i h))

lemma push_disjointColors (r : Reweighting) (i : Injective r) (w : Profile M) :
    pushWeights r w = r.pushforward w := by
  funext b
  by_cases h : ∃ c, r c = b
  · obtain ⟨c, rfl⟩ := h
    exact (select_push r i w c).trans (Reweighting.pushforward_inj i w c).symm
  push Not at h
  simp only [pushWeights, selectWeight, h,↓reduceIte, finsum_zero]
  symm
  funext x
  exact by_contradiction fun n =>
    let ⟨c, m, _⟩ := Reweighting.pushforward_obtain n; h c m

end WeightChange

structure Recoloring (F : ProfileMap g) (r : ℝ → ℝ) : Prop where
  zero : r 0 = 0
  site {M : Manifold.Collars.CollaredPiece 2} {a : Skein.WeightedTangle.Boundary M} (x : DecoratedTangle a) : F.site (blackSite x) = blackSite x
  through {M : Manifold.Collars.CollaredPiece 2} {w : Profile M} (hw : FiniteWeights w) (m : g → DisjointWeights w) :
    WeightChange.pushWeights r w = F.profile w

namespace Recoloring

lemma identity (g : Prop) : Recoloring (ProfileMap.id g) id where
  zero := rfl
  site _ := rfl
  through _ _ := funext fun c => WeightChange.select_push id injective_id _ c

lemma forgetWeights : Recoloring ProfileMap.forgetWeights (fun _ => 0) where
  zero := rfl
  site _ := rfl
  through h m := WeightChange.forgetWeights (m trivial) h

lemma remix (r : Reweighting) (i : Injective r) (g : Prop) :
    Recoloring (r.profileMap i g) r where
  zero := (r.zero 0).mpr rfl
  site _ := r.site_weightZero ..
  through _ _ := WeightChange.push_disjointColors r i _

variable {F : ProfileMap g} {r : ℝ → ℝ} (S : Recoloring F r)
    {Y : Labels} {ink : F.LabelLift X Y}

lemma vacuum_fixed (S : Recoloring F r) (M : Manifold.Collars.CollaredPiece 2) :
    F.site (vac M) = vac M := S.site (Skein.WeightedTangle.emptyTangle M)

def pushMarks (r : ℝ → ℝ) (ink : F.LabelLift X Y)
    (a : MarkedWire X M) : MarkedWire Y M :=
  ⟨WeightChange.pushWeights r a.w, ink.mark '' a.marks⟩

lemma pushMarks_load (r : ℝ → ℝ) (ink : F.LabelLift X Y)
    (x : ClosedTerm X True s) (y : ClosedTerm X True u) (m : Skein.WeightedTangle.Placement N M) :
    pushMarks r ink (markedWire x + (markedWire y).push m) =
      pushMarks r ink (markedWire x) + (pushMarks r ink (markedWire y)).push m :=
  MarkedWire.ext
    ((WeightChange.add r (term_reducedSupport x) (WeightChange.finiteSupport_push
            (term_reducedSupport y) m)).trans
      (congrArg (_ + ·) (WeightChange.move r (term_reducedSupport y) m)))
    (by
      rw [MarkedWire.marks_add]
      refine (image_union ..).trans (congrArg (ink.mark '' (markedWire x).marks ∪ ·) ?_)
      change ink.mark '' ((fun z => z.post m) '' y.marks) =
        (fun z => z.post m) '' (ink.mark '' y.marks)
      rw [image_image, image_image]
      rfl)

variable {C' : Interpretation Y} {W' : FunctorialAction C'}
    {D : Transport W g} {D' : Transport W' g}
    (p : TransportMap D D' ink.termMap)
    {s' : Skein.WeightedTangle.Site M} {u' : Skein.WeightedTangle.Site N}

def motionMap (e : F.site s = s') : MotionMap D D' s s' :=
  { raw := pushMarks r ink
    obj := e ▸ ink.termMap.mapRegular
    map := e ▸ p.mapArrow
    map_support := by
      subst s'
      exact fun x => MarkedWire.ext (S.through (term_reducedSupport x) (fun _ => x.disjointWeights))
        rfl
    src := by subst s'; exact p.src_mapArrow
    tgt := by subst s'; exact p.tgt_mapArrow
    mul := by subst s'; exact p.mapArrow_mul
    smul := by subst s'; exact p.mapArrow_smul
    grade := by subst s'; exact fun h => p.grade_mapArrow h

    run := by
      subst s'
      intro _ _ _ x y h
      change p.mapArrow _ = _
      refine (p.mapArrow_transportId x).trans (congrArg D'.transportId (TermPath.ext
        (funext fun t => markedWire_ext ?_)))
      refine Eq.trans ?_ (h t)
      exact MarkedWire.ext (S.through (term_reducedSupport (x.atP t)) (x.atP t).guarded).symm rfl
  }

lemma obj (e : F.site s = s') (x) :
    HEq (ink.termMap.mapRegular x) ((S.motionMap p e).obj x) := by subst s'; rfl

lemma map (e : F.site s = s') (f) :
    HEq (p.mapArrow f) ((S.motionMap p e).map f) := by subst s'; rfl

lemma raw (e : F.site s = s') : (S.motionMap p e).raw = pushMarks r ink := rfl

lemma markedWire_obj (e : F.site s = s') (x) :
    markedWire ((S.motionMap p e).obj x) = pushMarks r ink (markedWire x) :=
  ((S.motionMap p e).map_support _).symm

lemma draw (e : F.site s = s') (d : F.site u = u')
    (a : Context X True u s) (b : Context Y True u' s')
    (q : pushMarks r ink (markedWire a) = markedWire b) (m : a.placements () = b.placements ())
      (f) :
    (S.motionMap p e).map (W.applyContext a f) = W'.applyContext b ((S.motionMap p d).map f) := by
  subst s' u'
  have eq : ink.termMap.context a = b := by
    refine term_ext ((Eq.trans ?_ q)) (funext fun _ => m)
    exact MarkedWire.ext (S.through (term_reducedSupport a) (fun _ => a.disjointWeights)).symm rfl
  rw [← eq]
  exact p.action a f

abbrev hole := S.motionMap p (S.vacuum_fixed M)

lemma windowCompatibility (e : F.site s = s') (A : Window N M) :
    WindowCompatibility (S.motionMap p e) (S.hole p) A A where
  load x y := by rw [hole,raw,markedWire_obj,markedWire_obj]; exact pushMarks_load ..
  draw _ _ _ _ h _ _ _ := by
    apply S.draw
    · rw [Window.markedWire_port, Window.markedWire_port]
      exact (S.markedWire_obj p _ _).symm.trans (congrArg markedWire h)
    · rw [Window.port_e, Window.port_e]

lemma coloredLink (e : F.site s = s') {x : ClosedTerm X True s} {a : ℝ} {w}
    (h : ColoredLink x a w) :
    ColoredLink ((S.motionMap p e).obj x) (r a) w := by
  have m : ((S.motionMap p e).obj x).marks = ink.mark '' x.marks :=
    congrArg MarkedWire.marks (S.markedWire_obj p e x)
  have z (b) : ((S.motionMap p e).obj x).profile b = if r a = b then x.profile a else 0 :=
    (congrFun (congrArg MarkedWire.w (S.markedWire_obj p e x)) b).trans
      (WeightChange.single r h.alone b)
  exact ⟨by rw [m,h.plain,image_empty],fun b n => by rw [z,ite_eq_right (Ne.symm n)],
    by rw [z,ite_eq_left rfl,h.wire]⟩

variable {a : Skein.WeightedTangle.Boundary M}

lemma blackTerm_obj (x : DecoratedTangle a) :
    (S.motionMap p (S.site x)).obj (blackTerm X x) = blackTerm Y x := by
  have h := S.coloredLink p (S.site x) (coloredLink_blackTerm X x)
  rw [S.zero] at h
  exact h.eq (coloredLink_blackTerm ..)

lemma weightedTerm_obj (b : ℝ) (x : DecoratedTangle (emptyBoundary M)) :
    (S.hole p).obj (weightedTerm X b x) = weightedTerm Y (r b) x :=
  (S.coloredLink p (S.vacuum_fixed M) (coloredLink_weightedTerm X b x)).eq
    (coloredLink_weightedTerm ..)

lemma dualCompatibility : DualCompatibility (U := U) (U' := U) (S.hole p) where
  empty' := S.blackTerm_obj p (Skein.WeightedTangle.emptyTangle _)
  inner _ := S.windowCompatibility ..

lemma black (c : AnnularChart U M) (x : DecoratedTangle a) :
    SweepCompatibility (blackSweepRegion X c x) (blackSweepRegion Y c x)
      (S.hole p) (S.motionMap p (S.site x)) where
  toDualCompatibility := S.dualCompatibility p
  background := S.blackTerm_obj p x
  outer _ := S.windowCompatibility ..

variable {c : AnnularChart U M} {x : DecoratedTangle a} {z : ClosedTerm X True (vacuumStrip U)}
    {z' : ClosedTerm Y True (vacuumStrip U)}

include S in
lemma black_sweepTrace
    (v : TraceExists D (blackSweepRegion X c x)) (v' : TraceExists D' (blackSweepRegion Y c x))
    (hz : AdmissibleSweepTerm c.slots (freeSupport x) g z) (hz' : AdmissibleSweepTerm c.slots
        (freeSupport x) g z')
    (e : HEq (ink.termMap.mapRegular z) z') :
    HEq (p.mapArrow ((blackSweepRegion X c x).endStroke (sweepTrace D (blackSweepRegion X c x) z)))
      ((blackSweepRegion Y c x).endStroke (sweepTrace D' (blackSweepRegion Y c x) z')) :=
  (S.map p (S.site x) _).trans (heq_of_eq ((S.black p c x).map_sweepTrace v v'
    (v.has.imp fun _ h => ⟨h, h⟩) hz hz'
    (eq_of_heq ((S.obj p _ _).symm.trans e))))

include S p in
lemma mapRegular_weightedTerm (b : ℝ) (x : DecoratedTangle (emptyBoundary M)) :
    HEq (ink.termMap.mapRegular (weightedTerm X b x)) (weightedTerm Y (r b) x) :=
  (S.obj p (S.vacuum_fixed M) _).trans (heq_of_eq (S.weightedTerm_obj p _ _))

end Recoloring

variable {Y : Labels}

lemma framedSupport_relabel (l : LabelMap X Y) (x : Term X g sites s) :
    framedSupport (l.apply x) = framedSupport x := by
  refine RawSupport.ext ?_ rfl
  change MarkedWire.chartRanges (l.mark '' x.marks) ∪ slotImages x.placements =
    MarkedWire.chartRanges x.marks ∪ slotImages x.placements
  unfold MarkedWire.chartRanges
  rw [biUnion_image]
  rfl

lemma admissibleSweepTerm_relabel (l : LabelMap X Y) {c : Sweep.Slots U M} {V}
    (x : Term X True sites (vacuumStrip U)) :
    AdmissibleSweepTerm c V g (l.apply x) ↔ AdmissibleSweepTerm c V g x := by
  unfold AdmissibleSweepTerm allowedSupport
  rw [framedSupport_relabel]

lemma relabel_sweepTrace {a : Skein.WeightedTangle.Boundary M} {C' : Interpretation Y}
    {W' : FunctorialAction C'}
    {D : Transport W g} {D' : Transport W' g} {l : LabelMap X Y}
    (p : TransportMap D D' (l.relabel g))
    {c : AnnularChart U M} {x : DecoratedTangle a} {z : ClosedTerm X True (vacuumStrip U)}
    (v : TraceExists D (blackSweepRegion X c x)) (v' : TraceExists D' (blackSweepRegion Y c x))
    (hz : AdmissibleSweepTerm c.slots (freeSupport x) g z) :
    p.mapArrow ((blackSweepRegion X c x).endStroke (sweepTrace D (blackSweepRegion X c x) z)) =
      (blackSweepRegion Y c x).endStroke (sweepTrace D' (blackSweepRegion Y c x) (l.apply z)) :=
  eq_of_heq ((Recoloring.identity g).black_sweepTrace p v v' hz
    ((admissibleSweepTerm_relabel l z).mpr hz) (heq_of_eq (l.relabel_apply z)))

end Sweep

end

end OAI.Geometry.ExoticSphere
