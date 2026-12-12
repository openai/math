import OAI.Geometry.ExoticSphere.Sweep.TraceDiagram

/-!
Specialize the sweep to colored links over a background of weight zero and find admissible intervals
for the trace.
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

variable {a : Skein.WeightedTangle.Boundary M}

abbrev blackSite (x : DecoratedTangle a) := Site.weightZero a ⟨x⟩

abbrev blackTerm (X : Labels) (x : DecoratedTangle a) : ClosedTerm X True (blackSite x) :=
  ClosedTerm.of X (RegularTangle.weightZero x)

lemma blackTerm_w (X : Labels) (x : DecoratedTangle a) :
    (blackTerm X x).profile 0 = frame x := RegularTangle.weightZero_w x

lemma blackTerm_asleep (X : Labels) (x : DecoratedTangle a) :
    WeightZero (blackTerm X x).profile := RegularTangle.weightZero_weightZero x

lemma blackTerm_marks (X : Labels) (x : DecoratedTangle a) :
    (blackTerm X x).marks = ∅ := rfl

lemma blackTerm_smoothFamily (X : Labels) {t : P → Skein.WeightedTangle.Boundary M}
    {x : ∀ p, DecoratedTangle (t p)} (pp : DecoratedTanglePlot x) :
    TermPlot (fun p => blackTerm X (x p)) := by
  exact TermPlot.of X (SitePlot.weightZero pp) (RegularTanglePlot.weightZero pp)

lemma no_holes {x : ClosedTerm X g s} (h : x.marks = ∅) :
    (framedSupport x).hole = ∅ := by
  rw [framedSupport_phrase]
  change MarkedWire.chartRanges x.marks = ∅
  simp [h, MarkedWire.chartRanges]

lemma blackTerm_high (X : Labels) (x : DecoratedTangle a) :
    (framedSupport (blackTerm X x)).nonblackSupport = ∅ := by
  rw [RawSupport.nonblackSupport, no_holes (blackTerm_marks ..), empty_union]
  apply eq_empty_iff_forall_notMem.mpr
  rintro y ⟨c, n, e⟩
  exact e (congrFun (blackTerm_asleep X x c n) y)

lemma blackTerm_fullSupport (X : Labels) (x : DecoratedTangle a) :
    fullSupport (blackTerm X x) = (∅, Skein.TangleCategory.support (frame x)) := by
  rw [fullSupport, RawSupport.fullSupport, RawSupport.active, blackTerm_high, empty_union,
    show (framedSupport (blackTerm X x)).w 0 = frame x from blackTerm_w X x]
  rfl

def freeSupport (x : DecoratedTangle a) : SupportPair M.inside.X :=
  (univ,{z | frame x z = 0})

/-- Canonical tracing setting. -/
def blackSweepRegion (X : Labels) (c : AnnularChart U M) (x : DecoratedTangle a) :
    SweepRegion X U (blackSite x) where
  annularChart := c
  portless := ⟨(c.slots.window 1).wide_target, rfl⟩
  background := blackTerm X x
  regionSupport := freeSupport x
  separated := by
    rw [blackTerm_fullSupport]
    exact ⟨empty_disjoint _, by simp, disjoint_left.mpr fun _ h e => h e⟩

lemma black_admissibleInterval (X : Labels) (c : AnnularChart U M) (x : DecoratedTangle a) :
    (blackSweepRegion X c x).admissibleInterval i ↔
      i.Short ∧ ∀ z ∈ c.slots.zone i, frame x z = 0 :=
  ⟨fun h => ⟨h.ok, fun _ a => h.support.2 a⟩,
    fun h => ⟨h.1, subset_univ _, fun z => h.2 z⟩⟩

lemma black_safe {x : DecoratedTangle a} {S : SupportPair U.cylinder.inside.X}
    (c : AnnularChart U M)
    (h : ∀ z ∈ S.2, ∀ r, frame x (c.f (z.1, r)) = 0) :
    safe c.slots (freeSupport x) S := by
  intro i s
  refine ⟨subset_univ _, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz _

lemma black_safe_clear {x : DecoratedTangle a} {S} (c : AnnularChart U M)
    (clear : ∀ z, frame x (c.f z) = 0) :
    safe c.slots (freeSupport x) S :=
  black_safe _ fun _ _ _ => clear _

lemma admissibleSweepTerm_of_frame_zero {x : DecoratedTangle a} (c : AnnularChart U M)
    (clear : ∀ z, frame x (c.f z) = 0)
    (g : Prop) (z : Term X True sites (vacuumStrip U)) :
    AdmissibleSweepTerm c.slots (freeSupport x) g z := black_safe_clear _ clear

lemma admissibleSweepTerm_of_profile_zero (x : DecoratedTangle a) (c : AnnularChart U M)
    {z : ClosedTerm X True (vacuumStrip U)}
    (p : z.marks = ∅) (w : z.profile 0 = 0) :
    AdmissibleSweepTerm c.slots (freeSupport x) False z := by
  apply black_safe
  have : (allowedSupport False z).2 = ∅ := by
    rw [allowedSupport, RawSupport.footprint_neg not_false]
    change _root_.Function.support (z.profile 0) ∪ (_ ∩ closure (framedSupport z).hole) = _
    rw [w, support_zero, empty_union, no_holes p, closure_empty, inter_empty]
  rw [this]
  exact fun _ hz => hz.elim

lemma black_safe_paths (x : DecoratedTangle a) (c : AnnularChart U M)
    {z : P → ClosedTerm X False (vacuumStrip U)}
    (p : ∀ q, (z q).marks = ∅) (w : ∀ q, (z q).profile 0 = 0) :
    safe c.slots (freeSupport x) (Sweep.area z) := by
  apply black_safe
  have : (totalSupport z).hole = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y
    change y.2 ∉ (framedSupport (z y.1)).hole
    rw [no_holes (p _)]
    exact notMem_empty _
  have u : (totalSupport z).w 0 = 0 :=
    funext fun y => congrFun (w y.1) y.2
  have : (familyFootprint z).2 = ∅ := by
    rw [familyFootprint, RawSupport.footprint_neg not_false]
    change _root_.Function.support ((totalSupport z).w 0) ∪ (_ ∩ closure (totalSupport z).hole) = _
    rw [u, support_zero, empty_union, this, closure_empty, inter_empty]
  rintro _ ⟨_, h, rfl⟩
  rw [this] at h
  exact h.elim

/-- Wire criterion at weight r. -/
structure ColoredLink (z : ClosedTerm X True s) (r : ℝ)
    (w : Frame (Inner M)) : Prop where
  plain : z.marks = ∅
  alone : SupportedAt r z.profile
  wire : z.profile r = w

lemma ColoredLink.eq {r : ℝ} {w} {z y : ClosedTerm X True s}
    (hz : ColoredLink z r w) (hy : ColoredLink y r w) :
    z = y := by
  refine ClosedTerm.ext (funext fun c => ?_) (hz.plain.trans hy.plain.symm)
  rcases eq_or_ne c r with rfl|n
  · exact hz.wire.trans hy.wire.symm
  rw [hz.alone c n, hy.alone c n]

lemma ColoredLink.admissibleSweepTerm (x : DecoratedTangle a) (c : AnnularChart U M)
    {r : ℝ} {w} {z : ClosedTerm X True (vacuumStrip U)}
    (h : ColoredLink z r w) (nr : r ≠ 0) :
    AdmissibleSweepTerm c.slots (freeSupport x) False z :=
  admissibleSweepTerm_of_profile_zero x c h.plain (h.alone 0 nr.symm)

lemma coloredLink_blackTerm (X : Labels) (x : DecoratedTangle a) :
    ColoredLink (blackTerm X x) 0 (frame x) :=
  ⟨rfl, blackTerm_asleep X x, blackTerm_w X x⟩

lemma coloredLink_empty (X : Labels) (M : Manifold.Collars.CollaredPiece 2) (r : ℝ) :
    ColoredLink (empty X True M) r 0 :=
  ⟨rfl, fun c _ => congrFun (blank_w M) c, congrFun (blank_w M) r⟩

def weightedTerm (X : Labels) (r : ℝ) (a : DecoratedTangle (emptyBoundary M)) :
    ClosedTerm X True (vac M) :=
  ClosedTerm.of X (RegularTangle.withWeight (vac_hue M r) a)

lemma coloredLink_weightedTerm (X : Labels) (r : ℝ) (a : DecoratedTangle (emptyBoundary M)) :
    ColoredLink (weightedTerm X r a) r (frame a) :=
  ⟨rfl, RegularTangle.withWeight_supportedAt (vac_hue M r) a, RegularTangle.withWeight_w
      (vac_hue M r) a⟩

lemma weightedTerm_smoothFamily (X : Labels) (r : ℝ) {a : P → DecoratedTangle (emptyBoundary M)}
    (h : DecoratedTanglePlot a) :
    TermPlot (fun p => weightedTerm X r (a p)) :=
  TermPlot.of X (.const _) (RegularTanglePlot.withWeight (fun _ => vac_hue M r) h)

open Skein.FramedCurve (pushFrame pushesFrame_zero)

lemma marks_push {p : MarkedWire X M} (h : p.marks = ∅)
    (e : Skein.WeightedTangle.Placement M N) :
    (p.push e).marks = ∅ := by
  change _ '' p.marks = ∅
  rw [h, image_empty]

lemma marks_up (A : Window N M) {z : Term X g sites (vac N)}
    (h : z.marks = ∅) : (A.up z).marks = ∅ := by
  change (markedWire (A.up z)).marks = _
  rw [A.markedWire_up]
  exact marks_push (p := markedWire z) h _

lemma frame_pushforward (A : Window N M) (z : Term X g sites (vac N)) (c) :
    (A.up z).profile c = pushFrame A.e (z.profile c) :=
  congrFun (congrArg MarkedWire.w (A.markedWire_up z)) c

lemma ColoredLink.up (A : Window N M) {z : ClosedTerm X True (vac N)}
    {r : ℝ} {w} (h : ColoredLink z r w) :
    ColoredLink (A.up z) r (pushFrame A.e w) where
  plain := marks_up A h.plain
  alone c n := by rw [frame_pushforward,h.alone c n,pushesFrame_zero]
  wire := by rw [frame_pushforward,h.wire]

lemma ColoredLink.adjoin (d : Portless s)
    {x : ClosedTerm X True s} {z : ClosedTerm X True (vac M)}
    {r : ℝ} {w v} (h : ColoredLink x r w) (p : ColoredLink z r v)
    (sep : Separated (fullSupport x) (fullSupport z)) :
    ColoredLink (adjoin d x z sep) r (w + v) where
  plain := by
    change x.marks ∪ z.marks = ∅
    rw [h.plain, p.plain, empty_union]
  alone c n := by
    change x.profile c + z.profile c = _
    rw [h.alone c n, p.alone c n, add_zero]
  wire := by
    change x.profile r + z.profile r = _
    rw [h.wire, p.wire]

lemma WindowPair.coloredLink (A : WindowPair N R M)
    {x : ClosedTerm X True (vac N)} {y : ClosedTerm X True (vac R)}
    {r : ℝ} {w v} (h : ColoredLink x r w) (p : ColoredLink y r v) :
    ColoredLink (A.pair x y) r (pushFrame A.l.e w + pushFrame A.r.e v) := by
  unfold pair
  exact (h.up _).adjoin _ (p.up _) _

lemma marks_port (A : Window N M) (d : Portless s)
    (x : ClosedTerm X True s) (sep : Separated (fullSupport x) A.support) :
    (A.port d x sep).marks = x.marks :=
  congrArg MarkedWire.marks (A.markedWire_port d x sep)

lemma frame_port (A : Window N M) (d : Portless s)
    (x : ClosedTerm X True s) (sep : Separated (fullSupport x) A.support) :
    (A.port d x sep).profile = x.profile :=
  congrArg MarkedWire.w (A.markedWire_port d x sep)

def SweepRegion.CanEnlarge (B : SweepRegion X U s) :=
  Interval.CanEnlarge B.admissibleInterval

namespace SweepRegion

lemma network (B : SweepRegion X U s) : Interval.Network B.CanEnlarge :=
  Interval.canEnlarge_network (fun h n => h.shift n)

variable {B : SweepRegion X U s}

lemma CanEnlarge.admissibleInterval (h : B.CanEnlarge i) : B.admissibleInterval i := by
  obtain ⟨_, _, a, b⟩ := h
  exact a.mono b.le

lemma has_orderedTriple (h : B.admissibleInterval i) :
    ∃ t : OrderedTriple, B.CanEnlarge t.hull ∧ t.hull.Inset i := by
  obtain ⟨j, a⟩ := i.inset
  obtain ⟨t, rfl⟩ := OrderedTriple.onto j
  exact ⟨t, ⟨i, h.short, h, a⟩, a⟩

end SweepRegion

lemma black_canEnlarge (X : Labels) (c : AnnularChart U M) (x : DecoratedTangle a)
    (s : i.Short) (gap : ∀ z ∈ c.slots.zone i, frame x z = 0)
    (e : j.Inset i) :
    (blackSweepRegion X c x).CanEnlarge j :=
  ⟨i, s, (black_admissibleInterval ..).mpr ⟨s, gap⟩, e⟩

end Sweep

end

end OAI.Geometry.ExoticSphere
