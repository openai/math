import OAI.Geometry.ExoticSphere.Sweep.BendHomotopy
import OAI.Geometry.ExoticSphere.Sweep.RingBounds
import OAI.Geometry.ExoticSphere.Sweep.RingMotion
import OAI.Geometry.ExoticSphere.Sweep.SmoothedRingMotion

/-!
Separate a pair of moving rings into two apertures on the torus and compare the middle motion with
the motions at either end.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

namespace PairTrace

open FramedRing (ann tor)
open PosedTrace
open Sweep (OrderedTriple)
open Skein.FramedCurve (spin)
open OppositeRingMotions (middleTime)
local notation "Tr" => Interval
local notation "Iₕ" => Topology.Prism.interval

lemma rod_support (p : Configuration tor) (z : FramedRing.T.X) :
    z ∈ TangleCategory.support (frame (throughWire p)) ↔ z.1 ∈ (p.sites : Set tor.X) := by
  have lays_eq :
      frame (throughWire p) =
        TangleCategory.pullFrame FramedRing.T Prod.fst (B := tor.toOpenManifold) p.w :=
    congrArg Field.frame
      ((Cylinder.ExtendedDecoration.act_through (Y := tor) (edge p).src).trans (gaugePull_one ..))
  rw [lays_eq, ← spot_support p]
  exact not_congr (cancel_d (b' := 0) (by
    change Surjective (derivAt (tor.toOpenManifold.prod openBand) tor.toOpenManifold Prod.fst z)
    rw [d_fst]
    exact fun v => ⟨(v, 0), rfl⟩))

abbrev standardSurface (p : Configuration tor) : MarkedSurface tor :=
  ⟨_, throughWire p, p.sites, Finset.finite_toSet _, rod_support p⟩

abbrev TorusWindow := Window ann.cylinder tor.cylinder

local instance nonemptyAnnulus : Nonempty ann.X := ⟨(spin 0,0)⟩

abbrev slitWindow (i : Tr) : TorusWindow := FramedRing.torusChart.slots.window i

abbrev stripWindow (i : Tr) : TorusWindow :=
  ⟨(FramedRing.chartAt i).onCylinder, (slitWindow i).wide⟩

def CoversInterval (i : Tr) (e : TorusWindow) :=
  ∀ z : FramedRing.T.X,
    z ∈ range e.e.f ↔ z.1.2 ∈ spin '' i.openBall

variable {p : Configuration tor} {m : Pose p} {e : TorusWindow} {i : Tr}

lemma CoversInterval.slitWindow (h : i.Short) : CoversInterval i (PairTrace.slitWindow i) :=
  FramedRing.mem_zone h

lemma CoversInterval.stripWindow (h : i.Short) : CoversInterval i (PairTrace.stripWindow i) := by
  intro z
  exact (iff_of_eq (congrArg (z ∈ ·) (FramedRing.zone i).symm)).trans (FramedRing.mem_zone h z)

/-- No sites of p project here. -/
lemma falls (a : i ≤ m.k) {z : tor.X} (h : z.2 ∈ spin '' i.openBall) :
    z ∉ (standardSurface p).markedSites := by
  intro h'
  refine m.clear z h' (image_mono ?_ h)
  refine (Interval.core_mono a).trans ?_
  rw [m.k.openBall_real]
  exact Ioo_subset_Icc_self

lemma CoversInterval.avoidsMarks (h : CoversInterval i e) (a : i ≤ m.k) :
    AvoidsMarks (standardSurface p) e :=
  fun z => falls a ((h _).mp ⟨z, rfl⟩)

structure GraphRealization (m : Pose p) where
  t : OrderedTriple
  c : ℝ
  g : FramedInsertion.Graph tor.toOpenManifold
  inset : t.hull.Inset m.k
  centered : t.m.c = m.k.c
  radii : t.r.r = t.l.r
  sweep : SmoothedRingMotion.RealizesTriple t ⟨m.s, m.height⟩ m.a m.b c g

private lemma triple (k : Tr) :
    ∃ t : OrderedTriple, t.hull.Inset k ∧ t.m.c = k.c ∧ t.r.r = t.l.r := by
  let r := k.r/7
  have hp := k.pos
  have h : 0 < r := by unfold r; positivity
  let track (x : ℝ) : Tr := (⟨x, r, h⟩ : LittleDisks.Homothety ℝ)
  let t : OrderedTriple :=
    { l := track (k.c-3*r)
      m := track k.c
      r := track (k.c+3*r)
      lm := by
        rw [Interval.Before, LittleDisks.Homothety.hi_eq, LittleDisks.Homothety.lo_eq]
        change k.c-3*r + r < k.c - r
        linarith
      mr := by
        rw [Interval.Before, LittleDisks.Homothety.hi_eq, LittleDisks.Homothety.lo_eq]
        change k.c+r < k.c+3*r-r
        linarith }
  refine ⟨t, ⟨?_, ?_⟩, rfl, rfl⟩
  · rw [OrderedTriple.hull, t.lr.lo, k.lo_eq, t.l.lo_eq]
    change k.c-k.r < k.c-3*r-r
    dsimp [r]
    linarith
  · rw [OrderedTriple.hull, t.lr.hi, k.hi_eq, t.r.hi_eq]
    change k.c+3*r+r < k.c+k.r
    dsimp [r]
    linarith

lemma graphRealization (m : Pose p) : Nonempty (GraphRealization m) := by
  obtain ⟨t, i, h, r⟩ := triple m.k
  obtain ⟨c, g, w⟩ := SmoothedRingMotion.long (m.short.mono i.le) ⟨m.s, m.height⟩ m.a_ne_zero m.b_ne_zero
  exact ⟨t, c, g, i, h, r, w⟩

lemma middleTime_lt : middleTime 0 < middleTime 1 := SmoothedRingMotion.middleTime_lt

def sweepParameter (t : OpenUnit) := 3*t.val - 1

lemma sweepParameter_mem {t : OpenUnit} (h : t ∈ Icc (middleTime 0) (middleTime 1)) :
    sweepParameter t ∈ unitInterval := by
  change ((0 : ℝ)+1)/3 ≤ t.val ∧ t.val ≤ (1+1)/3 at h
  constructor <;> unfold sweepParameter <;> linarith

lemma sweepParameter_middleTime (u : unitInterval) : sweepParameter (middleTime u) = u.val := by
  change 3 * ((u.val+1)/3) - 1 = _
  ring

lemma middleTime_sweepParameter (t : OpenUnit) (h : sweepParameter t ∈ unitInterval) :
    middleTime ⟨sweepParameter t, h⟩ = t :=
  Subtype.ext (by change ((3*t.val-1)+1)/3 = t.val; ring)

def clippedSweepParameter (u : ℝ) : unitInterval :=
  ⟨sweepParameter (clipTime (middleTime 0) (middleTime 1) u),
    sweepParameter_mem (twoSpeedTime_mem le_rfl middleTime_lt.le 0 u)⟩

lemma value_eq_zero : clippedSweepParameter 0 = 0 := Subtype.ext (by
  rw [clippedSweepParameter, Subtype.coe_mk, clipTime_zero, sweepParameter_middleTime])

lemma value_eq_one : clippedSweepParameter 1 = 1 := Subtype.ext (by
  rw [clippedSweepParameter, Subtype.coe_mk, clipTime_one, sweepParameter_middleTime])

lemma middleTime_value_eq (u : Iₕ) :
    middleTime (clippedSweepParameter u.val) = affineTime (middleTime 0) (middleTime 1) u :=
  middleTime_sweepParameter ..

lemma value_eq_smooth : ContDiff ℝ ∞ (fun u : ℝ => (clippedSweepParameter u).val) := by
  have : ContDiff ℝ ∞ (fun u : ℝ => (clipTime (middleTime 0) (middleTime 1) u).val) :=
    contMDiff_iff_contDiff.mp (SmoothAt.global (A := R) (B := R)
      (fun u => (pos_localDiffeoAt _).smoothAt.comp (twoSpeedTime_smooth le_rfl middleTime_lt.le 0 u)))
  exact (contDiff_const.mul this).sub contDiff_const

namespace GraphRealization

variable (d : GraphRealization m)

lemma short : d.t.hull.Short := m.short.mono d.inset.le

lemma early : d.t.first ≤ m.k := d.t.first_le.trans d.inset.le

lemma late : d.t.last ≤ m.k := d.t.last_le.trans d.inset.le

lemma regularThroughout : RegularThroughout d.g (middleTime 0) (middleTime 1) := by
  intro t ht
  rw [← middleTime_sweepParameter t (sweepParameter_mem ht)]
  exact d.sweep.regularTime _

lemma admissibleGraph : AdmissibleGraph (standardSurface p) d.g := by
  refine ⟨d.sweep.finite, fun z hz h => ?_⟩
  rcases le_total (d.g.height z) (middleTime 0) with a|a
  · exact falls d.early (d.sweep.first z a) hz
  rcases le_total (middleTime 1) (d.g.height z) with b|b
  · exact falls d.late (d.sweep.last z b) hz
  exact d.regularThroughout _ ⟨a, b⟩ ⟨z, rfl, h⟩

lemma twoApertures {i j} {e f : TorusWindow}
    (a : d.t.first ≤ i) (b : d.t.last ≤ j)
    (h : CoversInterval i e) (k : CoversInterval j f) :
    TwoApertures d.g (middleTime 0) (middleTime 1) e f := by
  refine ⟨middleTime_lt, d.regularThroughout, ?_, ?_⟩
  · intro t ht z hz
    exact (h _).mpr (image_mono (Interval.core_mono a) (d.sweep.first z.1
      (((d.g.slice_supp _ _).mp hz).1.symm.trans_le ht)))
  · intro t ht z hz
    exact (k _).mpr (image_mono (Interval.core_mono b) (d.sweep.last z.1
      (ht.trans_eq ((d.g.slice_supp _ _).mp hz).1)))

lemma slack (X : Labels) (b : MarkedSurface tor) (h : AvoidsMarks b (slitWindow m.k)) :
    (blackSweepRegion X FramedRing.torusChart b.act).CanEnlarge d.t.hull := by
  refine black_canEnlarge X _ _ m.short ?_ d.inset
  rintro _ ⟨z, rfl⟩
  exact by_contradiction fun ne => h z ((b.footprints _).mp ne)

lemma slackStandardSurface (X : Labels) :
    (blackSweepRegion X FramedRing.torusChart (throughWire p)).CanEnlarge d.t.hull :=
  d.slack X (standardSurface p) ((CoversInterval.slitWindow m.short).avoidsMarks (m := m) le_rfl)

end GraphRealization
end PairTrace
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
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

namespace PairTrace

open FramedRing (ann tor)
open PosedTrace
open Sweep (OrderedTriple)
open Skein.FramedCurve (spin)
open OppositeRingMotions (middleTime)
local notation "Tr" => Interval
local notation "Iₕ" => Topology.Prism.interval

lemma mean (i : Tr) : i.c ∈ i.openBall := by
  rw [i.openBall_real, i.lo_eq, i.hi_eq]
  constructor <;> linarith [i.pos]

lemma mean_eq (i : Tr) : i.f 0 = i.c := by simp [LittleDisks.Homothety.f]

def mix (x y t : ℝ) := (1-t)*x + t*y

lemma mix_zero (x y) : mix x y 0 = x := by simp [mix]

lemma mix_one (x y) : mix x y 1 = y := by simp [mix]

lemma mix_mem {x y a b t : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (ht : t ∈ unitInterval) :
    mix x y t ∈ Ioo a b :=
  convex_Ioo a b hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

lemma mix_core {x y t : ℝ} {i : Tr} (hx : x ∈ i.openBall) (hy : y ∈ i.openBall)
    (ht : t ∈ unitInterval) :
    mix x y t ∈ i.openBall := by
  rw [i.openBall_real] at *
  exact mix_mem hx hy ht

def glide (x y u : ℝ) := mix x (y-1) u

lemma glide_zero (x y) : glide x y 0 = x := mix_zero ..

lemma glide_one (x y) : glide x y 1 = y - 1 := mix_one ..

lemma glide_self (x u) : glide x x u = x - u := by unfold glide mix; ring

lemma glide_eq_movingPosition (t : OrderedTriple) (u : unitInterval) :
    glide t.l.c t.r.c u.val = SmoothedRingMotion.movingPosition t u := by
  rw [SmoothedRingMotion.movingPosition, ← mean_eq (t.l.move t.r.dn u), Interval.move_f,
    Interval.dn, Interval.mul_f, Interval.shift_f,
    Int.cast_neg, Int.cast_one, mean_eq, mean_eq]
  rfl

lemma spectatorPosition_core (t : OrderedTriple) (u : unitInterval) :
    SmoothedRingMotion.spectatorPosition t u ∈ t.m.openBall := by
  rw [t.m.openBall_real]
  exact ⟨t.m.mono (by linarith [u.prop.1]), t.m.mono (by linarith [u.prop.2])⟩

lemma diagonalRing_eq (x s a b) :
    FramedRing.diagonalFrame x s a b = axisRing x s a b := by
  refine FramedRing.ext rfl rfl ?_ ?_
  · change FramedInsertion.pair (a, 0) = a • FramedRing.e 0
    ext i
    fin_cases i <;> simp [FramedRing.e] <;> rfl
  · change FramedInsertion.pair (0, b) = b • FramedRing.e 1
    ext i
    fin_cases i <;> simp [FramedRing.e] <;> rfl

lemma pinDet (x s a b) : (axisRing x s a b).det = a*b := by
  rw [←diagonalRing_eq, FramedRing.diagonalFrame_det]

variable {p : Configuration tor} {m : Pose p}

def translatedRing (m : Pose p) (x : ℝ) := axisRing x m.s m.a m.b

lemma translatedRing_toroidal (m : Pose p) (x : ℝ) : (translatedRing m x).Toroidal :=
  ⟨m.height, by rw [translatedRing, pinDet]; exact mul_ne_zero m.a_ne_zero m.b_ne_zero⟩

lemma level_neg (m : Pose p) : -m.s ∈ Band := by
  obtain ⟨a, b⟩ := m.height
  constructor <;> linarith

lemma pullFrame_fit (m : Pose p) : m.spectator.Toroidal :=
  ⟨level_neg m, by
    rw [Pose.spectator, pinDet]
    exact mul_ne_zero m.a_ne_zero (neg_ne_zero.mpr m.b_ne_zero)⟩

lemma translatedRing_sub_one (m : Pose p) (y : ℝ) :
    (translatedRing m (y-1)).torusFrame = (translatedRing m y).torusFrame :=
  FramedRing.deck
    (by simpa [translatedRing, axisRing, sub_eq_add_neg] using Manifold.PlanarIsotopy.spin_z y (-1))
    rfl rfl rfl

lemma supports_ring {i} {e : TorusWindow} (h : CoversInterval i e) (g : FramedRing)
    (f : g.Toroidal) (x : g.x ∈ i.openBall) :
    Graph.SupportedIn e g.torusFrame :=
  fun _ hz => (h _).mpr ⟨_, x, ((FramedRing.memT f.det).mp hz).1.symm⟩

lemma supportedIn_add {e : TorusWindow} {w z} (a : Graph.SupportedIn e w)
    (b : Graph.SupportedIn e z) :
    Graph.SupportedIn e (w+z) :=
  (Function.support_add w z).trans (union_subset a b)

/-- Family measured on top. -/
def pairMotion (m : Pose p) (x y : ℝ) : Iₕ → FrameField tor.cylinder :=
  fun u => (translatedRing m (glide x y u.val)).torusFrame + m.spectator.torusFrame

lemma pairMotion_zero (m : Pose p) (x y) :
    pairMotion m x y 0 = (translatedRing m x).torusFrame + m.spectator.torusFrame :=
  congrArg (fun a => (translatedRing m a).torusFrame + m.spectator.torusFrame) (glide_zero x y)

lemma pairMotion_one (m : Pose p) (x y) :
    pairMotion m x y 1 = (translatedRing m y).torusFrame + m.spectator.torusFrame := by
  change (translatedRing m (glide x y 1)).torusFrame + m.spectator.torusFrame = _
  rw [glide_one, translatedRing_sub_one]

local notation "Q₂" => ℝ × ℝ
local notation "I□" => Topology.Prism.prod Iₕ Iₕ

private lemma wide (g : Q₂ → FramedRing)
    (x : ContDiff ℝ ∞ (fun z => (g z).x))
    (s : ContDiff ℝ ∞ (fun z => (g z).s))
    (p' : ContDiff ℝ ∞ (fun z => (g z).p))
    (q' : ContDiff ℝ ∞ (fun z => (g z).q))
    (f : ∀ z, z.2 ∈ unitInterval → (g z).Toroidal) :
    FrameFamily I□ tor.cylinder (fun z => (g z).torusFrame) := by
  have w : FramedRing.RegularFamily (vec Q₂) I□.s g :=
    ⟨fun _ _ => (smoothAt_of_global x.contMDiff _).smoothGermWithin,
      fun _ _ => (smoothAt_of_global s.contMDiff _).smoothGermWithin,
      fun _ _ => (smoothAt_of_global p'.contMDiff _).smoothGermWithin,
      fun _ _ => (smoothAt_of_global q'.contMDiff _).smoothGermWithin⟩
  exact w.torusCompact (isCompact_Icc.prod isCompact_Icc) (fun z h => f z h.2)

namespace GraphRealization

variable (d : GraphRealization m) (x y : ℝ)

abbrev spectatorPath (u : ℝ) : FramedRing :=
  axisRing (SmoothedRingMotion.spectatorPosition d.t (clippedSweepParameter u)) m.s d.c m.b

lemma spectatorPosition_sign :
    0 < (d.spectatorPath 0).det * m.spectator.det := by
  have : (d.spectatorPath 0).det * m.spectator.det =
      (-(d.c*m.a)) * (m.b * m.b) := by
    rw [spectatorPath, Pose.spectator, pinDet, pinDet]
    ring
  rw [this]
  exact mul_pos (neg_pos.mpr d.sweep.opposite) (mul_self_pos.mpr m.b_ne_zero)

def arc : FramedRing.Arc (d.spectatorPath 0) m.spectator :=
  Classical.choice (FramedRing.arc d.spectatorPosition_sign)

def evolvingSpectator (z : Q₂) : FramedRing :=
  ⟨mix (SmoothedRingMotion.spectatorPosition d.t (clippedSweepParameter z.1)) m.k.c z.2,
    mix m.s (-m.s) z.2,
    d.arc.p z.2,
    d.arc.q z.2⟩

lemma evolvingSpectator_zero (u) : d.evolvingSpectator (u, 0) = d.spectatorPath u :=
  FramedRing.ext (mix_zero ..) (mix_zero ..) d.arc.p_zero d.arc.q_zero

lemma evolvingSpectator_one (u) : d.evolvingSpectator (u, 1) = m.spectator :=
  FramedRing.ext (mix_one ..) (mix_one ..) d.arc.p_one d.arc.q_one

lemma evolvingSpectator_fit {z : Q₂} (h : z.2 ∈ unitInterval) : (d.evolvingSpectator z).Toroidal :=
  ⟨mix_mem m.height (level_neg m) h, d.arc.valid z.2⟩

lemma supportedIn_evolvingSpectator {i} {e : TorusWindow} (k : CoversInterval i e) (a : d.t.m ≤ i)
    {z : Q₂} (h : z.2 ∈ unitInterval) : Graph.SupportedIn e (d.evolvingSpectator z).torusFrame :=
  supports_ring k _ (d.evolvingSpectator_fit h)
    (Interval.core_mono a (mix_core (spectatorPosition_core ..)
      (d.centered ▸ mean d.t.m) h))

lemma evolvingSpectator_level {z : Q₂} (eq : m.s = (d.evolvingSpectator z).s) : z.2 = 0 := by
  change m.s = (1 - z.2)*m.s + z.2*(-m.s) at eq
  have : z.2*m.s = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_right m.height_ne_zero

private lemma ticks : ContDiff ℝ ∞ (fun z : Q₂ => (clippedSweepParameter z.1).val) :=
  value_eq_smooth.comp contDiff_fst

lemma evolvingSpectator_smooth :
    FrameFamily I□ tor.cylinder (fun z => (d.evolvingSpectator z).torusFrame) := by
  refine wide _ ?_ ?_
    (d.arc.p_smooth.comp contDiff_snd)
    (d.arc.q_smooth.comp contDiff_snd)
    (fun _ => d.evolvingSpectator_fit)
  · have := ticks
    simp only [evolvingSpectator, mix, SmoothedRingMotion.spectatorPosition, LittleDisks.Homothety.f,
        smul_eq_mul]
    exact ((contDiff_const.sub contDiff_snd).mul
      (contDiff_const.add (contDiff_const.mul (this.sub contDiff_const)))).add
        (contDiff_snd.mul contDiff_const)
  · simp only [evolvingSpectator, mix]
    fun_prop

def movingRingHomotopy (z : Q₂) :=
  translatedRing m (mix (glide d.t.l.c d.t.r.c (clippedSweepParameter z.1).val) (glide x y z.1) z.2)

lemma movingRingHomotopy_zero (u) :
    d.movingRingHomotopy x y (u, 0) = translatedRing m (SmoothedRingMotion.movingPosition d.t (clippedSweepParameter u)) := by
  simp [movingRingHomotopy, mix_zero, glide_eq_movingPosition]

lemma movingRingHomotopy_one (u) :
    d.movingRingHomotopy x y (u,1) = translatedRing m (glide x y u) := by simp [movingRingHomotopy,mix_one]

lemma movingRingHomotopy_support_left {i} {e : TorusWindow} (k : CoversInterval i e) (a : d.t.l ≤ i)
    (hx : x ∈ i.openBall) {v} (h : v ∈ unitInterval) :
    Graph.SupportedIn e (d.movingRingHomotopy x y (0, v)).torusFrame := by
  simp only [movingRingHomotopy, value_eq_zero, show (0 : unitInterval).val = 0 from rfl, glide_zero]
  exact supports_ring k _ (translatedRing_toroidal _ _) (mix_core (Interval.core_mono a (mean _)) hx h)

lemma movingRingHomotopy_support_right {i} {e : TorusWindow} (k : CoversInterval i e) (a : d.t.r ≤ i)
    (hy : y ∈ i.openBall) {v} (h : v ∈ unitInterval) :
    Graph.SupportedIn e (d.movingRingHomotopy x y (1, v)).torusFrame := by
  simp only [movingRingHomotopy, value_eq_one, show (1 : unitInterval).val = 1 from rfl, glide_one]
  rw [show mix (d.t.r.c-1) (y-1) v = mix d.t.r.c y v - 1 by unfold mix; ring,
    translatedRing_sub_one]
  exact supports_ring k _ (translatedRing_toroidal _ _) (mix_core (Interval.core_mono a (mean _)) hy h)

lemma movingRingHomotopy_toroidal (z : Q₂) : (d.movingRingHomotopy x y z).Toroidal := translatedRing_toroidal ..

lemma movingRingHomotopy_frameFamily :
    FrameFamily I□ tor.cylinder (fun z => (d.movingRingHomotopy x y z).torusFrame) := by
  refine wide _ ?_ contDiff_const contDiff_const contDiff_const
    (fun _ _ => d.movingRingHomotopy_toroidal x y _)
  simp only [movingRingHomotopy, translatedRing, axisRing, mix, glide]
  exact ((contDiff_const.sub contDiff_snd).mul
    (((contDiff_const.sub ticks).mul contDiff_const).add
      (ticks.mul contDiff_const))).add (contDiff_snd.mul (by fun_prop))

def pairFrame (z : Q₂) : Frame FramedRing.T :=
  (d.movingRingHomotopy x y z).torusFrame + (d.evolvingSpectator z).torusFrame

lemma no_cross {z : Q₂} (h : z.2 ∈ unitInterval) :
    Disjoint (TangleCategory.support (d.movingRingHomotopy x y z).torusFrame)
      (TangleCategory.support (d.evolvingSpectator z).torusFrame) := by
  apply disjoint_left.mpr
  intro w hw kw
  have l := (FramedRing.memT (d.movingRingHomotopy_toroidal x y z).det).mp hw
  have r := (FramedRing.memT (d.evolvingSpectator_fit h).det).mp kw
  have e := d.evolvingSpectator_level (l.2.symm.trans r.2)
  have q := l.1.symm.trans r.1
  obtain ⟨u, v⟩ := z
  change v = 0 at e
  subst v
  rw [movingRingHomotopy_zero, evolvingSpectator_zero] at q
  exact SmoothedRingMotion.apart d.short _ q

lemma pairSmooth : FrameFamily I□ tor.cylinder (d.pairFrame x y) :=
  Skein.FramedCurve.family_add (d.movingRingHomotopy_frameFamily x y) d.evolvingSpectator_smooth
    (fun _ h => d.no_cross x y h.2)

lemma pairBottom (u : Iₕ) :
    d.pairFrame x y (u.val, 0) = framePath d.g (middleTime 0) (middleTime 1) u := by
  rw [pairFrame, movingRingHomotopy_zero, evolvingSpectator_zero, framePath, ← middleTime_value_eq,
      d.sweep.slice, diagonalRing_eq, diagonalRing_eq]
  rfl

lemma pairTop (u : Iₕ) :
    d.pairFrame x y (u.val, 1) = pairMotion m x y u := by
  rw [pairFrame, movingRingHomotopy_one, evolvingSpectator_one]; rfl

variable [CompactSpace tor.X] [HasMovieOperations] {K : BallOperations} {O : OrdinaryTheory}
  {T : TwistedTheory O}
  (B : Graph.MovieEvaluation K O) (W : CollisionTransport T)

theorem admitsTrace {i j} {e f : TorusWindow}
    (a : d.t.first ≤ i) (b : d.t.last ≤ j)
    (h : CoversInterval i e) (k : CoversInterval j f)
    (s : AvoidsMarks (standardSurface p) e) (t : AvoidsMarks (standardSurface p) f)
    (hx : x ∈ i.openBall) (hy : y ∈ j.openBall) :
    AdmitsTrace B W d.admissibleGraph s t (pairMotion m x y) := by
  let pan : BendHomotopy e f :=
    ⟨d.pairFrame x y, d.pairSmooth x y,
      fun v => supportedIn_add (d.movingRingHomotopy_support_left x y h (d.t.left_le_first.trans a) hx v.prop)
        (d.supportedIn_evolvingSpectator h (d.t.middle_le_first.trans a) (z := (0, v.val)) v.prop),
      fun v => supportedIn_add (d.movingRingHomotopy_support_right x y k (d.t.right_le_last.trans b) hy v.prop)
        (d.supportedIn_evolvingSpectator k (d.t.middle_le_last.trans b) (z := (1, v.val)) v.prop)⟩
  rw [←show pan.top = pairMotion m x y from funext (d.pairTop x y)]
  exact (d.twoApertures a b h k).adjust pan (funext (d.pairBottom x y))

end GraphRealization

lemma interval_avoidsMarks (m : Pose p) : AvoidsMarks (standardSurface p) (stripWindow m.k) :=
  (CoversInterval.stripWindow m.short).avoidsMarks (m := m) le_rfl

abbrev path (m : Pose p) := pairMotion m m.k.c m.k.c

namespace GraphRealization

variable (d : GraphRealization m)

lemma westward : AvoidsMarks (standardSurface p) (slitWindow d.t.first) :=
  (CoversInterval.slitWindow (m.short.mono d.early)).avoidsMarks d.early

lemma eastward : AvoidsMarks (standardSurface p) (slitWindow d.t.last) :=
  (CoversInterval.slitWindow (m.short.mono d.late)).avoidsMarks d.late

abbrev pairSweep := pairMotion m d.t.l.c d.t.r.c

variable [CompactSpace tor.X] [HasMovieOperations] {K : BallOperations} {O : OrdinaryTheory}
  {T : TwistedTheory O}
  (B : Graph.MovieEvaluation K O) (W : CollisionTransport T)

theorem center :
    AdmitsTrace B W d.admissibleGraph (interval_avoidsMarks m) (interval_avoidsMarks m) (path m) :=
  d.admitsTrace _ _ B W d.early d.late (.stripWindow m.short) (.stripWindow m.short)
    _ _ (mean _) (mean _)

theorem sides : AdmitsTrace B W d.admissibleGraph d.westward d.eastward d.pairSweep :=
  d.admitsTrace _ _ B W le_rfl le_rfl
    (.slitWindow (m.short.mono d.early)) (.slitWindow (m.short.mono d.late))
    _ _ (Interval.core_mono d.t.left_le_first (mean _)) (Interval.core_mono d.t.right_le_last
        (mean _))

end GraphRealization
end PairTrace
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
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

namespace PairTrace

open FramedRing (ann tor)
open PosedTrace
open Sweep (OrderedTriple)
open Skein.FramedCurve (spin)
open OppositeRingMotions (middleTime)
local notation "Tr" => Interval

attribute [local instance] nonemptyAnnulus

open Sweep (ColoredLink markedWire)

private lemma nested_slot_push {i k : Tr} (s : k.Short) (h : i ≤ k) (w) :
    Skein.FramedCurve.pushFrame (slitWindow k).e (Skein.FramedCurve.pushFrame (Sweep.inside ann k i).e w) =
      Skein.FramedCurve.pushFrame (slitWindow i).e w := by
  rw [← Skein.FramedCurve.pushesFrame_then]
  have e := FramedRing.torusChart.slots.pre_window s h
  exact congrArg (fun e : TorusWindow => Skein.FramedCurve.pushFrame e.e w) e

private lemma inv_center (i : Tr) : (i⁻¹).f i.c = 0 := by
  apply i.mono.injective
  rw [FramedRing.cancel_f, mean_eq]

private lemma width_dn (i : Tr) : i.dn.r = i.r :=
  one_mul _

variable {p : Configuration tor} {m : Pose p}

namespace GraphRealization

variable (d : GraphRealization m)

def annularMovingRing := (translatedRing m d.t.l.c).inside d.t.l

lemma annularMovingRing_annular : d.annularMovingRing.Annular :=
  (translatedRing_toroidal ..).inside (mean _)

lemma annularMovingRing_det : d.annularMovingRing.det = d.t.l.r * (m.a*m.b) := by
  rw [annularMovingRing, FramedRing.inside_det, translatedRing, pinDet]

lemma annularMovingRing_eq_inside (i : Tr) (h : i.r = d.t.l.r) :
    d.annularMovingRing = (translatedRing m i.c).inside i := by
  refine FramedRing.ext rfl ?_ rfl ?_
  · exact (inv_center _).trans (inv_center _).symm
  · exact (congrArg (fun r : ℝ => r • (translatedRing m i.c).p) h).symm

lemma arrive {i : Tr} (s : i.Short) (h : i.r = d.t.l.r) :
    Skein.FramedCurve.pushFrame (slitWindow i).e d.annularMovingRing.annularFrame =
      (translatedRing m i.c).torusFrame := by
  rw [d.annularMovingRing_eq_inside i h]
  exact FramedRing.carry_inside (translatedRing_toroidal ..) s (mean _)

lemma pushFrame_annularMovingRing (u : unitInterval) :
    Skein.FramedCurve.pushFrame (slitWindow (d.t.l.move d.t.r.dn u)).e d.annularMovingRing.annularFrame =
      (translatedRing m (glide d.t.l.c d.t.r.c u.val)).torusFrame := by
  rw [glide_eq_movingPosition]
  refine d.arrive ((d.t.long_short d.short).mono
    (Interval.move_le le_sup_left le_sup_right u)) ?_
  change (1-u.val)*d.t.l.r + u.val*d.t.r.dn.r = _
  rw [width_dn, d.radii]
  ring

def annularSpectator := m.spectator.inside d.t.m

lemma dais : m.spectator.x ∈ d.t.m.openBall := by
  change m.k.c ∈ _
  rw [← d.centered]
  exact mean _

lemma annularSpectatorFit : d.annularSpectator.Annular :=
  (pullFrame_fit _).inside d.dais

lemma pushFrame_annularSpectator :
    Skein.FramedCurve.pushFrame (slitWindow d.t.m).e d.annularSpectator.annularFrame = m.spectator.torusFrame :=
  FramedRing.carry_inside (pullFrame_fit _) (d.short.mono d.t.mh) d.dais

variable (X : Labels)

abbrev movingRingTerm : ClosedTerm X True stripSite :=
  weightedTerm X 1 d.annularMovingRing_annular.act

abbrev spectatorTerm : ClosedTerm X True stripSite :=
  weightedTerm X 1 d.annularSpectatorFit.act

lemma coloredLink_movingRingTerm :
    Sweep.ColoredLink (d.movingRingTerm X) 1 d.annularMovingRing.annularFrame :=
  coloredLink_weightedTerm ..

lemma coloredLink_background :
    Sweep.ColoredLink (d.spectatorTerm X) 1 d.annularSpectator.annularFrame :=
  coloredLink_weightedTerm ..

lemma growing : Inset (slitWindow d.t.first)
    ((d.t.birth ann).pair (d.movingRingTerm X) (d.spectatorTerm X)) (d.pairSweep 0) := by
  have a := d.short.mono d.t.first_le
  refine inset_carry _ ((d.t.birth ann).coloredLink (d.coloredLink_movingRingTerm X)
      (d.coloredLink_background X)) ?_
  rw [Skein.FramedCurve.pushesFrame_add, pairSweep, pairMotion_zero]
  exact congrArg₂ (· + ·)
    ((nested_slot_push a d.t.left_le_first _).trans (d.arrive (a.mono d.t.left_le_first) rfl))
    ((nested_slot_push a d.t.middle_le_first _).trans d.pushFrame_annularSpectator)

lemma waning : Inset (slitWindow d.t.last)
    ((d.t.death ann).pair (d.spectatorTerm X) (d.movingRingTerm X)) (d.pairSweep 1) := by
  have a := d.short.mono d.t.last_le
  refine inset_carry _ ((d.t.death ann).coloredLink (d.coloredLink_background X)
      (d.coloredLink_movingRingTerm X)) ?_
  rw [Skein.FramedCurve.pushesFrame_add, pairSweep, pairMotion_one]
  refine (add_comm _ _).trans ?_
  exact congrArg₂ (· + ·)
    ((nested_slot_push a d.t.right_le_last _).trans (d.arrive (a.mono d.t.right_le_last) d.radii))
    ((nested_slot_push a d.t.middle_le_last _).trans d.pushFrame_annularSpectator)

end GraphRealization

abbrev sweepRegion (X : Labels) (b : MarkedSurface tor) :=
  blackSweepRegion X FramedRing.torusChart b.act

private lemma stacked {X : Labels} {G : Prop} {b : MarkedSurface tor}
    {x : ClosedTerm X G b.cylinderSite}
    {y z : ClosedTerm X True (vac tor.cylinder)}
    (e : markedWire x = markedWire (blackTerm X b.act) + markedWire y + markedWire z)
    {v w} (h : Sweep.ColoredLink y 1 w) (k : Sweep.ColoredLink z 1 v) :
    AuxiliaryFrame b x (v+w) := by
  constructor

  · refine (congrArg MarkedWire.marks e).trans ?_
    change (∅ ∪ y.marks) ∪ z.marks = _
    rw [h.plain, k.plain, empty_union, empty_union]
  · refine (congrArg MarkedWire.w e).trans ?_
    funext c
    change b.wire.profile c + y.profile c + z.profile c = _
    rcases eq_or_ne c 1 with rfl | n
    · rw [h.wire, k.wire, b.stack_1,
        show b.wire.profile 1 = 0 from b.vacancy_lays, zero_add, add_comm]
    · rw [b.stack_far _ n, h.alone _ n, k.alone _ n, add_zero, add_zero]

namespace GraphRealization

variable (d : GraphRealization m) {X : Labels}

abbrev admissibleSweepTerm (X : Labels) (G : Prop) (b : MarkedSurface tor) :=
  AdmissibleSweepTerm (sweepRegion X b).slots (sweepRegion X b).regionSupport G (d.movingRingTerm X)

lemma ascends (X : Labels) : d.admissibleSweepTerm X False (standardSurface p) :=
  (d.coloredLink_movingRingTerm X).admissibleSweepTerm (throughWire p) FramedRing.torusChart one_ne_zero

lemma ascendsVacuumSite (X : Labels) : d.admissibleSweepTerm X True (vacuumSite tor) :=
  admissibleSweepTerm_of_frame_zero FramedRing.torusChart (fun _ => rfl) _ _

lemma slackVacuumSite (X : Labels) : (sweepRegion X (vacuumSite tor)).CanEnlarge d.t.hull :=
  d.slack X (vacuumSite tor) (avoidsMarks_vacuumSite _)

lemma motion_carriesFrame {G : Prop} {b : MarkedSurface tor}
    (h : (sweepRegion X b).admissibleInterval d.t.hull)
    (z : d.admissibleSweepTerm X G b) :
    CarriesFrame b ((sweepRegion X b).sweepPath h (d.spectatorTerm X) z) d.pairSweep := by
  intro u
  have e := (sweepRegion X b).sweepPath_markedWire h (d.spectatorTerm X) z u
  rw [← Window.markedWire_up] at e
  rw [pairSweep, pairMotion, ← d.pushFrame_annularSpectator, ← d.pushFrame_annularMovingRing u]
  exact stacked e ((d.coloredLink_background X).up _) ((d.coloredLink_movingRingTerm X).up _)

end GraphRealization
end PairTrace
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
