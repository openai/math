module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Reef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Sail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Scanner
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel.Rotation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# The optical exit

Here we specialize the optical homotopy calculation to the precision
regime of axial reduction, part of the exit in ADS `dann`. We want:

* The guarantees on a **candle** (homotopy through averaging).
  We already have (`Reef`) the prices and vacuum and jet earnings.
  Here we handle particularly angular tests, quiet and proof that the
  passage error is cheap.
* A **veil**: a representative for incidence analysis of the associated
  mixed generating function. Here we use an *alternate* version of the
  candle (lower load), also masking in phase, to get the necessary grammar
  and so meet the same cast criteria as for the metric.

Files `Echo`, `Sail` for much of the grammar/peel calculation (in particular
implicit composition and through transport).

Route:

* `Cruise`: assumptions, including angular scanning. We also insist on
  availability of two kinds of rooms: polarized and quiet.
* `emit`: the candle.
* Veil:
  + `silk` for the representative we use.
  + Scanner tests (especially `radar`).
  + `process` giving grammar membership (so we get `loft_coat`).
  + Comparison with the wax (see `meets`).
  + Symmetries.
* Summary: `arrive`.
* Return from axial reduction: apply Cruise in the context of calibrated
  eras, proving `Rise`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped XPay KArith

section

open ZoomCalc Engine Band Place Campaign T.Glide Plate
open scoped ComplexConjugate

variable [Zoom]

section
variable {i : Type} [Finite i]
variable {Ω : Avg.Port} {A : Ether} {P : Space (Site i)}

theorem tint_arc [HullTheory] {f} (h : Tint Ω A P f)
    {γ} (arc : Arc γ) (m : ∀ t ∈ delta, (γ t).2.2 ∈ Ω)
    (hf : ∀ g, P g → Arc (fun t => g ((γ t).site)))
    (ha : ∀ c, A c → Arc (fun t => c (γ t).1 (γ t).2.2)) :
    Arc (fun t => f (γ t)) := by
  apply arc_of_approx
  intro r hr p
  obtain ⟨g, hg, l⟩ := Lucid.Shade.approx h p
  refine ⟨fun t => g () (γ t), ?_, fun t ht => l () _ (m t (ht.high hr))⟩
  refine (Hull.elim hg (Hull.stable_arc () arc) ?_).2
  rintro k ⟨c, f, hc, hh, eq⟩ good
  refine ⟨good, ?_⟩
  rw [eq]
  exact (ha _ hc).mul (hf _ hh)

theorem tint_lifts [HullTheory] {f} (h : Tint Ω A P f) :
    LiftsOn f {y | y.2.2 ∈ Ω} := by
  refine .limit fun p => ?_
  obtain ⟨g, hg, k⟩ := Lucid.Shade.approx h p
  exact ⟨g (), (hg.lifts ()).mono (Set.subset_univ _),
    fun _ hy => (k () _ hy).sub_symm⟩

end

private theorem real_im {z : KC} (g : conj z = z) : z.im = 0 := by
  have e : -z.im = z.im := by simpa using congrArg KC.im g
  exact neg_eq_self.mp e

namespace Vessel
variable [Request] [Design] [Forecast] [E.Size] [Socket]

/-! ## Criteria -/

/-- Second screen: use it for the *quiet* through the lee. -/
def cove (v : Vessel) : Gate (port v.i).page where
  ok _ _ := True
  axis _ := False
  weight _ _ _ := 1
  quiet := lee v.i

def berth (v : Vessel) : Space (Site (Band.Knobs (port v.i))) :=
  fun f => v.stove.space f ∧ v.cove.Holds f

abbrev shed (v : Vessel) := v.o.rig.hearth v.o.ether

section
open G.Wx

/-- Angular region through which we will scan optical pigments.
Test on slants and around the nominal shell (away from axial degeneracy). -/
structure Window (v : Vessel) (u P : K4) : Prop where
  pocket : u ∈ v.i.ann.pocketBand
  depth : Fuzzy |u 2| (10 * v.i.d.Hdiam)
  hits : Slant v.i.y v.i.ann u P ∨
    ∃ p τ, P = ktx τ p ∧ ExactPrice 0 p ∧
      Low 0 (Hall.pPhi (v.i.ann.pocketChart u) p) ∧
      High 0 (τ + OpticK.root (v.i.ann.gCart (v.i.ann.pocketChart u)) p)

def loft (v : Vessel) : Space (Site (Band.Knobs (port v.i))) :=
  fun f => v.stove.space f ∧ v.g.Holds f

abbrev s (v : Vessel) := finalShow v.o
abbrev area (v : Vessel) := dayScope v.i.y v.s.time v.s.x
abbrev route (v : Vessel) (x : K → K4) := ∃ a, G.Wx.Trip v.i.ann v.area a x

/-- Also require sufficiently high optical precision, rooms for the quiet
and polarized calculations, and certain angular clearance. -/
structure Cruise (v : Vessel) : Prop extends Afloat v where
  berth (l) : v.o.rig.Room l v.o.ether v.berth
  accuracy : 10 * v.z.year.P 2 ≤ v.precision
  loft : v.o.rig.Room .first v.o.ether v.loft
  clear {u P} : v.Window u P →
    (v.i.ann.pocketChart u, P) ∈ v.Ω ∧ (v.fire.dev 0).χ (v.i.ann.pocketChart u, P) = 1
  arc {a u P} : Probe v.i.ann v.area a u → Arc P →
    (∀ t ∈ delta, v.Window (u t) (P t)) →
    ∀ c, v.o.ether c → ∀ b : K → Sky, Arc (fun t => c (b t) (v.i.ann.pocketChart (u t), P t))
  sky {c} : v.o.ether c → ∀ x, x ∈ corridor (port v.i) →
    ∀ p a z, c (a + Pi.single 1 z) (x, p) = c a (x, p)

namespace Afloat
variable {v : Vessel} (h : Afloat v)
include h

theorem depth {a u} (s : Probe v.i.ann v.area a u) {t} (ht : t ∈ delta) :
    u t ∈ v.i.ann.pocketBand ∧ Fuzzy |u t 2| (10 * v.i.d.Hdiam) := by
  have m := h.sight.plan.stay s.zone (s.move ht)
  have g : Fuzzy |u t 2| (2.5 * v.i.d.Hdiam) := h.sight.plan.field m
  exact ⟨h.sight.plan.band m, g.trans_right (by karith [Floor.H_pos v.i])⟩

theorem posed {a u} (s : Probe v.i.ann v.area a u) :
    PoseSafe v.i.y u :=
  ⟨h.sight.plan.pose s, (h.depth s zero_mem_delta).2⟩

theorem lifts_nom : Lifts (Function.uncurry v.nominal) :=
  LiftsOn.matrix fun i j => (h.legacy.venue_width.lifts.entry i j).re

theorem arc_nom {X} (r : v.route X) (b : K → Sky) :
    Arc (fun t => v.nominal (b t) (X t)) := by
  obtain ⟨a, u, p, e⟩ := r
  exact arc_matrix_iff.mpr fun i j =>
    (h.legacy.arc_cue (h.legacy.venue .bare i j) (h.posed p) b).re.congr
      (fun _ ht => by rw [e ht]; rfl)

theorem static {x} (hx : v.i.h.level x ∈ field v.i.y) :
    v.route (fun _ => x) :=
  ⟨_, G.Wx.Trip.const 0 (h.sight.patch hx)⟩

omit [Socket] h in
theorem patch_halo {x} (hx : v.i.h.level x ∈ field v.i.y) : halo v.i x := by
  change Fuzzy |v.i.h.level x| (2.5 * v.i.d.Hdiam) at hx
  exact hx.trans_right (by karith [Floor.H_pos v.i])

end Afloat

end

/-! ## Actual and nominal peel -/

def peel (v : Vessel) (l : Load) (a : Sky) (θ : Clock (Knobs (port v.i))) : Rigging :=
  ⟨v.nominal a, (v.candle l a θ).H, (v.candle l a θ).G⟩

def peelActual (v : Vessel) : Rigging :=
  ⟨v.actual, v.lamp.H, v.lamp.G⟩

def sail (v : Vessel) : Sail (Knobs (port v.i)) where
  gear := v.peel .first
  inner := Ark.inner v.i
  outer := Ark.outer v.i

def silk (v : Vessel) (t : K) (a : Sky) : Fn K :=
  v.sail.source.action a (enc 0 0 t) 0

theorem silk_zero (v : Vessel) (a : Sky) :
    v.silk 0 a = v.sail.source.action a 0 0 := by
  rw [silk, enc_zero]

abbrev toll (v : Vessel) := v.cost 224.7
abbrev u (v : Vessel) := Candle.finish v.i
abbrev m (v : Vessel) := v.cost 231
abbrev bonus (v : Vessel) := 0.89 * v.z.year.cheap 1

omit [Socket] in
theorem toll_le (v : Vessel) : v.toll ≤ v.reserve := by
  xpay v.i.y.pos []

omit [Socket] in
theorem u_pos (v : Vessel) : 0 < v.u := by
  xpay v.i.y.pos []

omit [Socket] in
theorem breeze_u (v : Vessel) : breeze v.i ≤ v.u := by
  xpay v.i.y.pos []

/-! ## Auxiliary criteria -/

section
open G.Wx

/-- No clocks and a faded signal; a criterion for membership. -/
structure Whisper (v : Vessel) (f : Sky → K4 → KC) : Prop where
  lifts : Lifts (Function.uncurry f)
  support {a x} : f a x ≠ 0 → v.i.h.level x ∈ field v.i.y
  arc {X} : v.route X → ∀ b : K → Sky, Arc (fun t => f (b t) (X t))
  sky (a x u) : f (a + Pi.single 1 u) x = f a x

namespace Whisper
variable {v : Vessel} {f} (g : Whisper v f)
include g

omit [Socket] in
theorem hol (s : Sightline v.i v.o) (z) :
    Hol (Function.uncurry f) (disc v.s.canvas.w z) := by
  intro γ arc m
  by_cases e : ∀ t ∈ delta, Function.uncurry f (γ t) = 0
  · exact (Arc.const 0).congr fun _ ht => (e _ ht).symm
  push Not at e
  obtain ⟨t, ht, n⟩ := e
  rw [disc_prod] at m
  exact g.arc (X := fun t => (γ t).2) ⟨_, s.nudge 0 s.wide (g.support n) arc.snd
    (fun _ hu => disc_subset
      (mem_disc.mpr (mem_disc.mp (m ht).2).sub_symm) (m hu).2)⟩ (fun t => (γ t).1)

omit [Socket] in
theorem scan {r} (m : r ∈ v.s.canvas.scans) :
    r.wash.ok (fun t => f (r.path t).1 (r.path t).2.2) := by
  rcases m with ⟨d, ⟨_, rfl, a, _, p, h, -, -, e⟩, rfl⟩|⟨-, _, d, -, rfl⟩
  · exact g.arc ⟨a, p, h, fun _ ht => (e _ ht).2.1⟩ _
  · exact .const (f d.1 d.2.2)

/-- Multiply the unit-slot pattern. -/
theorem loft (h : Cruise v) : v.loft (fun y => f y.1 y.2.2) := by
  have u := h.loft.full.one
  have c := (weather_iff _).mp u.1
  have e (d) (l : Label (port v.i).page) :
      seat (fun y => f y.1 y.2.2) d l = f d.1 d.2.2 * seat 1 d l := by
    unfold seat
    simp only [Pi.one_apply]
    simpa only [smul_eq_mul, Pi.smul_def, mul_one] using
      fourierCoeffZ_smul (f d.1 d.2.2) (fun _ => (1:KC)) l
  refine ⟨(weather_iff _).mpr ⟨⟨⟨?_, ?_⟩, fun _ _ _ _ _ => rfl⟩, ?_, ?_, ?_⟩,
    ⟨fun _ _ => h.board.ok .., ?_, fun _ _ _ => rfl⟩⟩
  · exact g.lifts.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd) (fun _ _ => trivial)
  · rintro ⟨a, k, x⟩
    rw [disc_prod, disc_prod]
    exact (g.hol h.sight (a, x)).comp (Hol.id.fst.pair Hol.id.snd.snd)
      (by rw [disc_prod]; exact fun _ hy => ⟨hy.1, hy.2.2⟩)
  · intro d l hl n
    rw [e] at n
    exact c.carries hl (right_ne_zero_of_mul n)
  · intro r m l hl
    exact ((g.scan m).mul (c.tunes m l hl)).congr
      (fun _ _ => by dsimp; rw [e, mul_left_comm])
  · intros
    rfl
  · intro d l hl m w
    have b : f (d.shift w).1 (d.shift w).2.2 = _ := g.sky d.1 d.2.2 w
    rw [e, b, u.2.axis hl m, e, mul_left_comm]
end Whisper

end

/-- Scanner mask and weight. -/
def filter (v : Vessel) (tails : Bool) := if tails then v.sail.outer else v.sail.inner
def treble (v : Vessel) (tails : Bool) (a : Sky) (z : Pt K) :=
  if tails then (riseAt (v.nominal a) z)⁻¹ else 1

def pulse (v : Vessel) (tails : Bool) (c : Sky → OH) (κ : K) (p : KV 3) (a : Sky) (x : K4) : KC :=
  (v.filter tails (x, p) * v.treble tails a (x, p)) • c a (aloft (v.nominal a) (x, p) κ)

theorem outside {v : Vessel} {z t} (n : v.filter t z ≠ 0) :
    outer v.i z ≠ 0 := by
  cases t
  · rw [overlap n]; exact one_ne_zero
  · exact n

theorem vacancy {v : Vessel} {x p t} (n : v.filter t (x, p) = 0) (c κ a) :
    v.pulse t c κ p a x = 0 := by
  rw [pulse, n, zero_mul, zero_smul]

/-! ## Optical basics -/

private theorem along [HullTheory] {v : Vessel} {f} (g : Tint v.Ω v.o.ether v.berth f)
    {z} (hz : z ∈ v.Ω) (hx : z.1 ∈ lee v.i) (a θ) :
    f (a, θ, z) = f (a, 0, z) := by
  apply eq_of_price
  intro p
  obtain ⟨k, m, w⟩ := Lucid.Shade.approx g p
  refine (w () (a, θ, z) hz).sub_trans ?_
  have l : k () (a, θ, z) = k () (a, 0, z) := by
    refine (m.elim (Hull.stable_eqAt () _ () _) ?_).2
    rintro _ ⟨c, f, -, g, e⟩ t
    refine ⟨t, ?_⟩
    rw [e]
    exact congrArg (c a z * ·) (g.2.quiet hx a θ)
  rw [l]
  exact (w () (a, 0, z) hz).sub_symm

theorem start (v : Vessel) (z) :
    v.lamp.H 0 z = (v.o.oracle.light .full 0 (v.garment 0 0) z).re := by
  rw [v.garment_zero]
  exact Kinnear.ham_zero

abbrev page (v : Vessel) := v.readout .first

theorem page_ham (v : Vessel) (a θ s z) :
    (v.page.pass a).ham (v.page.H a) s (θ, z) =
      Clock.mean (v.page.H a) z + (1-s) • (v.page.H a (θ, z) - Clock.mean (v.page.H a) z) +
      ∑ k ∈ Finset.range v.o.rig.cap, s^(k+1) • v.page.V k a z := by
  simp only [Avg.Passage.ham, Clock.osc, Avg.Passage.addend, inert, Finset.sum_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  rfl

theorem page_gen (v : Vessel) (a θ s z) :
    (v.page.pass a).gen s (θ, z) =
      ∑ k ∈ Finset.range v.o.rig.cap, s^k • v.page.G k a (θ, z) := by
  simp only [Avg.Passage.gen, Finset.sum_apply, Pi.smul_apply]
  rfl

section
open Rotate
open scoped Matrix

omit [Request] [Design] [Forecast] [E.Size] [Socket]

private theorem turn_zero (m : K) : Plate.Turn m 0 := by
  rw [Plate.Turn, mul_zero, zero_div]
  exact .zero

private theorem shift_zero (z : Pt K) : Plate.shift 0 z = z := by simp [Plate.shift]

private theorem rot_zero (z : Pt K) : Plate.rot 0 z = z := by
  unfold Plate.rot
  simp only [← Iso.azMat_mulVec_eq_rot, Iso.azMat_zero, Matrix.one_mulVec]
  rfl

private theorem aligned [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [PeelTheory] [ShellTheory]
    {m m' : Rigging} {w r p s t θ}
    (h : SetUp w r p m) (h' : SetUp w r p m')
    (hg : Peel.Pushes t θ m.g m'.g) (hs : Price 0 s)
    (a : Peel.Like4 t θ (m.H s) (m'.H s)) (b : Peel.Like4 t θ (m.G s) (m'.G s))
    {z} (hz : z ∈ band) :
    m'.gen s (rigid t θ z) = m.gen s z := by
  rw [h'.gen_eq hs (Peel.rigid_band hz t θ), h.gen_eq hs hz]
  unfold Plate.shell
  rw [a.read_band hg hz, Peel.hang_rigid]
  exact b _ ((h.lens hs).band_read hz)

end

namespace Cruise

-- A common context for the finishing calculation. We don't optimize the
-- hypotheses of each step individually.

set_option linter.unusedSectionVars false
variable [ElemTheory] [FourierTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
  [ClockTheory] [Axis.Theory] [VentTheory] [AfterTheory]
  [HullTheory] [Silo.Warden.LowTheory]
variable {v : Vessel} (h : Cruise v)
include h

/-! ## Angular sweep clearance -/

section
open G.Wx

theorem slant {u} (hu : u ∈ v.i.ann.pocketBand)
    (g : v.i.ann.pocketChart u ∈ Candle.court v.i)
    (p) (a : Arc p) (m : ∀ t ∈ delta, Slant v.i.y v.i.ann u (p t))
    (c) (hc : v.o.ether c) :
    Arc (fun t => c 0 (v.i.ann.pocketChart u, p t)) := by
  have f := hull_field (deck_hull (court_deck g))
  have probe := (Fair.const 0).probe_const (b := v.i.ann)
    ((h.sight.plan.patch hu).mp (h.sight.patch f))
  exact h.arc probe a (fun _ ht => ⟨hu, (h.depth probe ht).2, .inl (m _ ht)⟩) c hc 0

theorem actual_nom {x p τ} (hp : ExactPrice 0 p)
    (hx : v.i.h.level x ∈ field v.i.y) (hr : High 0 (τ + Prize.N v.actual (x, p))) :
    High 0 (τ + OpticK.root (v.i.ann.gCart x) p) := by
  rw [← h.nominal_eq (Afloat.patch_halo hx) 0]
  have hm : High 0 (Prize.N v.actual (x, p) - OpticK.root (v.nominal 0 x) p) :=
    let ⟨_, g, k⟩ := h.high_bed x
    ⟨_, g, (h.tide.healthy 0 x).root_lip (h.healthy_actual x) hp k⟩
  simpa only [add_sub_assoc, sub_sub_cancel] using hr.sub hm

theorem chi {x p τ} (g : x ∈ Candle.court v.i)
    (unit : p ⬝ᵥ p = 1) (ph : 0.00001 ≤ |Hall.pPhi x p|)
    (hr : High 0 (τ + Prize.N v.actual (x, p))) :
    (x, ktx τ p) ∈ v.Ω ∧ (v.fire.dev 0).χ (x, ktx τ p) = 1 := by
  have f := hull_field (deck_hull (court_deck g))
  obtain ⟨u, hu, rfl⟩ := h.sight.pocket f
  exact h.clear ⟨hu, h.pocket_deck hu (court_deck g), .inr
    ⟨_, _, rfl, Ratio.unit unit, by ezprice +sign [ph], h.actual_nom (Ratio.unit unit) f hr⟩⟩

end

/-! ## Working in the quieter and polarized rooms -/

theorem paints : (v.shed v.berth).Has v.paint := by
  intro i j
  refine ⟨h.has_paint i j, fun _ _ => trivial, fun _ m => False.elim m, ?_⟩
  intro x m a θ
  have g : x ∉ inlet v.i := lee_disjoint m
  change v.paint a (θ, x) i j = v.paint a (0, x) i j
  rw [h.toAfloat.fixed (.inl g), h.toAfloat.fixed (.inl g), h.off g, h.off g]

theorem patterns : (v.shed v.loft).Has v.paint :=
  fun i j => ⟨h.has_paint i j, h.gated i j⟩

theorem heat {l P} (r : v.o.rig.Room l v.o.ether P)
    (p : (v.shed P).Has v.paint) :
    (v.shed P).Hot v.fire l v.Z.1 (v.readout l) := by
  obtain ⟨m, w⟩ := breakUp_matrix r p
  have z := h.done h.Z l
  exact (h.sound.warm r .full).hot ⟨⟨m, z.metric.2⟩, w, z.symm, z.price⟩

theorem quiet {z} (hz : z ∈ v.Ω) (hx : z.1 ∈ lee v.i) (l k a θ) :
    (v.readout l).G k a (θ, z) = 0 := by
  have g := (h.heat (h.berth l) h.paints).G k
  have e (t) : (v.readout l).G k a (t, z) = (v.readout l).G k a (0, z) :=
    along g hz hx a t
  have m : Clock.mean ((v.readout l).G k a) z = (v.readout l).G k a (0, z) :=
    (Clock.mean_congr e).trans (congrFun (Clock.mean_inert (fun _ : Unit => _)) ())
  rw [e, ← m]
  exact ((h.claim l a).admitG k).hard.mean hz

theorem ink : (v.shed v.loft).Hot v.fire .first v.Z.1 v.page :=
  h.heat h.loft h.patterns

/-! ## Homogeneity and movement -/

theorem scale_near {c : K} (hc : High 0 (c-1)) (l) :
    (v.readout l).Scaled v.Ω c := by
  have p := hc.abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at p
  refine h.scale l (by karith [p.1]) ?_
  rw [← add_sub_cancel 1 c]
  exact ExactPrice.one.add hc

theorem dil_H (l a θ s) : Join.Dil 2 ((v.candle l a θ).H s) :=
  fun z hz _ g =>
    let f := h.scale_near g l
    Kinnear.ham_scale rfl (fun t => f.H a t z (h.band hz)) (fun k => f.V k a z (h.band hz))

theorem dil_G (l a θ s) : Join.Dil 1 ((v.candle l a θ).G s) :=
  fun z hz _ g => by
    rw [pow_one]
    exact Kinnear.gen_scale rfl (fun k => (h.scale_near g l).G k a θ z (h.band hz))

theorem dil_P : Join.Dil 2 v.lamp.P := by
  intro z hz c g
  unfold lamp candle
  dsimp only
  rw [(h.scale_near g .full).J 0 z (h.band hz), KC.smul_re]

open scoped Matrix in
theorem dance {a a' φ} (e : Engine.Dance (port v.i) a a' φ)
    (l θ s) {z} (hz : z ∈ fullBand) :
    (v.candle l a' θ).H s (φ.pos z.1, φ.m *ᵥ z.2) = (v.candle l a θ).H s z ∧
    (v.candle l a' θ).G s (φ.pos z.1, φ.m *ᵥ z.2) = (v.candle l a θ).G s z := by
  have c := (v.cap_eq l a').trans (v.cap_eq l a).symm
  have p := h.moves l
  constructor
  · rw [← one_mul ((v.candle l a θ).H s z)]
    refine Kinnear.ham_scale c ?_ ?_
    · intro t
      rw [one_smul]; exact p.H e t z (h.band hz)
    · intro k
      rw [one_smul]; exact p.V k e z (h.band hz)
  · rw [← one_mul ((v.candle l a θ).G s z)]
    refine Kinnear.gen_scale c (fun k => ?_)
    rw [one_smul]
    exact p.G k e θ z (h.band hz)

theorem turns (s : K) (a : Sky)
    (e : Beat .merged v.i.y.time v.i.h.mz a) (z : Full K) (hz : z ∈ fullBand) :
    v.lamp.H s (a.turn.pos z.1, a.turn.m.mulVec z.2) = v.lamp.H s z ∧
    v.lamp.G s (a.turn.pos z.1, a.turn.m.mulVec z.2) = v.lamp.G s z := by
  have b : Engine.Dance (port v.i) a 0 .ident :=
    .beat (by rw [sub_zero]; exact h.tide.merge.back e) rfl
  have r : Engine.Dance (port v.i) a 0 a.turn :=
    .rest (by rw [sub_zero]; exact e.round.1) (by rw [sub_zero])
  have f := h.dance b .full 0 s hz
  have g := h.dance r .full 0 s hz
  exact ⟨by simpa using g.1.trans f.1.symm, by simpa using g.2.trans f.2.symm⟩

/-! ## Emitting a candle -/

theorem dark (l a θ s) {z} (hz : z ∈ fullBand) (d : z.1 ∈ lee v.i) :
    (v.candle l a θ).G s z = 0 :=
  Kinnear.gen_zero (fun k => h.quiet (h.band hz) d l k a θ)

theorem candle_strip : strip4 ⊆ Set.univ ×ˢ v.Ω :=
  fun _ hx => ⟨trivial, h.band hx.2⟩

theorem regular_P :
    Avg.Well (Candle.width v.i) fullBand v.lamp.P :=
  (h.well_P .full 0 0).restrict h.band h.candle_width

theorem regular_G :
    Avg.Well (Candle.width v.i) strip4 (Function.uncurry v.lamp.G) :=
  (h.well_G .full 0 0).restrict h.candle_strip h.candle_width

theorem regular_H :
    Avg.Well (Candle.width v.i) strip4 (Function.uncurry v.lamp.H) :=
  (h.well_H .full 0 0).restrict h.candle_strip h.candle_width

section
variable [Avg.PassageTheory]

theorem tax {x} (hx : x ∈ fullBand) :
    ∃ a, Price 0 a ∧ Price (10 * v.z.year.P 2)
      (v.lamp.H 1 x - a * v.lamp.P x) := by
  obtain ⟨a, p, e⟩ := Kinnear.final (θ := 0) (h.claim .full 0) h.passage_room
    (h.band hx) (real_im ((h.real .full).J 0 _ (h.band hx)))
  exact ⟨a, p, e.mono h.accuracy⟩

theorem error {s x p τ} (hs : Price 0 s)
    (hx : x ∈ Candle.court v.i) (hp : p ⬝ᵥ p = 1)
    (hn : 0.00001 ≤ |Hall.pPhi x p|)
    (hg : High 0 (τ + Prize.N v.actual (x, p))) :
    Price (10 * v.z.year.P 2) (error4 v.lamp.H v.lamp.G s (x, ktx τ p)) := by
  obtain ⟨m, e⟩ := h.chi hx hp hn hg
  have r := h.passage_room
  exact (Kinnear.error (θ := 0) (h.claim .full 0) r hs m
    (fun k z hz => real_im ((h.real .full).G k 0 0 z (r.wide _ m hz)))
    (.inl e)).mono h.accuracy

variable [Geo.StaffTheory]

theorem tilt {u}
    (m : u ∈ v.i.ann.pocketBand) (g : v.i.ann.pocketChart u ∈ Candle.court v.i) :
    Tilt v.i.y v.i.ann u (Join.atPoint v.lamp.P (v.i.ann.pocketChart u)) := by
  have hu := h.pocket_deck m (court_deck g)
  have k := h.setting m hu
  refine Tone.tilt (fun p hp => ?_) k (step_lt_pay _).le
    (fun _ _ => KC.ofK_im _) (fun p arc hs => ?_)
  · rw [h.pointwise hp]
    exact h.tone h.Z m hu p hp
  · exact (tint_arc ((h.hot h.Z .full).J)
      ((Arc.const 0).pair ((Arc.const 0).pair ((Arc.const (v.i.ann.pocketChart u)).pair arc)))
      (fun _ ht => h.aperture ((hs _ ht).plain k) _)
      (fun f _ => Arc.const (f (0, 0, v.i.ann.pocketChart u))) (h.slant m g p arc hs)).re.ofK

theorem emit [RootTheorem] :
    v.lamp.Emitted v.bat v.z v.actual
      (fun z => (v.o.oracle.light .full 0 (v.garment 0 0) z).re) where
  H_hol := h.regular_H.hol
  H_lifts := h.regular_H.lifts
  H_dil s _ := h.dil_H .full 0 0 s
  H_periods s _ a e z hz := (h.turns s a e z hz).1
  H_price s hs _ hz := ((h.toAfloat.candle_price hz).2 s hs).1
  G_hol := h.regular_G.hol
  G_lifts := h.regular_G.lifts
  G_dil s _ := h.dil_G .full 0 0 s
  G_periods s _ a e z hz := (h.turns s a e z hz).2
  G_price s hs _ hz := ((h.toAfloat.candle_price hz).2 s hs).2
  quiet s _ _ hz a b := h.dark .full 0 0 s hz ⟨a, b⟩
  error _ hs _ hx _ hp hn _ hg := h.error hs hx hp hn hg
  start _ _ := start v _
  tax _ hx _ := h.tax hx
  P_hol := h.regular_P.hol
  P_lifts := h.regular_P.lifts
  P_dil := h.dil_P
  P_price _ hz := (h.toAfloat.candle_price hz).1
  tilt := h.tilt
  match_jet := h.match_jet
  axis_jet := h.axis_jet

end

/-! ## Scanning through nominal shells -/

section
open G.Wx

section
variable {X : K → K4} {p : K → KV 3} {κ : K} {c : Sky → OH}

/-- Angular test on a nominal-shell scan along a day route. -/
theorem aloft_arc (r : v.route X) (a : Arc p) (m : ∀ t ∈ delta, ExactPrice 0 (p t))
    (ph : ∀ t ∈ delta, Low 0 (Hall.pPhi (X t) (p t))) (hk : High 0 κ) (hc : v.o.ether c)
    (b : K → Sky) :
    Arc (fun t => c (b t) (aloft (v.nominal (b t)) (X t, p t) κ)) := by
  have n := (h.arc_nom r b).opticRoot a (fun _ _ => h.tide.healthy ..) m
  obtain ⟨_, u, g, e⟩ := r
  refine (h.arc g ((n.neg.add (.const κ)).ktx a) ?_ c hc b).congr ?_
  · intro t ht
    obtain ⟨hu, d⟩ := h.depth g ht
    have z := ph t ht
    have eq : X t = v.i.ann.pocketChart (u t) := e ht
    rw [eq] at z ⊢
    refine ⟨hu, d, .inr ⟨_, _, rfl, m t ht, z, ?_⟩⟩
    rw [h.nominal_eq (h.pocket_halo hu d)]
    simpa only [add_comm _ κ, add_assoc, neg_add_cancel, add_zero] using hk
  · intro t ht
    dsimp
    rw [e ht]
    rfl

theorem probe {x q} (z : ExactPrice 0 q) (n : outer v.i (x, q) ≠ 0)
    (hk : High 0 κ) (hc : v.o.ether c) (a) :
    Hol (fun p => c a (aloft (v.nominal a) (x, p) κ)) (disc 0 q) := by
  have f := corridor_field (stripe_corridor (outer_support n))
  intro p arc m
  refine h.aloft_arc (h.static f) arc ?_ ?_ hk hc (fun _ => a)
  · intro t ht
    simpa only [add_sub_cancel] using z.add (mem_disc.mp (m ht))
  · intro t ht
    have ph := h.sight.phi_exact z n
    simpa only [add_sub_cancel] using (ph.add
      (h.sight.phi_drift (y := x) f z (by rw [sub_self]; exact .zero) (mem_disc.mp (m ht)))).low

end

section
theorem tiny : G.Wx.tiny v.i.y ≤ v.w :=
  h.sight.wide.trans h.canvas

variable {p : KV 3} {x : K4} {X : K → K4} {c : Sky → OH}

theorem fixed {a a'} (hx : x ∈ corridor (port v.i)) :
    v.nominal a x = v.nominal a' x :=
  let g := Afloat.patch_halo (corridor_field hx)
  (h.nominal_eq g _).trans (h.nominal_eq g _).symm

theorem pulse_sky (hc : v.o.ether c) (t κ p a x w) :
    v.pulse t c κ p (a + Pi.single 1 w) x = v.pulse t c κ p a x := by
  by_cases n : v.filter t (x, p) = 0
  · rw [vacancy n, vacancy n]
  have g := stripe_corridor (outer_support (outside n))
  simp only [pulse, aloft, hang, treble, riseAt, Prize.N]
  rw [h.fixed (a' := a) g, h.sky hc _ g]

theorem regular_inner : Regular0 v.w v.sail.inner :=
  Screen.regular _ _ _ h.sight.toLookout h.tiny

theorem regular_outer : Regular0 v.w v.sail.outer :=
  Screen.regular _ _ _ h.sight.toLookout h.tiny

theorem filter_lifts (t) : LiftsOn (v.filter t) band := by
  cases t
  · exact h.regular_inner.lifts
  · exact h.regular_outer.lifts

theorem filter_arc (r : v.route X) (t : Bool) (hp : ExactPrice 0 p) :
    Arc (fun u => v.filter t (X u, p)) := by
  obtain ⟨_, s⟩ := r
  cases t <;> exact Screen.sailor _ _ _ h.sight.toLookout s (.const p) (fun _ _ => hp)

theorem pulse_lifts (hc : v.o.ether c) (hp : ExactPrice 0 p) (t κ) :
    Lifts (Function.uncurry (v.pulse t c κ p)) := by
  let z : Sky × K4 → Pt K := fun y => (y.2, p)
  let g : Sky × K4 → Prize.BedFn K := fun y => v.nominal y.1
  have l : Lifts z := LiftsOn.id.snd.pair (.const _)
  have m := lifts_aloft (z := z) (g := g) (fun _ _ => h.tide.healthy ..)
    h.lifts_nom l (.const κ)
  have s : Lifts (fun y => v.treble t y.1 (z y)) := by
    cases t
    · exact .const 1
    · exact lifts_rise (g := g) (z := z) (fun _ _ => h.tide.healthy ..)
        h.lifts_nom l.snd (fun _ _ => hp)
  obtain ⟨_, f⟩ := h.loft.fluid.width
  exact (((h.filter_lifts t).comp l (fun _ _ => hp)).mul s).smul
    ((f c hc).lifts.comp (LiftsOn.id.fst.pair m) (fun _ _ => trivial))

theorem treble_arc (r : v.route X) (t : Bool) (hp : ExactPrice 0 p) (b : K → Sky) :
    Arc (fun u => v.treble t (b u) (X u, p)) := by
  cases t
  · exact .const 1
  · exact arc_rise (z := fun u => (X u, p)) (g := fun u => v.nominal (b u))
      (fun _ _ => h.tide.healthy ..) (fun _ _ => hp) (h.arc_nom r b) (.const _)

theorem near_phi (r : v.route X) (hp : ExactPrice 0 p) {t₀} (ht₀ : t₀ ∈ delta)
    (n : outer v.i (X t₀, p) ≠ 0) {t} (ht : t ∈ delta) :
    Low 0 (Hall.pPhi (X t) p) := by
  obtain ⟨_, s⟩ := r
  have f := corridor_field (stripe_corridor (outer_support n))
  have k := h.sight.phi_drift f hp
    ((h.sight.high_sailor s ht).sub_trans (h.sight.high_sailor s ht₀).sub_symm)
    (q := p) (by rw [sub_self]; exact .zero)
  simpa only [add_sub_cancel] using ((h.sight.phi_exact hp n).add k).low

variable {κ : K}

theorem pulse (hc : v.o.ether c) (hp : ExactPrice 0 p) (hk : High 0 κ) (t) :
    Whisper v (v.pulse t c κ p) where
  lifts := h.pulse_lifts hc hp _ _
  support n := corridor_field (stripe_corridor
    (outer_support (outside (mt (fun e => vacancy e c κ _) n))))
  arc {X} r b := by
    by_cases e : ∀ u ∈ delta, v.filter t (X u, p) = 0
    · exact (Arc.const 0).congr (fun _ hu => (vacancy (e _ hu) c κ _).symm)
    push Not at e
    obtain ⟨u, hu, n⟩ := e
    exact ((h.filter_arc r t hp).mul (h.treble_arc r t hp b)).smul
      (h.aloft_arc r (.const p) (fun _ _ => hp)
        (fun _ => h.near_phi r hp hu (outside n)) hk hc b)
  sky := h.pulse_sky hc _ _ _

theorem test (hc : v.o.ether c) (hp : ExactPrice 0 p) (hk : High 0 κ) (t) :
    v.loft ((v.sail.scan v.nominal t κ).cast (fun a => inert (c a)) p) := by
  have l := (h.pulse hc hp hk t).loft h
  cases t
  · simp only [Vessel.pulse, treble, Bool.false_eq_true, ↓reduceIte, mul_one] at l
    exact l
  · exact l

end

theorem narrow : dpi v.i ≤ v.w := by
  rw [show v.w = _ from h.legacy.width]
  xpay v.i.y.pos []

def reed : Reed (Band.Knobs (port v.i)) where
  echo := ⟨v.loft, h.loft.full.stable, h.loft.full.one, h.loft.full.mul⟩
  d := dpi v.i
  w := v.w
  pos := by xpay v.i.y.pos []
  narrow := h.narrow
  hol {f} g a θ x γ k m := by
    have i := ((h.loft.full.width g).hol (a, θ, x)
      ((Arc.const a).pair ((Arc.const θ).pair k)) (fun _ ht => by
        rw [disc_prod, disc_prod]; exact ⟨mem_disc_self, mem_disc_self, m ht⟩)).re
    exact i.congr (fun _ _ => KC.ofK_re _)
  moves g := by
    obtain ⟨w, k⟩ := h.loft.translate
    exact ⟨w, k g⟩

theorem up {κ : K} (hk : Price (6*v.w) κ) : High 0 κ :=
  hk.high (mul_pos (by norm_num) h.w_pos)

theorem radar : Radar h.reed v.Ω v.o.ether v.w v.sail v.nominal where
  positive := h.w_pos
  subset := h.band
  health := h.tide.healthy
  base := h.lifts_nom
  inner := h.regular_inner
  outer := h.regular_outer.lifts
  small := Screen.price _ _ _ _
  bounded := Screen.price _ _ _ _
  one _ _ := overlap
  hol_inner x _ hp :=
    (Screen.sharp _ _ _ h.sight.toLookout x hp).mono (disc_anti h.reed.pos.le)
  hol_outer x _ hp :=
    (Screen.sharp _ _ _ h.sight.toLookout x hp).mono (disc_anti h.reed.pos.le)
  test hc hk _ hp := h.test hc hp (h.up hk)
  probe hc hk a _ _ hp n :=
    (h.probe hp n (h.up hk) hc a).mono (disc_anti h.reed.pos.le)

end

/-! ## Setting sail -/

theorem ham (a θ s z) (hz : z ∈ v.Ω) :
    KC.ofK ((v.sail.gear a θ).H s z) = (v.page.pass a).ham (v.page.H a) s (θ, z) := by
  have H ξ : conj (v.page.H a (ξ, z)) = v.page.H a (ξ, z) :=
    (h.real .first).H a ξ z hz
  have V k : conj (v.page.V k a z) = v.page.V k a z :=
    (h.real .first).V k a z hz
  have m : conj (Clock.mean (v.page.H a) z) = Clock.mean (v.page.H a) z := by
    unfold Clock.mean
    refine (map_integralZ _ _ (starLinearEquiv K (A := KC)).toLinearMap).trans ?_
    exact congrArg _ (funext H)
  apply Shimmer.real_of_conj
  rw [page_ham]
  simp only [map_add, map_sum, KC.smul_def, map_mul, KC.conj_ofK, map_sub, m, H, V]

theorem gen (a θ s z) (hz : z ∈ v.Ω) :
    KC.ofK ((v.sail.gear a θ).G s z) = (v.page.pass a).gen s (θ, z) := by
  have G k : conj (v.page.G k a (θ, z)) = v.page.G k a (θ, z) :=
    (h.real .first).G k a θ z hz
  apply Shimmer.real_of_conj
  rw [page_gen]
  simp only [map_sum, KC.smul_def, map_mul, KC.conj_ofK, G]

theorem lifts_G : LiftsOn
    (fun y => (v.sail.gear y.1 y.2.1).G y.2.2.1 y.2.2.2) fullScope := by
  simp only [sail, peel, candle, Kinnear.gen]
  rw [← page]
  apply LiftsOn.re
  simp only [page_gen]
  exact .sum fun k _ => (LiftsOn.id.snd.snd.fst.pow k).smul ((tint_lifts (h.ink.G k)).comp
    (f := fun y : FullLot (Knobs (port v.i)) => (y.1, y.2.1, y.2.2.2))
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.snd))
    (fun _ hy => h.band hy.2))

theorem lifts_H : LiftsOn
    (fun y => (v.sail.gear y.1 y.2.1).H y.2.2.1 y.2.2.2) fullScope := by
  have m : LiftsOn (fun y : FullLot (Knobs (port v.i)) =>
      Clock.mean (v.page.H y.1) y.2.2.2) fullScope :=
    .integralZ_finite ((tint_lifts h.ink.H).comp
      (LiftsOn.id.fst.fst.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd.snd))
      (fun _ hy => h.band hy.1.2))
  simp only [sail, peel, candle, Kinnear.ham]
  rw [← page]
  apply LiftsOn.re
  simp only [page_ham]
  refine .add (m.add (.smul ((LiftsOn.const _).sub LiftsOn.id.snd.snd.fst) (.sub ?_ m))) ?_
  · exact (tint_lifts h.ink.H).comp
      (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.snd))
      (fun _ hy => h.band hy.2)
  · exact .sum fun k _ => (LiftsOn.id.snd.snd.fst.pow _).smul ((tint_lifts (h.ink.V k)).comp
      (f := fun y : FullLot (Knobs (port v.i)) => (y.1, y.2.1, y.2.2.2))
      (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.snd))
      (fun _ hy => h.band hy.2))

theorem pay : 100 * v.w ≤ v.toll := by
  rw [show v.w = _ from h.legacy.width]
  xpay v.i.y.pos []

theorem width : v.w ≤ v.reserve := by
  rw [show v.w = _ from h.legacy.width]
  xpay v.i.y.pos []

theorem width_u : 100 * v.w ≤ v.u := by
  rw [show v.w = _ from h.legacy.width]
  xpay v.i.y.pos []

theorem finish : v.u ≤ v.r.width 75 := by
  rw [Purse.width, h.tide.next, h.tide.x]
  xpay v.i.y.pos []

theorem stipend : v.r.stipend 0.65 ≤ v.m := by
  rw [Purse.stipend, h.tide.next, h.tide.y, h.tide.x]
  xpay v.i.y.pos []

theorem reward {x} (m : v.r.inAp x) : v.r.tier 0.65 x ≤ v.bonus := by
  rw [Purse.tier, ite_eq_left m, h.tide.next]
  unfold bonus Year.cheap Year.p
  rw [show (0 : Year.Rank).val = 0 from rfl, show (1 : Year.Rank).val = 1 from rfl]
  xpay v.z.year.pos []

theorem silent {x} (m : x ∈ seam v.i) (n : ¬ v.r.inAp x) : x ∈ lee v.i := by
  rw [Purse.inAp, h.tide.hall, h.tide.next, h.tide.dial] at n
  have k : x ∈ row v.i 1e-16 8e-10 := Row.widen (by karith) (by karith) m
  rw [row, sci] at k
  exact ⟨k.1, .inl (fun a => n (admit_mono a (by karith)))⟩

variable [RawTheory]

theorem setup (l a θ) : SetUp v.w v.toll v.reserve (v.peel l a θ) where
  width := h.w_pos
  pay := h.pay
  high := h.width
  healthy := h.tide.healthy a
  body := h.uniform_nom a
  H_hol x hx := (h.well_H l a θ).hol x (h.candle_strip hx)
  H_lifts := (h.well_H l a θ).lifts.mono h.candle_strip
  H_dil s _ := h.dil_H l a θ s
  H_price _ hs x hx := h.price_H_nom l a θ hs x (h.band hx)
  G_hol x hx := (h.well_G l a θ).hol x (h.candle_strip hx)
  G_lifts := (h.well_G l a θ).lifts.mono h.candle_strip
  G_dil s _ := h.dil_G l a θ s
  G_price _ hs _ hx := h.price_G l a θ hs (h.band hx)

theorem setup_actual : SetUp v.w v.toll v.reserve v.peelActual :=
  { (h.setup .full 0 0) with
    healthy := h.healthy_actual
    body := h.uniform_actual
    H_price := fun _ hs x hx =>
      ((h.price_H .full 0 0 hs (h.band hx)).sub_trans
        (h.actual_price x (h.band hx))).mono (toll_le v) }

theorem setSail :
    SetSail h.reed v.Ω v.o.ether v.w v.toll v.reserve v.sail v.nominal v.page where
  radar := h.radar
  base _ _ := rfl
  ready := h.setup .first
  H := h.lifts_H
  G := h.lifts_G
  ham a θ _ _ _ hz := h.ham a θ _ _ (h.band hz)
  gen a θ _ _ _ hz := h.gen a θ _ _ (h.band hz)
  cap := ⟨_, cap_eq v .first⟩
  mean _ := h.loft.mean
  tintH := h.ink.H
  tintG := h.ink.G
  tintV := h.ink.V

/-! ## Comparison to the actual peel -/

variable [Silo.Foyer.FrameTheory] [PeelTheory] [ShellTheory]

section
variable {s : K}
variable {z : Pt K}

theorem wide_test (g : Focus v.i z) : disc v.u z ⊆ Candle.test v.i :=
  fun _ d => seam_test
    (h.sight.seam_width g.seam_mem ((mem_disc.mp d).price.fst.mono (breeze_u v)))
    (disc_subset_band g.band (u_pos v).le d)

theorem follows {p S} (f : v.lamp.Wax v.i v.actual p S)
    (g : Focus v.i z) (q) :
    Follows v.u v.m q z v.peelActual.gen S where
  stream := f.stream
  price hs _ d := f.price (h.wide_test g d) hs
  zero _ d := by rw [f.start (h.wide_test g d)]; exact .zero
  law hs _ d := (sub_eq_zero.mpr (f.ode (h.wide_test g d) hs)).symm ▸ Price.zero

theorem dark_actual (hz : z ∈ band) (hx : z.1 ∈ lee v.i)
    (hs : Price 0 s) : v.peelActual.gen s z = 0 :=
  h.setup_actual.gen_zero hs hz (fun _ hp => h.dark .full 0 0 s hp hx)

theorem dark_sail (hz : z ∈ band) (hx : z.1 ∈ lee v.i)
    (hs : Price 0 s) (a θ) : v.sail.source a θ s z = 0 :=
  mul_eq_zero_of_right _ ((h.setup .first a θ).gen_zero hs hz
    (fun _ hp => h.dark .first a θ s hp hx))

theorem proximity (hz : z ∈ band) (hs : Price 0 s) :
    Price v.bonus (v.peelActual.gen s z - (v.peel .first 0 0).gen s z) :=
  h.setup_actual.compare (h.setup .first 0 0) hs hz (h.high_bed z.1)
    (fun ξ hp => (h.switch 0 0 hs (z := (z.1, ξ)) (h.band hp)).1)
    (fun ξ hp => (h.switch 0 0 hs (z := (z.1, ξ)) (h.band hp)).2)

theorem meets (g : Focus v.i z) {y} (d : y ∈ disc v.u z) (hs : Price 0 s) :
    Price (v.r.tier 0.65 z.1) (v.peelActual.gen s y - v.sail.source 0 0 s y) := by
  have hz := (h.wide_test g d).1
  have dy := (mem_disc.mp d).price.mono (breeze_u v)
  by_cases a : v.r.inAp z.1
  · unfold Sail.source
    rw [show v.sail.inner y = 1 from g.inner_one h.sight.toLookout dy, one_mul]
    exact (h.proximity hz hs).mono (h.reward a)
  · have k := h.sight.lee_width dy.fst (h.silent g.seam_mem a)
    rw [h.dark_actual hz k hs, h.dark_sail hz k hs, sub_self]
    exact .zero

end

/-! ## Symmetries of the incidence rep -/

open Rotate
open scoped Matrix

section
variable {a a' : Sky} {t θ : K}

private theorem push (e : Engine.Dance (port v.i) a a' (.az t θ)) :
    Peel.Pushes t θ (v.nominal a) (v.nominal a') := by
  let φ := Iso.az t θ
  have k : Campaign.Dance v.i a a' φ := by
    refine ⟨a - a', (sub_add_cancel _ _).symm, ?_⟩
    cases e with
    | beat b r => exact .inl ⟨b, r⟩
    | rest b r => exact .inr ⟨b, r⟩
  let F : RM →+* KM := (algebraMap K KC).mapMatrix
  have q b y : F (v.nominal b y) = v.o.oracle.venue b y :=
    Matrix.ext fun _ _ => Shimmer.real_of_conj (h.legacy.venue_real ..)
  have inj : Function.Injective F := by
    intro m n g
    refine Matrix.ext fun i j => (algebraMap K KC).injective ?_
    exact congrArg (fun M : KM => M i j) g
  intro x
  apply inj
  rw [q, map_mul, map_mul, q]
  change _ = φ.mat (v.o.oracle.venue a x)
  rw [h.legacy.venue_dance k, Iso.pull, Iso.mat_unmat]

theorem peel_motion (e : Engine.Dance (port v.i) a a' (.az t θ)) (l u) {s}
    (hs : Price 0 s) {z} (hz : z ∈ band) :
    (v.peel l a' u).gen s (rigid t θ z) = (v.peel l a u).gen s z := by
  refine aligned (h.setup l a u) (h.setup l a' u) (h.push e) hs ?_ ?_ hz
  · exact fun _ hy => (h.dance e l u s hy).1
  · exact fun _ hy => (h.dance e l u s hy).2

theorem source_motion (e : Engine.Dance (port v.i) a a' (.az t θ)) (u) {s}
    (hs : Price 0 s) {z} (hz : z ∈ band) :
    v.sail.source a' u s (rigid t θ z) = v.sail.source a u s z := by
  unfold Sail.source sail
  dsimp only
  rw [h.peel_motion e _ _ hs hz, h.sight.inner_turn]

end

variable [GenericAPI.BoundTheory] [CarryTheory] [Plate.Theory]

theorem process : Process h.reed v.u v.m v.reserve v.sail.source :=
  h.setSail.sound.process h.width_u
    (show v.w ≤ v.u by linarith only [h.width_u, h.w_pos])
    (by xpay v.i.y.pos []) (by xpay v.i.y.pos []) (by xpay v.i.y.pos [])

theorem silk_motion {a a' t θ} (e : Engine.Dance (port v.i) a a' (.az t θ)) :
    Like t θ (v.silk 0 a) (v.silk 0 a') := by
  rw [silk_zero, silk_zero]
  exact h.process.cycles fun _ hs => Peel.like_of_band
    ((h.process.stream a 0).conic _ hs)
    ((h.process.stream a' 0).conic _ hs)
    (fun _ hz => h.source_motion e 0 hs hz)

theorem silk_rest (a : Sky) (d : a 2 = 0) :
    Like (a 0) (a 1) (v.silk 0 a) (v.silk 0 0) :=
  h.silk_motion (.rest (by rwa [sub_zero]) (by rw [sub_zero]; rfl))

theorem silk_still (a : Sky) z (hz : z ∈ slit) :
    v.silk 0 (still a) z = v.silk 0 0 (rigid (a 0) (a 1) z) :=
  (h.silk_rest (still a) rfl z hz).symm

theorem silk_period (a : Sky) (e : Beat .merged v.i.y.time v.i.h.mz a) :
    Like (a 0) (a 1) (v.silk 0 0) (v.silk 0 0) := by
  have k : Engine.Dance (port v.i) a 0 (.az 0 0) :=
    .beat (by rw [sub_zero]; exact h.tide.merge.back e) Iso.az_zero
  intro z hz
  have u : rigid 0 0 z = z := by rw [rigid, Function.comp_apply, shift_zero, rot_zero]
  rw [h.silk_rest a e.round.1 z hz, ← h.silk_motion k z hz, u]

theorem silk_time : Time v.i.y.time.merged (v.silk 0 0) := by
  intro t k z hz
  have j : v.silk 0 0 (rigid t 0 z) = _ :=
    h.silk_period ![t, 0, 0] ⟨turn_zero _, rfl, k⟩ z hz
  rwa [rigid, Function.comp_apply, rot_zero] at j

theorem silk_spin : Spin v.i.h.mz (v.silk 0 0) := by
  intro θ k z hz
  have j : v.silk 0 0 (rigid 0 θ z) = _ :=
    h.silk_period ![0, θ, 0] ⟨k, rfl, turn_zero _⟩ z hz
  rwa [rigid, Function.comp_apply, shift_zero] at j

/-! ## The veil -/

theorem loft_coat {f} (g : v.loft f) :
    v.C.Coat v.r.y v.r.h.ann {q | F.apron v.r (q 2)} (coat f) := by
  rw [h.tide.y, h.tide.hall]
  have k := h.board.palette.cast_coat ((weather_iff _).mp g.1) g.2
  exact ⟨fun q => k.period (h.tide.stall q), fun q => k.turn (h.tide.stall q),
    fun q => k.outer (h.tide.stall q), fun q => k.hol_empty (h.tide.stall q),
    fun q => k.incident (h.tide.stall q), fun q => k.hol_strip (h.tide.stall q)⟩

variable [FilterTheory] [TransferTheory]

theorem veil {p S} (wax : v.lamp.Wax v.i v.actual p S) :
    F.Veil v.r v.C p v.silk where
  cast _ hp := h.loft_coat (h.process.action.echo Price.zero hp)
  regular := (h.process.regular _ _).mono h.finish
  time := by rw [h.tide.y]; exact h.silk_time
  spin := by rw [h.tide.hall]; exact h.silk_spin
  rigid := h.silk_still
  small _ hz _ := ((h.process.action.paid 0 _ Price.zero) _ hz).mono h.stipend
  close x p hp ap c := by
    have g : Focus v.i (x, p) := ⟨hp, h.tide.cone hp (h.tide.apron ap) c, h.tide.apron ap⟩
    rw [wax.stop, v.silk_zero]
    exact h.process.close g.band (h.follows wax g _) (fun _ hs _ d => h.meets g d hs)
  shape x p hp _ := by
    rw [h.tide.y]
    exact (h.process.action.hol _ _ x Price.zero hp).mono (disc_anti
      (show dpi v.i ≤ 6 * dpi v.i by xpay v.i.y.pos []))

/-! ## Exit -/

theorem arrive [Geo.StaffTheory] [RootTheorem] [Avg.PassageTheory] :
    Plump v.r v.o.oracle v.bat.g v.garment v.C ∧
    v.lamp.Emitted v.bat v.z v.actual
      (fun z => (v.o.oracle.light .full 0 (v.garment 0 0) z).re) ∧
    ∀ p S, v.lamp.Wax v.i v.actual p S → ∃ s, F.Veil v.r v.C p s :=
  ⟨h.plump, h.emit, fun _ _ w => ⟨_, h.veil w⟩⟩

end Cruise
end Vessel
end

/-! ## Return from axial reduction -/

open ZoomCalc Campaign Engine Place
open G.Wx

variable [Request] [Design] [Forecast] [Size] [Socket] [Charter]

namespace Vessel

section
variable [Zoom] {v : Vessel}

omit [Socket] [Charter] in
theorem gust {x y : K4} (p : Price (101 * (port v.i).d) (y - x)) :
    Price (breeze v.i) (y - x) := p.mono (show breeze v.i ≤ 101 * dpi v.i by xpay v.i.y.pos [])

omit [Charter] in
theorem cove_tile (h : Afloat v) (l : Load) : v.cove.Tile v.s l where
  zero _ := trivial
  add _ _ _ _ _ _ := trivial
  weight_zero _ _ := rfl
  weight_add _ _ _ _ _ _ m := False.elim m
  axis := Iff.rfl
  halo := False.elim
  closed _ _ m := False.elim m
  plate _ := id
  still p := h.sight.lee_width (gust p)
  band _ _ _ _ _ := ⟨Iff.rfl, fun _ _ _ => rfl⟩
  fixed := ⟨0, fun _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ _ => rfl⟩⟩

omit [Socket] [Charter] in
theorem closed_stripe (v : Vessel) : Closed (port v.i) .first (stripe (port v.i)) := by
  refine Closed.inter (Closed.fuzzy_low ?_) (Closed.fuzzy_high ?_)
  · change Fuzzy (1e-25 * v.i.d.Ldiam) (0.3e-14 * v.i.d.Ldiam)
    exact .of_le (by karith [Floor.L_pos v.i])
  · change Fuzzy (2 * v.i.d.Ldiam) (4 * v.i.d.Ldiam)
    exact .of_le (by karith [Floor.L_pos v.i])

omit [Charter] in
theorem gate_tile (h : Afloat v) : v.g.Tile v.s .first := by
  have e : v.g.focus = stripe (port v.i) :=
    Set.ext fun _ => h.board.axis
  exact {
    h.board.valid with
    axis := by rw [e]; exact h.board.axis
    halo := by rw [e]; exact fun m => corridor_halo (stripe_corridor m)
    closed := e.symm ▸ closed_stripe v
    plate p := by rw [e]; exact h.sight.stripe_width (gust p)
    still _ := by rw [h.board.quiet]; exact id
    band p a θ θ' k := ⟨iff_of_true (h.board.ok ..) (h.board.ok ..), fun m _ u =>
      let n := h.board.axis.mpr (h.sight.stripe_width (gust p) (h.board.axis.mp m))
      (h.board.soft _ m u k).trans (h.board.soft _ n u k).symm⟩
    fixed := by
      obtain ⟨w, g⟩ := h.board.fixed
      exact ⟨w, fun _ _ p a θ k =>
        ⟨iff_of_true (h.board.ok ..) (h.board.ok ..), fun m _ => g _ _ p a θ k m⟩⟩
  }

omit [Socket] [Charter] in
theorem sunset_valid (v : Vessel) : v.s.Valid :=
  (Age.dawn_valid (Nat.succ_pos _) le_rfl).showing (show 0 < v.i.y.f by xpay v.i.y.pos []) _

end

end Vessel

variable [Touch.Battery] [FrameTheory] [G.Head.Flute] [Elastic.Symbol.Boards]
    [Elastic.Symbol.Quill] [Elastic.Symbol.Wicket] [Elastic.Ingot]
    [Geo.Camera] [G.Bank]
variable [Calder] [Engine.World] [TourTheory]

namespace Vessel
variable [Zoom] {v : Vessel}

theorem afloat [G.Fares] [SkyTheory] (h : Office.Honest v.i v.z v.o)
    (r : Tide v.i v.z v.o v.r) (j : Board (port v.i) v.o v.r v.g v.C)
    {d} (b : v.bat.Charged v.z v.o.oracle.venue d) (k : Harbor v.bat v.z v.o v.Y) :
    Afloat v := by
  have o := h.package
  have g := o.guide
  have w : (finalShow v.o).canvas.w = _ := g.width
  have c : Climate v.i.y v.i.ann :=
    ⟨_, by xpay v.i.y.pos [], g.credible.regular⟩
  have s := sunset_valid v
  have d : Day v.i.y v.s.time v.s.x :=
    (o.valid_wharf s Season.warm_valid).day
  exact {
    board := j
    sight := ⟨⟨c, d, c.day_plan d, c.air⟩, by
      rw [w]
      change 2.10 * dpi v.i ≤ _
      xpay v.i.y.pos []⟩
    harbor := k
    baton := ⟨_, b⟩
    tide := r
    legacy := g.legacy
    canvas := by rw [w, g.legacy.width]
    sound := h.hot.sound
    base l := ⟨.wall, h.hot.place s Season.warm_valid (by simp)⟩
    tour := h.tour
  }

end Vessel

variable [ElemTheory]
  [FourierTheory] [ArcTheory] [GenericTheory] [IntegrationTheory] [ClockTheory]
  [Axis.Theory] [VentTheory] [AfterTheory] [Silo.Warden.LowTheory] [Geo.StaffTheory]

omit [TourTheory] in
open Vessel in
theorem Vessel.cruise [Zoom] {v : Vessel} (h : Office.Honest v.i v.z v.o)
    (f : v.Afloat) : v.Cruise := by
  have o := h.package
  have s := v.sunset_valid
  have scan {u P} (g : v.Window u P) : v.i.Scan u P := by
    rcases g.hits with sl | ⟨_, _, rfl, m, ph, n⟩
    · exact o.scan_slant g.pocket g.depth sl
    · have e := mer_neg o.guide.credible.regular g.pocket
        (f.healthy (f.pocket_halo g.pocket g.depth)) m ph n false
      apply o.scan_price g.pocket g.depth e.1
      rw [Matrix.mulVec_transpose]
      exact e.2.1.low
  exact {
    toAfloat := f
    berth l := (h.guarded.corner s Season.warm_valid (cove_tile f l)).room
    loft := (h.guarded.corner s Season.warm_valid (gate_tile f)).room
    sky hc _ m _ _ _ := h.guarded.ether hc _ _ _ (corridor_halo m)
    arc n k g _ hc := o.ether_poses hc (f.posed n) k (fun _ ht => scan (g _ ht))
    clear g := o.scan_on (scan g) _ ⟨mem_disc_self, mem_disc_self⟩
    accuracy := by
      have e : v.o.rig.oracle.w ≤ v.reserve := by
        change v.o.oracle.w ≤ _
        rw [f.legacy.width]
        xpay v.i.y.pos []
      refine le_trans ?_ (o.cap.fund.trans <| mul_le_mul e
        (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _) (f.w_pos.le.trans e))
      rw [Year.P, Year.p, show (2 : Year.Rank).val = 2 from rfl]
      xpay v.z.year.pos []
  }

variable [G.Fares] [SkyTheory] [HullTheory] [RawTheory] [Silo.Foyer.FrameTheory]
  [Plate.PeelTheory] [Plate.ShellTheory] [GenericAPI.BoundTheory] [Plate.CarryTheory]
  [Plate.Theory] [FilterTheory] [TransferTheory] [RootTheorem] [Avg.PassageTheory] [Arena]

public theorem makeRise : Rise where
  exit := by
    intro _ i z o r b Y _ h t k e
    obtain ⟨g, c, j⟩ := Arena.board h t
    let v : Vessel := ⟨i, o, z, r, b, Y, g, c⟩
    have f : v.Afloat := Vessel.afloat h t j k e
    exact ⟨_, _, _, (Vessel.cruise h f).arrive⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Ark.makeRise

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark
