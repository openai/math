module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Gust
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.PM.PicardSeriesForImpulseEquation
public import OAI.Analysis.IncompressibleFlow.Vorticity.Limit.RescaledLimit
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Weather
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.AlgebraOfSoftBall
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Config

/-!
# Parametrices and exact models

* Correcting impulse equations.
* Upgrading approximate momenta to exact ones.
* Also a stability property for replacements on small sets.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ChamberPersistence

open ChamberPackets

namespace I

/-!
## Correcting impulse equations

Exponential parametrix for Paper III `eq:RN.model`, in labels. Part of
our proof of chamber persistence. BRC stage; real Bank analysis.
Pricing uses the soft packet calculus throughout. `Shows` below is the
contract; see `Film` for the qualitative setting. We work in a
`Hall` (instances supplied from `Panel` and
`Provided` theories at the end).

## Return to impulse

Notation:

* Y the nominal motion, F its spatial derivative, η launch vorticity.
* m label momentum (so *already pulled back as a one-form*).
  Π m (`press Y m`): project its placement (`Cargo.place`, F⁻ᵀ m
  composed with inverse motion), sample at Y. Equivalently carry
  its curl, take Biot–Savart and sample at Y.
* P z = z × η (`pulse`); U v = χ F⁻¹ v (`pull`) for taper χ
  (so P absorbs χ). I = clamped time primitive. h wind.
* R m = m − I P U Π m (`residual`).
  G h = P U (h ∘ Y) (`gust`). Target: R m = π + I G h
  with launch π.
* If using an input in a primitive we only need agreement on the
  time interval; `reading` extends h by clamping before sampling.

Work a bit more generally, input m any compact strip (not necessarily
constant like π). Seek m+n achieving R(m+n) ≃ m + I G h, where
≃ means exponentially close in scaled-Hölder cost
(`Strong`; order 16). The velocity reading v = h ∘ Y + Π m
is our *sole* priced input; locally paid on the window. `correct`
runs a displacement return (defect correction
with Euler return, thermal subsystem unused):

    z = I U v + I (U Π P z + e).

If reading priced at A ≤ V (slot 80), displacement z is priced at
[913] · A (slot 90); [q] = p.a q. Error e exponentially small.
Applying P gives exactly, for n = P z,

    R (m+n) = m + I G h + P I e.

## Relation to Paper III

Two solves for m = π, h soft. π and n correspond to m₀ and
m₁ in §RN.j2 (up to exponential error), in our label convention;
use of U followed by P implements exactly their cross-product
pullback because the castle is a two-form carry by the same motion.

* Plain: lower Ball price, projection estimate pays Π π
  directly. When π has cabin support, so does π+n; this
  solve lets us furnish packet credentials for pressure reading.
* Rich: input can be paid with an extra ordinary derivative,
  since curl π also paid (`center.velocity`: kernel gains a
  derivative). Then rich return gives n with cheap derivative
  too. This reuse *inside* the Euler return machinery is how we
  get a spare curl (compare `eq:RN.spare` and the tangential
  derivative argument there). For the free term π we ask
  cheap π and curl π, not full gradient. We want scaled
  strong prices on total momentum
  and curl, not the same gradient conclusions as there.

Third solve (`shadow_approx`): comparison in `th:RN.j`: manuscript
tests inviscid momentum in the actual equation; here we test an
approximate momentum b (from the actual parametrix construction)
in the inviscid equation. b already has small packet residual
m = R b − π − I G F' (actual wind F', `Rigorous`).
The wind difference F'−h also small, so we can solve for small
m+n with

    R (m+n) ≃ m + I G (F'−h) = R b − π − I G h.

Thus b − (m+n) is another parametrix, close to b.

In the downstream Picard step, exponential agreement lets all
three compare to the *same exact* momentum. This is important:
we needn't ask the rich solve to simultaneously achieve the low
Ball price and model the viscous tangent.
-/

section Summary
open VX (Schedule)
open RN (Wind)
open scoped ContDiff FastVector

variable {p : CostBounds} (s : Schedule) (c : Camera p) (f : Staff)

/-- A parametrix with exponential residual. -/
public structure Approx (π : R3 → R3) (h n : Wind) : Prop extends Strip c n where
  error : Strong p 16 (residual f n - source f π h) (p.x 1.12)⁻¹

/-- Summary of the three parametrix arguments. `curl` is the rich
solve. `active` is the plain solve with cabin support, to get a
packet-price approximation. `shadow` compares to a solve with
a larger (power-sized) residual, and an error in the wind itself. -/
public structure Shows : Prop where
  curl {π h} : Impulse c π → TestWindR p s h →
    ∃ n, Approx c f π h n ∧ Strong p 16 n (p.a 930) ∧
      Strong p 12 (RN.rot n) (p.a 930)
  active {π h} : Impulse c π → TestWindR p s h → Aboard c π →
    ∃ n, Approx c f π h n ∧ (∀ t, Aboard c (n t)) ∧
      ∃ σ : Slot, σ.Ok ∧ Ball c 2 σ n (p.a 918)
  shadow {π h F g b} :
    Impulse c π → TestWindR p s h → CxRPer ∞ s.L F s.I →
    VX.SpaceCost s c f 0 (F - h) (VX.small (W p)) →
    RN.Rigorous s c f (W p) π F g b →
      ∃ n, Approx c f π h n ∧ ∀ t x, ‖b t x - n t x‖ ≤ ((W p) ^ 60)⁻¹

end Summary

section Hall

open Chamber Set
open RN Hall Finish Zone
open Hall renaming model → scene
open scoped ContDiff FastVector

variable [Hall]
variable {m h z u : Wind}

/-! ## Pulsing -/

def pull (u : Wind) := taper • (invT F ⊡ u)

lemma strip_pulse (hu : Good u) : Strip c (pulse u) :=
  ⟨(pulse_light hu).good, pulse_kept _⟩

lemma aboard_pulse (u t) : Aboard c (pulse u t) :=
  (pulse_support u t).trans (image_mono (chart.cabins_mono zero_le_one))

lemma pulse_pull (u t x) :
    pulse (pull u) t x = cross ((F t x).inverse (u t x)) (f.launch x) := by
  rw [pull, pulse_taper]
  rfl

lemma pulse_press (hm : Strip c m) :
    pulse (pull (press Y m)) = ChamberPersistence.kick f m := by
  funext t x
  rw [pulse_pull, ChamberPersistence.kick_eq, hm.zeta_eq scene]
  rfl

lemma pulse_kick (hz : Good z) :
    pulse (RN.kick z) = ChamberPersistence.kick f (pulse z) :=
  pulse_press (strip_pulse hz)

/-- Velocity input for return: wind plus field of the given momentum, at the motion. -/
def reading (m h : Wind) := atPositions (run sched h) Y + press Y m

lemma pulse_reading (hm : Strip c m) (h) :
    EqOn (pulse (pull (reading m h))) (gust f h + ChamberPersistence.kick f m) f.period := by
  have e (u v) : pull (u + v) = pull u + pull v := by
    unfold pull; rw [act_add, smul_add]
  have g (h : Wind) : pulse (pull (atPositions h Y)) = gust f h := by
    funext t x; rw [pulse_pull, gust_eq]; rfl
  rw [reading, e, pulse_add, pulse_press hm, g]
  intro t ht
  simp only [Pi.add_apply, gust, drive_run scene h 0 ht]

/-- Applying pulse to a displacement return equation recovers impulse feedback. -/
lemma pulse_return {e : Wind} (hm : Strip c m) (hh : CxRPer ∞ sched.L h sched.I)
    (hz : Good z) (he : Good e) (hv : Good (pull (reading m h)))
    (eqn : z = prim f.a f.b (pull (reading m h)) + prim f.a f.b (RN.kick z + e)) :
    residual f (m + pulse z) - (m + prim f.a f.b (gust f h)) = pulse (prim f.a f.b e) := by
  have hab := scene.woven.duration.le
  have hr := congrArg pulse eqn
  rw [pulse_add, (good_kick hz).prim_add he, pulse_add, pulse_prim hv,
    prim_same hab (pulse_reading hm h),
    (reelable_gust scene hh).prim_add (reelable (hm.kick scene).good _ _) hab,
    pulse_prim (good_kick hz), pulse_kick hz] at hr
  rw [residual, feedback_add scene hm (strip_pulse hz)]
  unfold feedback
  linear_combination (norm := abel) hr

/-! ## Correcting an input momentum

If the velocity input is priced (through order 16 on slot 80), correct by a
pulse (slot 90) so the residual equals the input momentum plus the gust
primitive, up to exponential error. Plain or rich finish.
-/

variable {A : ℝ} {d : Finish} {s : Pass}

lemma integrate_fee (hu : Paid d 16 s here u A) :
    Paid d 16 s here (prim f.a f.b u) (2 * A) := by
  rw [scene.a, scene.b]; exact hu.prim (left_mem_Icc.mpr scene.ab)

lemma pull_fee (hu : Paid d 16 s free u A) :
    Paid d 16 s here (pull u) (p.a 891 * A) :=
  (((Paid.taper s).lower hu.cap).smul (((inverse s).lower hu.cap).act hu)).weaken
    (by spend [hu.nonneg])

theorem correct (hm : Strip c m) (hh : CxRPer ∞ sched.L h sched.I)
    (hp : Paid d 16 (mark 80) free (reading m h) A) (hb : A ≤ p.V) :
    ∃ n, Strip c n ∧ (∀ t, Aboard c (n t)) ∧ Paid d 16 (mark 90) here n (p.a 915 * A) ∧
      Strong p 16 (residual f (m + n) - (m + prim f.a f.b (gust f h))) (p.x 1.12)⁻¹ := by
  have ha := hp.nonneg
  let R : Reactor := ⟨d, 16, 0, p.a 913 * A, 0, ⟨by decide, by decide⟩,
    by decide, by spend [ha], le_rfl⟩
  have hv := pull_fee hp
  obtain ⟨z, _, e, _, sol⟩ := R.run (left_mem_Icc.mpr scene.ab) (mark_space 80 90)
    ((integrate_fee hv).weaken (by change _ ≤ p.a 913 * A / _; spend [ha]))
    (Reactor.Source.zero zero_le_one) R.zero_lip
  have hz : Paid d 16 _ _ z (p.a 913 * A) := sol.state.z_one
  have he : Paid d 16 _ _ e ((p.x 1.122)⁻¹ * (p.a 913 * A / p.a 911)) := sol.error.z
  refine ⟨pulse z, strip_pulse hz.good, aboard_pulse z, hz.pulse.widen.weaken (by spend [ha]), ?_⟩
  rw [pulse_return hm hh hz.good he.good hv.good]
  · exact (integrate_fee he).pulse.strong.weaken (by spend [ha, hb])
  · simpa only [scene.a, scene.b, Pi.zero_apply, add_zero] using sol.euler

/-! ## Input prices -/

lemma center : Spot 16 (mark 70) Y 0 :=
  (Spot.center _).order (by decide)

lemma wind_fee (hh : TestWindR p sched h) :
    Paid rich 16 (mark 80) free (atPositions (run sched h) Y) (p.a 886) := by
  have e : Ambient p (run sched h) (p.a 859) :=
    ⟨good_run scene.ab (hh.regular.cxROn scene.pos), fun _ =>
      (hh.gevrey _ (clip_mem scene.ab _) _).shrink (by spend [])⟩
  exact (center.ambient e (mark_gap 70 80)).weaken (by spend [])

lemma wall_support (h : c.wall.In 0 u) : Keeps (mark 70) here u :=
  .ofHere (h.here wall_pos (by norm_num))

variable {π : R3 → R3}

abbrev film (π : R3 → R3) : Wind := fun _ => π

lemma entry_price (hu : Ball c 350 Entry.slot u A) (hw : c.wall.In 0 u) :
    Paid plain 16 (mark 70) here u A :=
  (((register_cost hu hw).slot (mark_le 2 70)).level 16).widen

lemma film_price (hi : Impulse c π) :
    Paid plain 16 (mark 70) here (film π) (p.a 899) :=
  entry_price hi.price hi.wall

/-! ## Three applications -/

/-- Rich finish via kernel velocity estimate: preserves a curl price. -/
lemma rich_approx (hi : Impulse c π) (hh : TestWindR p sched h) :
    ∃ n, Approx c f π h n ∧ Strong p 16 n (p.a 930) ∧ Strong p 12 (rot n) (p.a 930) := by
  have hp := film_price hi
  have hi' : Strip c (film π) := ⟨hp.good, hi.wall⟩
  have hrot : Paid plain 16 (mark 70) here (rot (film π)) (p.a 920) :=
    entry_price hi.curl hi'.rot.compact
  have hr : Paid rich 16 (mark 80) free (reading (film π) h) (p.a 921) :=
    ((wind_fee hh).add (center.velocity hrot (mark_gap 70 80))).weaken (by spend [])
  obtain ⟨n, hn, -, pn, err⟩ := correct hi' hh.regular hr (by spend [])
  refine ⟨film π + n, ⟨hi'.add hn, err⟩, (hp.strong.add pn.strong).weaken (by spend []), ?_⟩
  rw [hi'.good.rot_add hn.good]
  have price := pn.plus.curl.strong chart (mark 90).ok (by decide)
  exact ((hrot.strong.add price).order (by decide)).weaken (by spend [])

/-- Plain finish via kernel projection estimate: preserves low Ball price. -/
lemma plain_approx (hi : Impulse c π) (hh : TestWindR p sched h) (ha : Aboard c π) :
    ∃ n, Approx c f π h n ∧ (∀ t, Aboard c (n t)) ∧
      ∃ σ : Slot, σ.Ok ∧ Ball c 2 σ n (p.a 918) := by
  have hp := film_price hi
  have hi' : Strip c (film π) := ⟨hp.good, hi.wall⟩
  have hr : Paid plain 16 (mark 80) free (reading (film π) h) (p.a 900) :=
    ((wind_fee hh).base.add (center.projection hp (mark_gap 70 80))).weaken (by spend [])
  obtain ⟨n, hn, aboard, pn, err⟩ := correct hi' hh.regular hr (by spend [])
  refine ⟨film π + n, ⟨hi'.add hn, err⟩, fun t =>
    (Function.support_add ..).trans (union_subset ha (aboard t)), mark 90, (mark 90).ok, ?_⟩
  exact (((hp.slot (mark_le 70 90)).add pn).level 2).ball.weaken (by spend [])

variable {b F' g : Wind}

abbrev owed (π : R3 → R3) (F' b) := residual f b - source f π F'

lemma owed_price (hi : Impulse c π) (hr : Reelable f.a f.b (gust f F'))
    (hb : Rigorous sched c f (W p) π F' g b) (hs : Strip c b) :
    Strip c (owed π F' b) ∧ Paid plain 16 (mark 70) here (owed π F' b) ((W p) ^ 100)⁻¹ := by
  rw [owed, ← hs.deviation scene hr, scene.a, scene.b]
  have hw := (hb.compact.sub hi.wall).sub ((drive_kept scene F' b).prim sched.a sched.b)
  have hp := hb.residual
  rw [← mark_desk] at hp
  exact ⟨⟨hp.good chart, hw⟩, .ofBall (hp.order (by decide)) (wall_support hw)⟩

/-- Plain finish for a difference: upgrade polynomial residual to exponential. -/
lemma shadow_approx (hi : Impulse c π) (hh : TestWindR p sched h)
    (hF : CxRPer ∞ sched.L F' sched.I)
    (hcost : VX.SpaceCost sched c f 0 (F' - h) (VX.small (W p)))
    (hb : Rigorous sched c f (W p) π F' g b) :
    ∃ n, Approx c f π h n ∧ ∀ t x, ‖b t x - n t x‖ ≤ ((W p) ^ 60)⁻¹ := by
  have hs : Strip c b := ⟨hb.price.good chart, hb.compact⟩
  have hsky : Sky (F' - h) ((W p) ^ 1000)⁻¹ :=
    ⟨by spend [], by spend [], hF.sub hh.regular scene.pos, 0, hcost⟩
  let m := owed π F' b
  have hiF := reelable_gust scene hF
  obtain ⟨hm, hp⟩ := owed_price hi hiF hb hs
  have hr : Paid plain 16 (mark 80) free (reading m (F' - h)) ((W p) ^ 99)⁻¹ :=
    ((center.sky hsky (mark_gap 70 80)).base.add
      (center.projection hp (mark_gap 70 80))).weaken (by spend [])
  obtain ⟨n, hn, -, pn, err⟩ := correct hm hsky.regular hr (by spend [])
  refine ⟨b - (m + n), ⟨hs.sub (hm.add hn), ?_⟩, ?_⟩
  · have e : m + prim f.a f.b (gust f (F' - h)) = residual f b - source f π h := by
      rw [gust_sub,
        hiF.prim_sub (reelable_gust scene hh.regular) scene.woven.duration.le]
      unfold m owed source
      abel
    rw [e] at err
    rw [residual_sub scene hs (hm.add hn), sub_right_comm, ← neg_sub]
    exact err.neg
  · intro t x
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_cancel]
    exact (((hp.slot (mark_le 70 90)).add pn).val t x).trans (by spend [])

theorem shows : Shows sched c f :=
  ⟨rich_approx, plain_approx, shadow_approx⟩

end Hall

/-- Parametrices on a panel. -/
public theorem showPanel {p : CostBounds} [p.Ready] [KernelTheory]
    [KernelLaw p] [ThermalLaw p] [ReturnLaw p]
    {s} {c : Camera p} {f} (panel : Panel s c f) : Shows s c f := by
  let : RN.Hall :=
    ⟨p, c, f, s, inferInstance, panel.toStage, panel.coerces,
      inferInstance, inferInstance, inferInstance, inferInstance⟩
  exact shows

end I

/-!
## Upgrading approximate momenta to exact ones

Using:
* Picard stability on strips (`PM`), expensive;
* inviscid parametrices at priced **BRC** inputs (above), with exponentially
  small residuals;
* approximation of measurable wind inputs.

In particular values of the sharp momentum in BRC readouts
at **unit** input variations can be compared to the exact inviscid
answer, without having to make the Picard correction itself in
the packet algebra.
-/

open Set _root_.MeasureTheory Chamber
open ChamberPackets.VX (Schedule Movie Loadout)
open ChamberPackets.RN (Wind)
open scoped ContDiff FastVector
open Function Metric
open scoped FastPacket

variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff} (scene : RN.Model s c f)

/-! ## Sampling and small-set replacements -/

section

open Filter Limit

@[expose] public section

/-- Wind approximation criterion (modification set). -/
def Swap (s : Schedule) (δ : ℝ) (h g : Wind) : Prop :=
  ∃ S, MeasurableSet S ∧ S ⊆ s.I ∧ volume.real S ≤ δ ∧ EqOn h g (s.I \ S)

end

include scene

public lemma testWind [p.Ready] {g} (hg : TestWind p s g) :
    ∀ᶠ K in samples s.I, TestWindR p s (g ∘ peg K) := by
  filter_upwards [sample_of scene.ab, sample_cxRPer_infty scene.ab scene.pos hg.climate]
    with K hk hc using ⟨hc, fun _ ht => hg.gevrey _ (hk.time ht)⟩

omit scene

public lemma swap (g : Wind) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ K in samples s.I, Swap s δ g (g ∘ peg K) := by
  filter_upwards [sample_compact isCompact_Icc, sample_loss_real δ hd] with K hk hm
  refine ⟨s.I \ K, measurableSet_Icc.diff hk.1.measurableSet, sdiff_subset, hm.le, ?_⟩
  intro t ht
  have htK : t ∈ K := by_contra fun hn => ht.2 ⟨ht.1, hn⟩
  exact congrArg g (peg_eq htK).symm

end

/-! ## The free source through measurable primitive

It remains a good film (all orders, right continuous), and winds
agreeing off a small set yield close sources.
-/

section

include scene
variable [p.Ready]

variable {h g : Wind} {π : R3 → R3}

/-- Bounds at each order independent of the test wind. -/
lemma gust_bounds (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h, TestWind p s h → ∀ t ∈ s.I, JetBoundOn k 1 1 (gust f h t) univ D := by
  have hc : IsCompact c.work := isCompact_closedBall ..
  obtain ⟨_, hy⟩ := scene.moves.good.jet k 1 1 hc
  obtain ⟨_, hf⟩ := scene.moves.good_matrix.jet k 1 1 hc
  obtain ⟨_, hl⟩ := scene.launch.jet k 1 1 hc
  have inside := fun h (hh : TestWind p s h) t (ht : t ∈ s.I) =>
    ((hf t).clm_apply (((hh.gevrey t ht k).lower_unit 1 (by spend [])).comp_unit (hy t)
      (mapsTo_univ _ _))).bilin (crossCLM ℝ) (hl t)
  simp only [funext (gust_eq f _ _)]
  refine ⟨_, le_max_left .., fun h hh t ht =>
    ((inside h hh t ht).weaken (le_max_right ..)).global
      (closure_minimal ?_ hc.isClosed) (le_max_left ..)⟩
  intro x hx
  exact (launch_strip scene).work scene t (fun e => hx (by simp [e]))

lemma TestWind.free (hh : TestWind p s h) : Good (prim s.a s.b (gust f h)) := by
  refine Good.of_cxOn (f := fun t x => ∫ u in s.a..t, gust f h u x)
    (τ := clip s.a s.b) ?_ isCompact_uIcc (continuousOnR_of_continuousOn continuous_clip.continuousOn)
    (fun _ => Icc_subset_uIcc (clip_mem scene.ab _))
  refine cxOn_infty_iff.mpr fun k => SmoothIntegrand.cxOn_primitive ?_ left_mem_uIcc
  rw [uIoc_of_le scene.ab]
  obtain ⟨_, _, j⟩ := gust_bounds scene k
  apply SmoothIntegrand.mono_measure _ (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  exact smoothIntegrand_of_jetNorm_fd isOpen_univ one_pos
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    ((ae_restrict_mem measurableSet_Icc).mono (j h hh))
    (fun x _ => (hh.climate.gust_hist scene x).meas)

lemma source_strip (hh : TestWind p s h) (hπ : Impulse c π) :
    Strip c (source f π h) := by
  rw [source, scene.a, scene.b]
  exact (Strip.mk (hπ.price.good scene.ok) hπ.wall).add
    ⟨hh.free scene, (drive_kept scene _ _).prim _ _⟩

lemma source_stable (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {h g}, TestWind p s h → TestWind p s g → Swap s δ h g →
      ∀ π, Strong p k (source f π h - source f π g) ε := by
  obtain ⟨D, hD, j⟩ := gust_bounds scene (k + 1)
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε ((k + 2 : ℝ) * (D + D))
  refine ⟨_, hδ, @fun h g hh hg sw π => ⟨?_, fun t => ?_⟩⟩
  · rw [source, source, add_sub_add_left_eq_sub, scene.a, scene.b]
    exact (hh.free scene).sub (hg.free scene)
  obtain ⟨S, ms, hs, hv, he⟩ := sw
  let J := Ioc s.a (clip s.a s.b t)
  have sub : J ⊆ s.I := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (clip_mem scene.ab t).2)
  have fin : volume S < ⊤ := lt_of_le_of_lt (measure_mono hs) isCompact_Icc.measure_lt_top
  rw [source_sub scene hh.climate hg.climate, gust_sub, scene.a, scene.b]
  let v := gust f h - gust f g
  have eq : prim s.a s.b v t = fun x => ∫ u in J ∩ S, v u x := by
    funext x
    rw [prim, intervalIntegral.integral_of_le left_le_clip]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc inter_subset_left ?_
    rintro u ⟨hu, hn⟩
    simp [v, gust_eq, he (show u ∈ s.I \ S from ⟨sub hu, fun hs => hn ⟨hu, hs⟩⟩)]
  rw [eq]
  have jet := jetOn_integral (f := v) isOpen_univ one_pos
    (integrableOn_const (lt_of_le_of_lt (measure_mono inter_subset_right) fin).ne)
    ((ae_restrict_mem (measurableSet_Ioc.inter ms)).mono fun t ht =>
      (j h hh t (sub ht.1)).sub (j g hg t (sub ht.1)))
    (fun x _ => ((hh.climate.gust_hist scene x).meas.sub (hg.climate.gust_hist scene x).meas)
      |>.mono_measure (Measure.restrict_mono (inter_subset_left.trans sub) le_rfl))
  rw [setIntegral_const, smul_eq_mul] at jet
  refine ((jet.shrink (by spend [])).holder
    convex_univ (by constructor <;> norm_num) (by spend [])).weaken ?_
  rw [mul_right_comm _ _ δ, mul_assoc] at hsmall
  exact le_trans (by gcongr; exact (measureReal_mono inter_subset_right fin.ne).trans hv) hsmall.le

end

/-! ## The exact impulse solution -/

variable {π : R3 → R3} {h g m n : Wind}

include scene

lemma Played.aboard (hm : Played c f π h m) (ha : Aboard c π) (t) :
    Aboard c (m t) := by
  intro x hx
  by_contra e
  have hπ : π x = 0 := not_not.mp fun hn => e (ha hn)
  have hl : f.launch x = 0 :=
    not_not.mp fun hn => e (image_mono (scene.ok.cabins_mono zero_le_one) (scene.woven.support hn))
  exact hx (by rw [hm.eqn]; simp [hπ, prim, drive_eq, hl])

omit scene
variable [p.Ready]

lemma curl_strong {D} (hm : Strong p 16 m D) :
    Strong p 12 (RN.rot m) (p.V ^ 2 * D) := by
  refine ⟨hm.good.rot, fun t => ?_⟩
  exact ((((hm.sharp t).jetOn.order (show (12 + 1) + 1 ≤ _ by decide)).curl (by spend [])).holder
    convex_univ (by constructor <;> norm_num) (by spend [])).weaken
      (by rw [pdCost, max_self, Real.rpow_one]; push_cast; spend [hm.nonneg])

include scene
variable [KernelTheory] [Z.RatesCZ p]

lemma exact_play (hπ : Impulse c π) (hh : TestWind p s h) :
    Played c f π h (model c f π h) := by
  obtain ⟨m, hm, he⟩ := PM.solve scene (source_strip scene hh hπ)
  exact Classical.epsilon_spec
    ⟨_, played_of_eq scene hm (hh.climate.gust_reelable scene) he⟩

lemma Played.canonical (hm : Played c f π h m) : m = model c f π h := by
  have hn : Played c f π h (model c f π h) := Classical.epsilon_spec ⟨m, hm⟩
  exact PM.unique scene hm.strip hn.strip ((hm.eq scene).trans (hn.eq scene).symm)

lemma Played.causal (hm : Played c f π h m) (hn : Played c f π g n)
    {t} (ht : t ∈ s.I) (he : EqOn h g (Icc s.a t)) :
    m t = n t := by
  refine PM.localize scene hm.strip hn.strip ht ?_ (right_mem_Icc.mpr ht.1)
  rw [hm.eq scene, hn.eq scene, source, source]
  intro u hu
  rw [Pi.add_apply, Pi.add_apply, add_right_inj]
  funext x
  rw [scene.a, scene.b, prim_eq _ (Icc_subset_Icc_right ht.2 hu),
    prim_eq _ (Icc_subset_Icc_right ht.2 hu)]
  exact intervalIntegral.integral_congr fun v hv =>
    by rw [gust_eq, gust_eq, he (uIcc_subset_Icc (left_mem_Icc.mpr ht.1) hu hv)]

/-! ## Stability for modifications of the input wind -/

/-- Stability under replacement of test wind on small sets,
as needed to pass to the limit in the unit reading. -/
public lemma stays :
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {π h g m n},
    Played c f π h m → Played c f π g n →
    TestWind p s h → TestWind p s g → Swap s δ h g →
    ∀ t x, ‖wave s f m t x - wave s f n t x‖ ≤ ε := by
  intro ε he
  obtain ⟨δ, hδ, close⟩ := source_stable scene 16 (ε := ε / p.x 2) (by spend [he])
  refine ⟨_, hδ, @fun π h g m n hm hn hh hg sw t x => ?_⟩
  have strip := hm.strip.sub hn.strip
  have hd := PM.controls scene hm.strip hn.strip
    (by rw [hm.eq scene, hn.eq scene]
        exact close hh hg sw π)
  have hz : Sharp p 10 (zeta f (m - n) t) ε :=
    (strip.zeta_sharp scene (((curl_strong hd).sharp t).order (by decide))).weaken
      (by spend [he])
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox scene.pos x
  rw [← (hm.strip.wave_per scene t).per.perShift x k,
    ← (hn.strip.wave_per scene t).per.perShift x k,
    hm.strip.wave_box scene hk, hn.strip.wave_box scene hk]
  rw [zeta_sub scene hm.strip hn.strip] at hz
  exact hz.norm_le trivial

/-! ## Upgrade -/

lemma upgrade (hm : Played c f π h m) (hn : Strip c n)
    (herr : Strong p 16 (residual f n - source f π h) (p.x 1.119)⁻¹) :
    Strong p 16 (m - n) (p.x 1.118)⁻¹ := by
  have hd := PM.controls scene hn hm.strip
    (by rw [hm.eq scene]; exact herr)
  rw [← neg_sub]
  exact hd.neg.weaken (by spend [])

/-- If `b` in a sharper readout is within W⁻⁶⁰ through values of
an approximate strip, compare physical placements. -/
public lemma shadow_close (hm : Played c f π h m) (hn : I.Approx c f π h n)
    {b} (hb : Strip c b) (close : ∀ t x, ‖b t x - n t x‖ ≤ ((W p) ^ 60)⁻¹)
    (t y) :
    ‖Cargo.place f b t y - Cargo.place f m t y‖ ≤ ((W p) ^ 58)⁻¹ := by
  have hd := upgrade scene hm hn.toStrip (hn.error.weaken (by spend []))
  change ‖(Cargo.place f b - Cargo.place f m) t y‖ ≤ _
  rw [← place_sub]
  exact ((hb.sub hm.strip).place_bound scene (fun x =>
    (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (close t x)
      ((norm_sub_rev _ _).le.trans (hd.norm_le t x)))) y).trans (by spend [])

variable (iv : I.Shows s c f)

/- One nice input will do: use the smooth parametrix unchanged. -/
omit [KernelTheory] [Z.RatesCZ p] in
lemma sampled (hh : TestWind p s h) :
    ∃ g, TestWindR p s g ∧ ∀ {π n}, I.Approx c f π g n →
      Strong p 16 (residual f n - source f π h) (p.x 1.119)⁻¹ := by
  obtain ⟨_, hδ, close⟩ := source_stable scene 16 (ε := (p.x 1.12)⁻¹) (by spend [])
  obtain ⟨K, hg, S, ms, hs, hv, heq⟩ := ((testWind scene hh).and (swap h hδ)).exists
  refine ⟨_, hg, ?_⟩
  intro π n hn
  rw [← sub_add_sub_cancel (residual f n) (source f π (h ∘ Limit.peg K)) (source f π h)]
  exact (hn.error.add (close (hg.test scene.pos) hh ⟨S, ms, hs, hv, heq.symm⟩ π)).weaken
    (by spend [])

include iv
lemma controlled (hπ : Impulse c π) (hh : TestWind p s h)
    (hm : Played c f π h m) : Controlled c f π m := by
  obtain ⟨g, hg, fee⟩ := sampled scene hh
  obtain ⟨n, hn, sharp, rot⟩ := iv.curl hπ hg
  have diff := upgrade scene hm hn.toStrip (fee hn)
  have hm' : Strong p 11 m (p.a 931) := by
    rw [← sub_add_cancel m n]
    exact ((diff.add sharp).order (by decide)).weaken (by spend [])
  have curl : Strong p 11 (RN.rot m) (p.a 931) := by
    rw [← sub_add_cancel (RN.rot m) (RN.rot n), ← hm.good.rot_sub hn.good]
    exact (((curl_strong diff).add rot).order (by decide)).weaken (by spend [])
  exact ⟨fun t => ((hm'.sharp t).order (by decide)).weaken (by spend []),
    fun t => (hm.strip.place_sharp scene (hm'.sharp t)).weaken (by spend []),
    fun t => ((hm.strip.zeta_sharp scene (curl.sharp t)).order (by decide)).weaken (by spend []),
    hm.aboard scene⟩

/-- Manufacture the packet credentials. We work at a measurable model
input; sampling once gives us an exponentially good source match
and so a parametrix in the packet algebra already valid for that input.

To check that the parametrix has an admissible residual against a given
BRC proxy, we also need `source_error`: an estimate on the error
in the impulse source even when we measure the wind input only through
the spatial norm of a time primitive. -/
lemma replica (hπ : Impulse c π) (hh : TestWind p s h)
    (ha : Aboard c π) (hm : Played c f π h m) :
    ∃ n, Replica s c f π h m n := by
  obtain ⟨g, hg, fee⟩ := sampled scene hh
  obtain ⟨n, hn, support, price⟩ := iv.active hπ hg ha
  have diff := upgrade scene hm hn.toStrip (fee hn)
  refine ⟨n, fun t x => (diff.norm_le t x).trans (by spend []), fun t x => ?_, ?_⟩
  · change ‖(Cargo.place f m - Cargo.place f n) t x‖ ≤ _
    rw [← place_sub]
    exact ((hm.strip.sub hn.toStrip).place_bound scene (diff.norm_le t) x).trans (by spend [])
  · intro w j hj
    have hc := climate scene.pos hj.regular
    refine loaded scene (h := h) (by spend [hj.voucher.1]) hn.toStrip
      (fun t x => ((fee hn).norm_le t x).trans (by spend [hj.voucher.1, hj.voucher.2]))
      price (fun t => (support t).trans
        (image_mono (scene.ok.cabins_mono (by norm_num)))) hc hj.size ?_
    exact fun t x => ((norm_sub_rev _ _).le.trans
      (source_error scene hc hh.climate hj.close π t x))

/-- Exact models at the stated prices. -/
public lemma models : Models s c f where
  plays := exact_play scene
  controls hπ hh := controlled scene iv hπ hh (exact_play scene hπ hh)
  aboard hπ hh ha := replica scene iv hπ hh ha (exact_play scene hπ hh)
  whole hm _ _ hx := hm.strip.whole scene (hx.trans (by linarith [scene.pos]))
  canonical := Played.canonical scene
  causal hm hn _ ht := hm.causal scene hn ht
  add hm hn := hm.add scene hn
  smul r hm := hm.smul r
  zero := played_zero

end PressureFeedback.ChamberPersistence

end

end OAI.MathematicalPhysics.NavierStokes
