module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Device
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelTrace
import Mathlib.Topology.Order.AtTopBotIxx -- internal
import Mathlib.Analysis.SpecialFunctions.Pow.Integral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TimeMask -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcDomPow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Zoom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Emitter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import Mathlib.MeasureTheory.SpecificCodomains.Pi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Audio

-- internal

/-!
# Identifying kernels against emission packets ([V] I,K)

Accumulate all devices of one period. Each packet comes together
with a polar correction `h`. Schematically the forcing change, on
an emitting scene away from the axis, is packet minus the operator
applied to `h`. Here we represent this change by
a smooth compactly supported pulse. We verify its retarded readings
and unstable outputs are exactly as predicted by kernel integration.

Main result: `Ground.pulse` (end of file), yielding all identities of `KernelPulse`.
It completes the calculation set up in `Emitter`. In particular, for
a single emitter and listener, `Audience.identity` is

   reading of burst + sound of filtered correction
        = reading of shot + reading of noise.

(In this formula burst is that emitter's smooth pulse; "reading" is
applied to a forcing, "sound" to a solution correction; shot is a
filtered emission packet and noise an error. The filtering in shot and
correction makes the relevant readings/sounds well-defined. See there
also for the audience geometry.)

* First we prove the kernel formula: the reading of the shot
  converges to a payment against the kernel, and that of noise to 0.
  See `Audience.shot_limit`, `Audience.noise_limit`, `Audience.result`.
* We then add up over devices and obtain all pulse identities.

Distinct terminology: here "pulse" is the forcing packet representative,
as opposed to the pulse terminology in the Tail construction.
Likewise `Emitter` here denotes `Second.Kernel.Emitter` (not `Second.Tail.Emitter`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

noncomputable section

open ER Kernel Veil Control MeasureTheory Weak
variable {c : Source.Config} {j : Job c}

/-- Integrated input from the emissions of one period. -/
@[expose] public def pay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : Signal j) (n : ℕ) (test : Port → E) : E :=
  ∑ i, ∫ t : ℝ, ∫ d,
    Z i n (X.cons t d) • test (.onAxis (j.beam i).a (X.cons t d)) ∂area 3

/-- Pulse identities. `F` is the lab forcing change; `φ` is the pulse,
in aligned acceleration coordinates. -/
public structure KernelPulse (Z : Signal j) (h : j.Id → ℤ → TenF) (F : TenF) (n : ℕ)
    (φ : TenF) : Prop where
  test : Test j.root.clear φ
  slot (x) : φ x ≠ 0 → x 0 ∈ Set.Ioo 0 j.root.L
  change (x) : x ∈ j.arena → x 0 ∈ Set.Icc 0 j.root.L →
    φ x = pullTen j.base.phi F (j.echo n x)
  output : j.root.orbit.retU (pullTen j.base.psi φ) = pay Z n j.root.B
  readings (i : j.Id) (l) : l ∈ Labels (j.beam i).o (2*j.w) →
    let q := Port.onAxis (j.beam i).a l
    IntegrableOn (rate j.G (h i n) q) (Set.Iic q.time) ∧
    j.root.orbit.retReading (pullTen j.base.psi φ) q + reading j.G (h i n) q =
      pay Z n (fun p => j.root.K p q) ∧
    ∀ k : ℤ, 0 < k →
      let q' := q.shift (k*j.root.L)
      j.root.orbit.retReading (pullTen j.base.psi φ) q' -
        j.root.C q' (pay Z n j.root.B) =
        pay Z n (fun p => j.root.diffuse p q')

-- begin internal

section

/-!
## Packet limit

With fixed receiver-ball shutter, pass the ray integrals through the
regularized adjoint limits, at the same time removing the axis-tube
pinch. Then remove the ball, using a short-delay zoom bound. This
allows the ray orderings, in particular at zero delay, to be handled
by ordinary dominated convergence.

Then estimate the residual error of both cutoffs on the forcing
side. There is an integrable singular symbol estimate off the axis,
so where the adjoint fields are microlocally smooth, absolute
integration suffices. The delicate term, in a ball about the receiver,
uses `Zoom.Model`: after scaling the integrable singularity is used
only in a neighborhood of a compact timelike line segment (missing
the origin), where again the microlocal test ensures uniform smooth
bounds; elsewhere we can use ordinary distribution bounds.

The result for each member of the audience is `Audience.result`.
-/

open Set Filter Topology
open scoped Accelerate

namespace Emitter

variable {e : Emitter j} {m : j.root.Listener} {q : Port} {x : Pt}

/-! ### Shot limit

By shot transform, reading of shot = limit as tick n goes to ∞
of the emitting-label integral of signal × chord (prelimit ray integral),
with chord having the "full" weight shutter × pinch × stop.

* With just shutter (receiver ball removed) and its radius parameter
  ε fixed, `local_shutter`: good limit and locally uniform bound.
* `full_cv`, `full_bd`: same with full weight if simultaneously take
  n → ∞ and shrink axis tube. `fixed`: pass through label integral.
* `view_limit` and `view_local` then allow ε → 0.

The radius ε is taken small, the tube radius ρ then as small as necessary
(filter `limits`). Shutter is trivial if listener not "here".
-/

/-- Limit in tick n of weighted prelimit ray integral (if it exists). -/
abbrev heat (e : Emitter j) (m : j.root.Listener) (q : Port) (w : Pt → ℝ) (x : Pt) :=
  wlim (e.chord m q w x)

abbrev seqn {X : Type} (n : ℕ) (u : 𝒲 X) := Weak.seq u n

lemma arc {I : Type} {l : Filter I} (P : Pt → ℝ → I → Prop)
    (h : ∀ t ∈ Icc (x 0) e.b.hi, ∀ᶠ z in 𝓝 (x, t) ×ˢ l, P z.1.1 z.1.2 z.2) :
    ∀ᶠ z in 𝓝 x ×ˢ l, ∀ t ∈ Icc (z.1 0) e.b.hi, P z.1 t z.2 := by
  let K := Icc (x 0 - 1) e.b.hi
  have hK : ∀ᶠ z in 𝓝 x ×ˢ l, ∀ t ∈ K, z.1 0 ≤ t → P z.1 t z.2 := by
    apply Zoom.compact_uniform isCompact_Icc
    intro t ht
    rcases le_or_gt (x 0) t with hl | hl
    · exact ((((tendsto_fst.comp tendsto_snd).prodMk_nhds tendsto_fst).prodMk
        (tendsto_snd.comp tendsto_snd)).eventually (h t ⟨hl, ht.2⟩)).mono (fun _ hp _ => hp)
    · filter_upwards [tendsto_fst.eventually_lt
        ((continuous_apply _).continuousAt.tendsto.comp (tendsto_fst.comp tendsto_snd)) hl]
        with z hz ht
      exact (hz.not_ge ht).elim
  filter_upwards [hK, tendsto_fst.eventually ((continuous_apply _).continuousAt.eventually
    (lt_mem_nhds (sub_lt_self _ zero_lt_one)))] with z hz h t ht
  exact hz _ ⟨(le_of_lt h).trans ht.1, ht.2⟩ ht.1

lemma chord_seq (n) (w) :
    seqn n (e.chord m q w x) =
      ∫ t in Icc (x 0) e.b.hi, seqn n (e.note m q w (x, t)) := rfl

lemma chord_eq (hx : Label x) (w) :
    (fun [Tick] => e.chord m q w x) =
      (fun [Tick] => j.root.tap (m.field q) (e.port x) e.b.hi
        (fun t => w ((e.port x).hit j.root.glass t))) := by
  funext
  exact e.chord_tap _ _ hx _

variable [c.Ready]

namespace Audience

variable (ha : e.Audience m q)
include ha

-- Ray restriction is regular if direct receiver isn't simultaneous:
-- no conormal contact. Use also regularity of the limiting value.

lemma regular (hx : x ∈ e.wide) (hn : m = none → x 0 ≠ q.time) (w : Pt → ℝ)
    (hw : ∀ y, CAt ⊤ w y) :
    Tendsto (fun n => seqn n (e.chord m q w x)) atTop (𝓝 (e.heat m q w x)) ∧
    ∃ C, ∀ᶠ y in 𝓝[e.wide] x, |e.heat m q w y| ≤ C ∧
      ∀ n, |seqn n (e.chord m q w y)| ≤ C := by
  let g (z : (Port × Port) × ℝ) := w (z.1.1.hit j.root.glass z.2)
  have hg : ∀ t ∈ Icc (e.port x).time e.b.hi, ∀ᶠ z in 𝓝 ((e.port x, q), t), CAt ⊤ g z := by
    intro t ht
    let r (z : (Port × Port) × ℝ) := (z.1.1, z.2)
    have hr (z) : CAt ⊤ r z :=
      (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    filter_upwards [(hr ((e.port x, q), t)).continuousAt.eventually (e.flight hx ht.2).near]
      with z hz
    have h₁ := hz.hitQ.1.comp z (hr z)
    exact (hw _).comp z h₁
  have h := e.relay.tap_regular ha.allow (e.outlet hx) (ha.clear hx hn) (e.exit hx) g hg
    (fun hm hc => (ha.contact hx hn hm hc).elim)
  constructor
  · unfold heat
    rw [chord_eq hx.1]
    exact h.tendsto ()
  · obtain ⟨C, hC⟩ := uniform_bd h.uniform
    obtain ⟨D, hD⟩ := uniform_bd h.limit
    refine ⟨max C D, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (((e.port_reg hx).continuousAt.prodMk continuousAt_const).eventually (hC.and hD)).filter_mono
        nhdsWithin_le_nhds] with y hy h
    rw [heat, chord_eq hy.1]
    exact ⟨(h.2 ()).trans (le_max_right ..), fun n => (h.1 ((), n)).trans (le_max_left ..)⟩

-- Direct receiver, here and with emission no earlier than reception.
-- Prelimit field vanishes after reception (locally eventually), and
-- shutter near reception; this handles even simultaneous reception.

lemma late (hx : x ∈ e.wide) (hh : e.Here m q) (ht : q.time ≤ x 0) (ε) :
    ∀ᶠ z in 𝓝 x ×ˢ atTop, seqn z.2 (e.chord m q (e.shutter m q ε) z.1) = 0 := by
  have h : ∀ᶠ z in 𝓝 x ×ˢ atTop, ∀ t ∈ Icc (z.1 0) e.b.hi,
      seqn z.2 (e.note m q (e.shutter m q ε) (z.1, t)) = 0 := by
    refine arc (fun x t n => seqn n (e.note m q (e.shutter m q ε) (x, t)) = 0) fun t hu => ?_
    have hf := (e.fire_reg hx hu.2).continuousAt
    rcases (ht.trans hu.1).lt_or_eq with hn | hn
    · have hz := e.relay.zero ha.allow (e.fire_clear hx hu.2)
        (Or.inr ⟨hh.1, (e.fire_time x t).symm ▸ hn⟩)
      filter_upwards [((hf.tendsto.comp tendsto_fst).prodMk tendsto_snd).eventually hz]
        with z hz
      let : Tick := ⟨z.2⟩
      change m.field q (e.fire z.1.1 z.1.2) = 0 at hz
      change e.note _ _ _ _ = 0
      rw [note, hz, zero_dotProduct, mul_zero]
    · have he : e.fire x t = q.1 := by
        have ht' : t = x 0 := le_antisymm (hn ▸ ht) hu.1
        rw [ht', e.fire_self hx, hh.pos, hn, ht']
      filter_upwards [tendsto_fst.eventually (hf.eventually
        (show _ from he.symm ▸ e.shutter_center m q hh ε))] with z hz
      let : Tick := ⟨z.2⟩
      change e.note _ _ _ _ = 0
      change e.shutter m q ε (e.fire z.1.1 z.1.2) = 0 at hz
      rw [note, hz, zero_mul]
  filter_upwards [h] with z hz
  rw [chord_seq]
  exact setIntegral_eq_zero_of_forall_eq_zero hz

lemma late_heat (hx : x ∈ e.wide) (hh : e.Here m q) (ht : q.time ≤ x 0) (ε) :
    e.heat m q (e.shutter m q ε) x = 0 :=
  wlim_eq (tendsto_nhds_of_eventually_eq
    ((tendsto_const_nhds.prodMk tendsto_id).eventually (ha.late hx hh ht ε)))

lemma local_shutter (hx : x ∈ e.wide) (ε) :
    Tendsto (fun n => seqn n (e.chord m q (e.shutter m q ε) x)) atTop
      (𝓝 (e.heat m q (e.shutter m q ε) x)) ∧
    ∃ C, ∀ᶠ z in 𝓝[e.wide] x ×ˢ atTop, |seqn z.2 (e.chord m q (e.shutter m q ε) z.1)| ≤ C := by
  by_cases hn : m = none → x 0 ≠ q.time
  · obtain ⟨ht, C, hC⟩ := ha.regular hx hn _ (e.shutter_reg m q ε)
    exact ⟨ht, C, (tendsto_fst.eventually hC).mono fun _ h => h.2 _⟩
  push Not at hn
  have hh := ha.here hn.1 (hn.2 ▸ labels_time hx)
  have ht := ha.late hx hh hn.2.ge ε
  rw [ha.late_heat hx hh hn.2.ge ε]
  refine ⟨tendsto_nhds_of_eventually_eq ((tendsto_const_nhds.prodMk tendsto_id).eventually ht),
    0, ?_⟩
  filter_upwards [ht.filter_mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl)] with z hz
  rw [hz, abs_zero]

end Audience

def dCost : ℝ := ‖dotCLM IdS‖

lemma dCost_nonneg : 0 ≤ dCost := norm_nonneg (dotCLM IdS)

lemma dot_bd {u v : Ten ℝ} {C D : ℝ} (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ D) :
    |u ⬝ᵥ v| ≤ dCost * C * D := by
  have h := (norm_nonneg _).trans hu
  exact ((dotCLM IdS).le_opNorm₂ u v).trans (by unfold dCost; gcongr)

/-- Joint limit: axis tube shrinking and field regularization. -/
abbrev joint := small ×ˢ (atTop : Filter ℕ)

-- Effect on ray integrand of pinch (axis tube) and terminal taper.
-- Pinch is safe: where shrinking to axis, either near receiver (shutter off)
-- or field locally bounded. Also pinch region collapses to ray start.
-- Taper invisible because field won't see past arena.

def diff (e : Emitter j) (m : j.root.Listener) (q : Port) (ε : ℝ)
    (s : ℝ × ℕ) (z : Pt × ℝ) :=
  seqn s.2 (e.note m q (e.full m q (ε, s.1)) z) - seqn s.2 (e.note m q (e.shutter m q ε) z)

omit [c.Ready] in
lemma diff_formula (ε s z) :
    let y := e.fire z.1 z.2
    e.diff m q ε s z = e.shutter m q ε y * (e.pinch s.1 y * e.stop.val y - 1) *
      (seqn s.2 (m.field q y) ⬝ᵥ j.root.beam (e.port z.1) z.2) := by
  simp only [diff, note, full, seqn, Weak.seq, film, Pi.mul_apply]
  ring

namespace Audience

variable (ha : e.Audience m q) (ε : ℝ)
include ha

lemma diff_away {z : Pt × ℝ} (hz : z ∈ e.rays)
    (hn : e.fire z.1 z.2 ∉ e.strip) :
    ∀ᶠ v in 𝓝 z ×ˢ joint, e.diff m q ε v.2 v.1 = 0 := by
  have hw := e.near_wide hz.1
  have hf := (e.fire_reg hw hz.2.2).continuousAt
  by_cases hm : e.fire z.1 z.2 ∈ j.arena
  · filter_upwards [((hf.tendsto.comp tendsto_fst).prodMk (tendsto_fst.comp tendsto_snd)).eventually
      (e.pinch_away hn), (hf.tendsto.comp tendsto_fst).eventually
        (e.stop.one (subset_closure hm))] with v hp hs
    have hp' : e.pinch v.2.1 (e.fire v.1.1 v.1.2) = 1 := hp.eq_of_nhds
    change e.stop.val (e.fire v.1.1 v.1.2) = 1 at hs
    rw [diff_formula, hp', hs, one_mul, sub_self, mul_zero, zero_mul]
  · have hz' := e.relay.zero ha.allow (e.fire_clear hw hz.2.2)
      (Or.inl (e.gone hw hz.2.2 hm))
    filter_upwards [((hf.tendsto.comp tendsto_fst).prodMk (tendsto_snd.comp tendsto_snd)).eventually
      hz'] with v h
    change seqn v.2.2 (m.field q (e.fire v.1.1 v.1.2)) = 0 at h
    rw [diff_formula, h, zero_dotProduct, mul_zero]

lemma diff_local {z : Pt × ℝ} (hz : z ∈ e.rays) :
    ∃ C, ∀ᶠ v in 𝓝 z ×ˢ joint, |e.diff m q ε v.2 v.1| ≤ C := by
  by_cases hn : e.fire z.1 z.2 ∈ e.strip
  swap
  · exact ⟨0, (ha.diff_away ε hz hn).mono fun _ h => by rw [h, abs_zero]⟩
  have hw := e.near_wide hz.1
  have hf := (e.fire_reg hw hz.2.2).continuousAt
  by_cases hh : e.Here m q ∧ e.fire z.1 z.2 = q.1
  · refine ⟨0, ?_⟩
    have hs := e.shutter_center m q hh.1 ε
    rw [← hh.2] at hs
    filter_upwards [tendsto_fst.eventually (hf.eventually hs)] with v hv
    change e.shutter m q ε (e.fire v.1.1 v.1.2) = 0 at hv
    rw [diff_formula, hv, zero_mul, zero_mul, abs_zero]
  obtain ⟨t, ht, he⟩ := hn
  obtain ⟨C, hC⟩ := ha.field_bd
    (le_trans ht e.desk32)
    (fun h he' => hh ⟨h, he.symm.trans he'⟩)
  rw [he] at hC
  let D := ‖j.root.beam (e.port z.1) z.2‖ + 1
  refine ⟨dCost*C*D, ?_⟩
  filter_upwards [tendsto_fst.eventually (hf.eventually hC),
    tendsto_fst.eventually ((beam_reg hw hz.2).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _)))] with v hu hv
  let y := e.fire v.1.1 v.1.2
  have hg := mul_range (e.shutter_range m q ε y)
    (complement_range (mul_range (e.pinch_range v.2.1 y) (e.stop.range y)))
  rw [diff_formula, abs_mul, ← neg_sub 1, mul_neg, abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg hg.1).le.trans hg.2)).trans
    (dot_bd (@hu ⟨v.2.2⟩) (le_of_lt hv))

lemma diff_bd : ∃ C > 0, ∀ᶠ s in joint, ∀ z ∈ e.rays, |e.diff m q ε s z| ≤ C :=
  compact_bd _ e.rays_compact (fun h _ _ h' => le_trans h' h) fun _ hz => by
    obtain ⟨C, hC⟩ := ha.diff_local ε hz
    exact ⟨C, hC.filter_mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl)⟩

lemma diff_int (hx : x ∈ e.near) (s : ℝ × ℕ) :
    IntegrableOn (fun t => e.diff m q ε s (x, t)) (Icc (x 0) e.b.hi) ∧
    (∫ t in Icc (x 0) e.b.hi, e.diff m q ε s (x, t)) =
      seqn s.2 (e.chord m q (e.full m q (ε, s.1)) x) -
        seqn s.2 (e.chord m q (e.shutter m q ε) x) := by
  let : Tick := ⟨s.2⟩
  have h := ha.note_int (e.near_wide hx) (continuous_iff_continuousAt.mpr
    fun _ => (e.full_reg m q (ε, s.1) _).continuousAt)
  have g := ha.note_int (e.near_wide hx) (continuous_iff_continuousAt.mpr
    fun _ => (e.shutter_reg m q ε _).continuousAt)
  exact ⟨h.sub g, integral_sub h g⟩

lemma full_cv (hx : x ∈ e.near) :
    Tendsto (fun s => seqn s.2 (e.chord m q (e.full m q (ε, s.1)) x)) joint
      (𝓝 (e.heat m q (e.shutter m q ε) x)) := by
  have hd : Tendsto (fun s => ∫ t in Icc (x 0) e.b.hi, e.diff m q ε s (x, t)) joint (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := ha.diff_bd ε
    rw [← integral_zero (μ := volume.restrict (Icc (x 0) e.b.hi)) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun s => (ha.diff_int ε hx s).1.aestronglyMeasurable)
      (hC.mono fun _ h => (ae_restrict_mem measurableSet_Icc).mono fun _ ht => h _ ⟨hx, ht⟩)
      (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (x 0))] with t ht hn
    have hz := ha.diff_away (z := (x, t)) ε ⟨hx, ht⟩
      (e.fire_not_line (e.near_wide hx) ht.2 hn e.desk32)
    exact tendsto_nhds_of_eventually_eq ((tendsto_const_nhds.prodMk tendsto_id).eventually hz)
  simp_rw [fun s => (ha.diff_int ε hx s).2] at hd
  have h := hd.add ((ha.local_shutter (e.near_wide hx) ε).1.comp tendsto_snd)
  simpa [Function.comp_def] using h

lemma full_bd : ∃ C, ∀ᶠ s in joint, ∀ x ∈ e.near,
    |seqn s.2 (e.chord m q (e.full m q (ε, s.1)) x)| ≤ C := by
  obtain ⟨C, hC, h⟩ := ha.diff_bd ε
  obtain ⟨D, _, g⟩ := compact_bd
    (fun D x n => |seqn n (e.chord m q (e.shutter m q ε) x)| ≤ D)
    (labels_compact ..) (fun h _ _ h' => le_trans h' h) (fun _ hx => (ha.local_shutter hx ε).2)
  refine ⟨C * volume.real (Icc 0 e.b.hi) + D, ?_⟩
  filter_upwards [h, tendsto_snd.eventually g] with s hs gs x hx
  have hw := e.near_wide hx
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Icc (x 0) e.b.hi) (f := fun t => e.diff m q ε s (x, t))
    measure_Icc_lt_top (fun _ ht => hs _ ⟨hx, ht⟩)
  rw [(ha.diff_int ε hx s).2] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (h.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (Icc_subset_Icc_left (e.positive hw).le) measure_Icc_lt_top.ne) hC.le))
    (gs x hw))

end Audience

abbrev bag (e : Emitter j) := tags.restrict e.near

omit [c.Ready] in
lemma bag_mem : ∀ᵐ x ∂e.bag, x ∈ e.near :=
  ae_restrict_mem (labels_compact ..).measurableSet

/- Weighted dominated convergence on the label patch, including
integrability of the target. -/

omit [c.Ready] in
lemma pass {I : Type} {l : Filter I} [l.IsCountablyGenerated] [l.NeBot]
    {F : I → Pt → ℝ} {G : Pt → ℝ}
    (hf : ∀ i, Integrable (fun x => e.z x * F i x) e.bag)
    (hg : ∀ᵐ x ∂e.bag, Tendsto (fun i => F i x) l (𝓝 (G x)))
    (hb : ∃ C, ∀ᶠ i in l, ∀ x ∈ e.near, |F i x| ≤ C) :
    Integrable (fun x => e.z x * G x) e.bag ∧
    Tendsto (fun i => ∫ x, e.z x * F i x ∂e.bag) l (𝓝 (∫ x, e.z x * G x ∂e.bag)) := by
  obtain ⟨C, hC⟩ := hb
  have h : Integrable (fun x => ‖e.z x‖ * C) e.bag :=
    ContinuousOn.integrableOn_compact (labels_compact ..)
      fun x hx => ((e.smooth x hx.1).continuousAt.norm.mul continuousAt_const).continuousWithinAt
  have hcv : ∀ᵐ x ∂e.bag, Tendsto (fun i => e.z x * F i x) l (𝓝 (e.z x * G x)) :=
    hg.mono fun x hx => tendsto_const_nhds.mul hx
  have hm := fun i => (hf i).aestronglyMeasurable
  have hb (x) {y : ℝ} (hy : |y| ≤ C) : ‖e.z x * y‖ ≤ ‖e.z x‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  refine ⟨h.mono' (aestronglyMeasurable_of_tendsto_ae l hm hcv) ?_,
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
      (hC.mono fun _ hi => bag_mem.mono fun _ hx => hb _ (hi _ hx)) h hcv⟩
  filter_upwards [hg, bag_mem] with x g hx
  exact hb x (le_of_tendsto g.abs (hC.mono fun _ hi => hi _ hx))

lemma through_product {X Y : Type} {l : Filter X} {k : Filter Y} [k.NeBot]
    {f : X × Y → ℝ} {g : X → ℝ} {a : ℝ}
    (h : Tendsto f (l ×ˢ k) (𝓝 a))
    (hg : ∀ x, Tendsto (fun y => f (x, y)) k (𝓝 (g x))) :
    Tendsto g l (𝓝 a) := by
  apply (closed_nhds_basis a).tendsto_right_iff.mpr
  intro s hs
  have h' : ∀ᶠ z in l ×ˢ k, f z ∈ s := h hs.1
  exact h'.curry.mono fun x hx => hs.2.mem_of_tendsto (hg x) hx

-- Setup for using the short-delay zoom bound on the shutter-weighted chord.

def shape : Zoom.Same.Shape :=
  ⟨(hole Pt).val, fun _ _ => (hole Pt).reg _,
    fun _ h => ((hole Pt).one (le_trans (by norm_num) h)).self_of_nhds⟩

omit [c.Ready] in
lemma seed (e : Emitter j) {y : Pt} (hx : x ∈ e.wide) (hy : y ∈ e.wide) (ht : x 0 = y 0) :
    Zoom.Same.Seed j.root e.R e.a (x, y) := by
  refine ⟨e.good, e.hv.lobby, ht, e.beam.launch hx, ?_, e.outlet hx, (e.hv.ordinary _ _ hy).1⟩
  change ang (X.tail x) ≠ -ang (X.tail y)
  rw [ang_of_mem hx.1, ang_of_mem hy.1]
  intro he
  have h : ‖X.tail x - X.tail y‖ ≤ 32*j.w + 32*j.w :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (labels_iff.1 hx).2.2 (by rw [norm_sub_rev]; exact (labels_iff.1 hy).2.2))
  rw [norm_sub_rev, he, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hl := len_le_double (X.tail y)
  rw [show len (X.tail y) = 1 from hy.1] at hl
  linarith only [h, hl, e.hv.narrow, e.hv.small]

/-- Chord limit with only shutter. -/
abbrev view (e : Emitter j) (m : j.root.Listener) (q : Port) (ε : ℝ) :=
  e.heat m q (e.shutter m q ε)

namespace Audience

variable (ha : e.Audience m q)
include ha

lemma fixed (ε : ℝ) :
    Integrable (fun x => e.z x * e.view m q ε x) e.bag ∧
    Tendsto (fun ρ => m.read q (e.shot m q (ε, ρ))) small
      (𝓝 (∫ x, e.z x * e.view m q ε x ∂e.bag)) := by
  obtain ⟨h, g⟩ := pass (l := joint)
    (F := fun s x => seqn s.2 (e.chord m q (e.full m q (ε, s.1)) x))
    (fun s => by
      let : Tick := ⟨s.2⟩
      exact (ha.shot_transform (ε, s.1)).1)
    (bag_mem.mono fun _ => ha.full_cv ε) (ha.full_bd ε)
  refine ⟨h, through_product g (fun ρ => ?_)⟩
  refine (e.relay.tends ha.allow (e.shot_test m q (ε, ρ))).congr (fun n => ?_)
  let : Tick := ⟨n⟩
  exact (ha.shot_transform (ε, ρ)).2

omit [c.Ready] ha in
lemma remove (hx : x ∈ e.wide) (hn : m = none → x 0 ≠ q.time) :
    ∀ᶠ z in 𝓝 x ×ˢ small, e.view m q z.2 z.1 = e.heat m q (fun _ => 1) z.1 := by
  have h := arc (x := x) (l := small)
    (fun y t ε => e.shutter m q ε (e.fire y t) = 1)
    (fun t ht =>
      let g := e.shutter_away m q (fun hh => hh.avoid hx ht.2 (hn hh.1))
      ((((e.fire_reg hx ht.2).continuousAt.tendsto.comp tendsto_fst).prodMk
        tendsto_snd).eventually g).mono fun _ hg => hg.eq_of_nhds)
  filter_upwards [h] with z hz
  unfold view heat
  congr 1
  funext
  exact setIntegral_congr_fun measurableSet_Icc <| fun t ht => by
    rw [note, note, hz t ht]

lemma view_limit (hx : x ∈ e.wide) (hn : m = none → x 0 ≠ q.time) :
    Tendsto (fun ε => e.view m q ε x) small (𝓝 (m.kernel (e.port x) q)) := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually (remove hx hn)]
    with ε h
  refine h.trans ?_
  rw [heat, chord_eq hx.1]
  exact e.relay.tap_kernel ha.allow (e.outlet hx) (ha.clear hx hn) (e.exit hx) (ha.contact hx hn)

-- Local domination as ε → 0: around simultaneous reception we use
-- late vanishing and (on the other side) the short-delay zoom bound on
-- tap, which allows the scaled shutter as weight.

lemma view_local (hx : x ∈ e.wide) :
    ∃ C, ∀ᶠ z in 𝓝[e.wide] x ×ˢ small, |e.view m q z.2 z.1| ≤ C := by
  by_cases hn : m = none → x 0 ≠ q.time
  · obtain ⟨C, hC⟩ := (ha.regular hx hn _ (fun _ => contDiffAt_const (c := 1))).2
    refine ⟨C, ?_⟩
    filter_upwards [(remove hx hn).filter_mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl),
      tendsto_fst.eventually hC] with z he h
    exact he ▸ h.1
  push Not at hn
  obtain ⟨rfl, y, hy, rfl⟩ := ha.here hn.1 (hn.2 ▸ labels_time hx)
  have hh : e.Here j.root.direct (e.port y) := ⟨rfl, y, hy, rfl⟩
  obtain ⟨C, hC⟩ := (e.seed hx (e.desk_wide hy) (hn.2.trans (e.time y))).bound (e.exit hx) shape
  refine ⟨max C 0, ?_⟩
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually self_mem_nhdsWithin,
    ((tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds).eventually hC]
    with z hz hε h
  rw [view]
  rcases lt_or_ge (z.1 0) (e.port y).time with ht | ht
  · rw [heat, chord_eq hz.1, shutter, ite_eq_left hh]
    exact (h (sub_pos.mpr (ht.trans_eq (e.time y))) z.2 hε).trans (le_max_left ..)
  · rw [ha.late_heat hz hh ht, abs_zero]
    exact le_max_right ..

lemma shot_limit :
    Integrable (fun x => e.z x * m.kernel (e.port x) q) e.bag ∧
    Tendsto (fun r => m.read q (e.shot m q r)) limits
      (𝓝 (∫ x, e.z x * m.kernel (e.port x) q ∂e.bag)) := by
  have ae : ∀ᵐ x ∂e.bag, x 0 ≠ q.time :=
    ae_restrict_of_ae ((Measure.quasiMeasurePreserving_fst.comp
      (areaT_uncons _).quasiMeasurePreserving).ae
      (Measure.ae_ne volume q.time))
  obtain ⟨C, _, hC⟩ := compact_bd
    (fun C x ε => |e.view m q ε x| ≤ C)
    (labels_compact ..) (fun h _ _ h' => le_trans h' h) (fun _ => ha.view_local)
  obtain ⟨h, g⟩ := pass (fun ε => (ha.fixed ε).1)
    ((bag_mem.and ae).mono fun _ hx => ha.view_limit (e.near_wide hx.1) (fun _ => hx.2))
    ⟨C, hC.mono fun _ hi _ hx => hi _ (e.near_wide hx)⟩
  refine ⟨h, (nhds_basis_opens _).tendsto_right_iff.mpr (fun s hs => ?_)⟩
  rw [limits, eventually_curry_iff]
  filter_upwards [g.eventually (hs.2.mem_nhds hs.1)] with ε hε
  exact (ha.fixed ε).2.eventually (hs.2.mem_nhds hε)

end Audience

/-! ### Singular estimate for the noise

Think of d as distance to the axis; in practice we use
the spatial gap from an extended worldline. `h_fast`, `film_fast`
bound correction h (order -1/2) and cutoff (order 0), including
derivatives at cost 1/d. Noise is then order -5/2, spatially
integrable. We'll also use this with d = ε when zooming about
the receiver away from the scaled worldline. In the center of the
zoom (where the shutter cuts out the emission), the noise is even
just a fixed smooth germ; there we'll take d = ε as well. -/

section

omit [c.Ready]

open Gauge

/-- Pace: bounded positive length; usually tested up to constant
times the gap. -/
structure Pace (d : ℋ ℝ) : Prop where
  pos : Ev (0 < d)
  bd : ordinary.Dom d 1

variable {d : ℋ ℝ}

lemma Pace.ne (hd : Pace d) : Ev (d ≠ 0) := hd.pos.mono fun h => h.ne'

lemma Pace.inv (hd : Pace d) : ordinary.Dom (1 : ℋ ℝ) d⁻¹ := by
  simpa using hd.bd.inv_real hd.ne

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Fast (d : ℋ ℝ) (f : ℋ (Pt → V)) (x : ℋ Pt) (a : ℋ ℝ) :=
  ordinary.Sym ⊤ f x (fun _ => d⁻¹) a

-- Cutting out v ≈ 0 at scale r. Where cutoff is active
-- we need r ≥ const × d, so rescaled input has right bounds.

lemma hole_fast [FiniteDimensional ℝ V] {v : ℋ (Pt → V)} {y : ℋ Pt}
    (hd : Pace d) (hv : ordinary.Sym ⊤ v y 1 1) (hl : ordinary.Dom d ‖v y‖)
    {r : ℋ ℝ} (hr : Ev (0 < r)) :
    Fast d (fun x => (hole V).val (r⁻¹ • v x)) y 1 := by
  have hc := hv.uc.continuous
  by_cases h : Ev (‖r⁻¹ • v y‖ ≤ 1)
  swap
  · refine (Sym.fixed (1 : ℝ)).congr ?_
    have hn : Ev (¬ ‖r⁻¹ • v y‖ ≤ 1) := Ev.not_iff.mpr h
    exact (hn.and hc).mono fun H => (continuousAt_const.smul H.2).eventually
      ((hole V).one (le_trans (by norm_num) (le_of_not_ge H.1)))
  have hl' : ordinary.Dom d r := hl.trans (Dom.of_le <| (h.and hr).mono fun H => by
    have hg := H.1
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr H.2).le,
      inv_mul_le_iff₀ H.2, mul_one] at hg
    simpa [abs_of_pos H.2] using hg)
  have hs : ordinary.Sym ⊤ (fun x => r⁻¹ • v x) y 1 d⁻¹ :=
    ((Sym.const (hl'.inv_real hd.ne)).smul hv).mono (by simpa using Dom.refl)
  have hz : Fast d (fun x => r⁻¹ • v x) y 1 := by
    refine (hs.drift.reprice (fun _ => hd.inv) (fun _ => ?_)).sym (.of_le (by simpa using h))
    simpa only [Pi.one_apply, one_mul, mul_one] using Dom.refl
  exact hz.smooth (fun _ _ => (hole V).reg _) (Safe.of_compact
    (isCompact_closedBall (0 : V) 1) (h.mono fun h => by simpa [Metric.mem_closedBall]))

lemma Here.span (hh : e.Here m q) : |q.time-e.tv| ≤ 8*j.w :=
  hh.time.trans e.desk8.le

lemma Here.gap (hh : e.Here m q) : e.gap q.1 = 0 :=
  hh.pos.symm ▸ e.gap_pos hh.span

lemma Here.lip (hh : e.Here m q) {K : Set Pt} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ y ∈ K, ‖e.gap y‖ ≤ C * ‖y - q.1‖ := by
  have h : ContDiff ℝ 1 e.gap :=
    contDiff_iff_contDiffAt.mpr fun y => (e.gap_reg y).lower (by simp)
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hK.insert q.1) h.locallyLipschitz.locallyLipschitzOn
  refine ⟨C, fun y hy => ?_⟩
  have := hC.norm_sub_le (mem_insert_of_mem _ hy) (mem_insert _ _)
  rwa [hh.gap, sub_zero] at this

variable (e)

lemma gap_rad : ∃ C : ℝ, ∀ y : Pt, |y 0-e.tv| ≤ j.w → ‖e.gap y‖ ≤ C*e.rad y := by
  let L := fun t => Mat.clmEquiv (e.a.frame t)
  obtain ⟨C, hC⟩ := (isCompact_closedBall e.tv j.w).exists_bound_of_continuousOn (f := L)
    (fun _ ht => (Mat.clmEquiv.continuous.continuousAt.comp
      (e.beam1.axis _ ht).frame_reg.continuousAt).continuousWithinAt)
  refine ⟨C, fun y hy => ?_⟩
  let v := X.tail (e.a.localize y)
  have he := congrArg X.tail ((e.beam1.axis _ hy).lab_localize (x := y))
  rw [Axis.lab, X.tail_cons] at he
  rw [show e.gap y = L (y 0) v by
    rw [gap, e.center_eq (hy.trans e.w8.le), sub_eq_iff_eq_add, add_comm]
    rw [Axis.localize_time] at he
    exact he.symm]
  have hc := hC (y 0) hy
  exact ((L _).le_opNorm v).trans (mul_le_mul hc (norm_le_len v) (norm_nonneg _)
    ((norm_nonneg _).trans hc))

lemma h_fast {y : ℋ Pt} (hd : Pace d) (hl : ordinary.Dom d ‖e.gap y‖) :
    Fast d e.h y (d ^ (-1/2 : ℝ)) := by
  by_cases h : Ev (y ∈ tsupport e.h)
  swap
  · exact Sym.zero.congr ((Ev.not_iff.mpr h).mono fun h =>
      notMem_tsupport_iff_eventuallyEq.mp h)
  obtain ⟨C, hC⟩ := e.gap_rad
  have hb : ordinary.Dom d (e.rad y) :=
    hl.trans (Dom.of_const (C := C) (h.mono fun h => by
      rw [Real.norm_of_nonneg (norm_nonneg _), abs_of_nonneg (radius_nonneg _)]
      exact hC _ (e.h_time h)))
  have hn : Ev (0 < e.rad y) :=
    (hb.ne_of_ne hd.ne).mono fun h => (radius_nonneg _).lt_of_ne (Ne.symm h)
  exact ((e.hollow.singular y
    (h.mono fun h => (e.h_time h).trans e.w2.le) hn).cost
      (fun _ => hb.inv_real hd.ne)).mono
        (hb.rpow_nonpos hd.pos (hn.mono fun h => h.le) (by norm_num))

lemma film_fast (m : j.root.Listener) (q : Port) {r : ℋ Size} {y : ℋ Pt}
    (hd : Pace d) (hl : ordinary.Dom d ‖e.gap y‖)
    (hy : Ev (y ∈ e.screen)) (hε : Ev (0 < r.1)) (hρ : Ev (0 < r.2)) :
    Fast d (e.film m q r) y 1 := by
  have hs : ordinary.Safe e.screen y := Safe.of_compact e.screen_compact hy
  have ha : Fast d (e.pinch r.2) y 1 := by
    have ht : Fast d (fun x => e.spanShort.val (x 0)) y 1 :=
      (hs.sym (f := fun x => e.spanShort.val (x 0)) (fun x _ =>
        (e.spanShort.reg _).comp x (contDiffAt_apply ..))).cost (fun _ => hd.inv)
    have hg := hole_fast hd (hs.sym (fun x _ => e.gap_reg x)) hl hρ
    exact (Sym.fixed (1 : ℝ)).sub ((ht.mul ((Sym.fixed (1 : ℝ)).sub hg)).mono
      (by simpa using Dom.refl))
  have hb : Fast d (e.shutter m q r.1) y 1 := by
    by_cases hh : e.Here m q
    · obtain ⟨C, hC⟩ := hh.lip e.screen_compact
      have hb : ordinary.Dom d ‖y-q.1‖ := hl.trans (Dom.of_const (C := C) (hy.mono fun hy => by
        simp only [Real.norm_eq_abs, abs_norm]
        exact hC _ hy))
      have hg := hole_fast hd (hs.sym (f := fun x => x-q.1)
        (fun _ _ => contDiffAt_id.sub contDiffAt_const)) hb hε
      simp only [shutter, ite_eq_left hh]
      exact hg
    simp only [shutter, ite_eq_right hh]
    exact Sym.fixed (1 : ℝ)
  exact (hb.mul ha).mono (by simpa using Dom.refl)

lemma Fast.smul_one {f : ℋ (Pt → ℝ)} {g : ℋ (Pt → V)} {y : ℋ Pt} {a : ℋ ℝ}
    (hf : Fast d f y 1) (hg : Fast d g y a) : Fast d (fun x => f x • g x) y a :=
  (hf.smul hg).mono (by simpa using Dom.refl)

abbrev loss (d : ℝ) := d ^ (-5/2 : ℝ)

open Wave.TimeMask in
lemma wave_fast {L : ℋ (Wave.LinearEq IdS)} {u : ℋ TenF} {y : ℋ Pt}
    (hd : Pace d) (hL : Fast d L y 1) (hu : Fast d u y (d ^ (-1/2 : ℝ))) :
    Fast d (wave L u) y (loss d) := by
  have hl : ordinary.Dom (d ^ (-1/2 : ℝ) * d⁻¹ * d⁻¹) (loss d) :=
    Dom.refl.congr_right (hd.pos.mono fun h => by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h, ← Real.rpow_add h]
      norm_num [loss])
  refine Sym.mono (Sym.sub ?_ ?_) hl
  · exact ((hu.pd (l := ⊤) 0 le_top).pd 0 le_top)
  · refine Sym.of_fin (fun n _ => ?_)
    simpa only [Nat.add_sub_cancel, sq, ← mul_assoc] using
      Wave.TimeMask.full (Nat.sub_le (n + 2) 2) (linear_acc (n := n + 2) (by omega)
        ((hu.lower le_top).mask le_top) ((hL.lower le_top).mask le_top) hd.inv)

end

open Gauge

variable (e)

variable {d : ℋ ℝ}

lemma noise_fast (m : j.root.Listener) (q : Port) {r : ℋ Size} {y : ℋ Pt}
    (hd : Ev (0 < d)) (hε : Ev (0 < r.1)) (hρ : Ev (0 < r.2))
    (hl : (ordinary.Dom d 1 ∧ Ev (e.noise m q r =ᶠ[𝓝 y] e.burst)) ∨ ordinary.Dom d ‖e.gap y‖) :
    Fast d (e.noise m q r) y (loss d) := by
  by_cases hy : Ev (y ∈ e.screen)
  swap
  · exact Sym.zero.congr ((Ev.not_iff.mpr hy).mono fun h =>
      notMem_tsupport_iff_eventuallyEq.mp (fun ht => h (e.noise_screen _ _ _ ht)))
  have hs : ordinary.Safe e.screen y := Safe.of_compact e.screen_compact hy
  have hd : Pace d := ⟨hd, hl.elim And.left (·.trans
    (Safe.dom_of_continuousOn hs (fun x _ => (e.gap_reg x).continuousAt.norm.continuousWithinAt)))⟩
  have hL := (hs.sym fun x hx => e.relay.coeff x (e.screen_clear hx)).cost (fun _ => hd.inv)
  have hb : Fast d e.burst y (loss d) := by
    refine ((hs.sym fun x _ => e.burst_reg x).cost (fun _ => hd.inv)).mono ?_
    simpa using hd.bd.rpow_nonpos hd.pos (Ev.all (by norm_num)) (by norm_num : (-5/2 : ℝ) ≤ 0)
  rcases hl with hl | hl
  · exact hb.congr hl.2
  have hf := e.film_fast m q hd hl hy hε hρ
  have hg := e.h_fast hd hl
  have hc : Fast d e.castPacket y (loss d) := by
    refine (hb.add (wave_fast hd hL hg)).congr ?_
    refine (hl.ne_of_ne hd.ne).mono fun h => ?_
    have hn : _ ∉ e.singular := fun h' => h (norm_eq_zero.mpr (e.gap_singular h'))
    filter_upwards [e.singular_compact.isClosed.isOpen_compl.mem_nhds hn] with u hu
    rw [e.burst_off hu, sub_add_cancel]
  exact (hb.add (wave_fast hd hL (hf.smul_one hg))).sub (hf.smul_one hc)

lemma noise_bound (m : j.root.Listener) (q : Port) :
    ∃ C > 0, ∀ (r : Size), 0 < r.1 → 0 < r.2 → ∀ y, e.gap y ≠ 0 →
      ‖e.noise m q r y‖ ≤ C * loss ‖e.gap y‖ := by
  obtain ⟨C, hC, h⟩ := extract (fun z : Size × Pt => e.noise m q z.1 z.2)
    (fun z => loss ‖e.gap z.2‖)
    (fun z => 0 < z.1.1 ∧ 0 < z.1.2 ∧ e.gap z.2 ≠ 0)
    (fun _ hz => (e.noise_fast m q (hz.mono fun h => norm_pos_iff.mpr h.2.2)
      (hz.mono fun h => h.1) (hz.mono fun h => h.2.1) (Or.inr Dom.refl)).val)
  refine ⟨C, hC, fun r hε hρ y hy => ?_⟩
  have hp : 0 ≤ loss ‖e.gap y‖ := Real.rpow_nonneg (norm_nonneg _) _
  rw [← abs_of_nonneg hp]
  exact h (r, y) ⟨hε, hρ, hy⟩

open Metric

lemma loss_nonneg (x : X 3) : 0 ≤ loss ‖x‖ := Real.rpow_nonneg (norm_nonneg _) _

def mass (R : ℝ) := ∫ x in ball (0 : X 3) R, loss ‖x‖

lemma loss_integrable (R) : IntegrableOn (fun x : X 3 => loss ‖x‖) (ball 0 R) := by
  have hd : Module.finrank ℝ (X 3) = 3 := by simp [X]
  refine integrableOn_ball_of_norm_le_rpow (by omega)
    (by rw [hd]; norm_num : -( -5/2 : ℝ) < _) (C := 1) (Eventually.of_forall fun x => ?_) ?_
  · rw [Real.norm_of_nonneg (loss_nonneg _), one_mul, neg_neg]
  · exact (measurable_norm.pow_const _).aestronglyMeasurable

lemma mass_small : Tendsto mass small (𝓝 0) := by
  rw [small, ← tendsto_comp_coe_Ioi_atBot]
  have h := tendsto_setIntegral_of_antitone (ι := OrderDual (Ioi (0 : ℝ)))
    (fun r => measurableSet_ball) (fun _ _ h => ball_subset_ball h)
    (s := fun r => ball (0 : X 3) r.ofDual.val)
    ⟨OrderDual.toDual ⟨1, by norm_num⟩, loss_integrable 1⟩
  change Tendsto _ _ (𝓝 (∫ x in ⋂ r : Ioi (0 : ℝ), ball 0 r.val, _)) at h
  rw [show (⋂ r : Ioi (0 : ℝ), ball (0 : X 3) r.val) = closedBall 0 0 by
    rw [iInter_subtype]; exact biInter_gt_ball _ _] at h
  simp only [closedBall_zero, Measure.restrict_singleton, measure_singleton, zero_smul,
    integral_zero_measure] at h
  exact h

lemma mass_bound (f : Pt → ℝ) (hf : Integrable f)
    (d : ℝ → X 3) (a b R C : ℝ)
    (hs : ∀ y, f y ≠ 0 → y 0 ∈ Icc a b ∧ ‖X.tail y - d (y 0)‖ < R)
    (hb : ∀ y, X.tail y - d (y 0) ≠ 0 → |f y| ≤ C * loss ‖X.tail y-d (y 0)‖) :
    |∫ y, f y| ≤ C * mass R * volume.real (Icc a b) := by
  rw [integral_cons hf, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)]
  swap
  · intro t ht
    have hz (x) : f (X.cons t x) = 0 := by
      by_contra hn
      exact ht (by simpa only [X.cons_zero] using (hs _ hn).1)
    simp [hz]
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun t _ => ?_
  rw [← (measurePreserving_add_right volume (d t)).integral_comp
    (MeasurableEquiv.addRight _).measurableEmbedding,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 R), mass, ← integral_const_mul]
  swap
  · intro x hx
    by_contra hn
    exact hx (by simpa using (hs _ hn).2)
  refine norm_integral_le_of_norm_le ((loss_integrable R).const_mul C) (ae_restrict_of_ae ?_)
  filter_upwards [volume.ae_ne 0] with x hx
  simpa using hb (X.cons t (x+d t)) (by simpa using hx)

/-- Bounding a regularized adjoint pairing absolutely: test `u` localized to a tube,
bounded by an integrable power of distance from its center line; `v` uniformly
bounded on the nonzero region of `u`. -/
lemma mass_dot {S : Set Pt} {u v : TenF} (ht : Test S u) (hv : COn ⊤ v S)
    {a b R C D : ℝ} (hc : 0 < C) (hd : 0 < D) (d : ℝ → X 3)
    (hs : ∀ y ∈ S, u y ≠ 0 →
      y 0 ∈ Icc a b ∧ ‖X.tail y - d (y 0)‖ < R ∧ ‖v y‖ ≤ D)
    (hb : ∀ y, X.tail y - d (y 0) ≠ 0 → ‖u y‖ ≤ C * loss ‖X.tail y - d (y 0)‖) :
    |∫ y, v y ⬝ᵥ u y| ≤ dCost*D*C*mass R*volume.real (Icc a b) := by
  apply mass_bound _ (dot_int hv ht) d
  · intro y hy
    have hn : u y ≠ 0 := fun h => hy (by rw [h, dotProduct_zero])
    obtain ⟨hy, ht, _⟩ := hs y (ht.supp (subset_closure hn)) hn
    exact ⟨hy, ht⟩
  · intro y hy
    by_cases hn : u y = 0
    · rw [hn, dotProduct_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg dCost_nonneg hd.le) hc.le) (loss_nonneg _)
    rw [mul_assoc]
    exact dot_bd (hs y (ht.supp (subset_closure hn)) hn).2.2 (hb y hy)

lemma norm_mask {a : ℝ} (ha : a ∈ Icc 0 1) (v : Ten ℝ) : ‖a • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg ha.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ha.2

/-! ### Away from the receiver ball

Split noise using a cutoff covering the receiver hole (again
only if here). For this outer term fix receiver radius to
pass ρ → 0. If term nonzero, pinch is active; field
bounded near the relevant part of the limiting axis region, and total integral small
thanks to the integrable loss and tube shrinking. -/

def shield : Mask {x : Pt | 1 ≤ ‖x‖} {x | ‖x‖ ≤ 1/2} :=
  mask (isClosed_le continuous_const continuous_norm)
    (isClosed_le continuous_norm continuous_const)
    (disjoint_left.mpr fun _ hx hy => (by norm_num : (1 : ℝ)/2 < 1).not_ge (le_trans hx hy))

variable (m q)

def nearBall (ε : ℝ) : Pt → ℝ := by
  classical
  exact if e.Here m q then shield.val ∘ scaled q ε else 0

omit [c.Ready] in
lemma ball_range (ε y) : e.nearBall m q ε y ∈ Icc 0 1 := by
  rw [nearBall]
  split
  · exact shield.range _
  · exact ⟨le_rfl, zero_le_one⟩

omit [c.Ready] in
lemma ball_reg (ε y) : CAt ⊤ (e.nearBall m q ε) y := by
  rw [nearBall]
  split
  · exact (shield.reg _).comp y (scaled_reg _ _ _)
  · exact contDiffAt_const

def inBall (r : Size) (y) := e.nearBall m q r.1 y • e.noise m q r y
def outside (r : Size) (y) := (1 - e.nearBall m q r.1 y) • e.noise m q r y

lemma inBall_test (r) : Test j.root.clear (e.inBall m q r) :=
  (e.noise_test ..).smul fun y _ => e.ball_reg m q _ y

lemma outside_test (r) : Test j.root.clear (e.outside m q r) :=
  (e.noise_test ..).smul fun y _ => contDiffAt_const.sub (e.ball_reg m q _ y)

variable {y : Pt} {r : Size}

omit [c.Ready] in
lemma outside_sup (hy : e.outside m q r y ≠ 0) :
    y ∈ e.screen ∧ e.nearBall m q r.1 y ≠ 1 ∧ ¬ e.pinch r.2 =ᶠ[𝓝 y] 1 := by
  rw [outside] at hy
  have hn : e.noise m q r y ≠ 0 := by
    intro h; apply hy; rw [h, smul_zero]
  have hg : e.nearBall m q r.1 y ≠ 1 := by
    intro h; apply hy; rw [h, sub_self, zero_smul]
  refine ⟨e.noise_screen m q r (subset_closure hn), hg, fun hp => hn (e.noise_no m q r ?_)⟩
  have hs : e.shutter m q r.1 =ᶠ[𝓝 y] 1 := by
    refine e.shutter_one m q (fun hh => le_of_not_gt fun h => hg ?_)
    rw [nearBall, ite_eq_left hh]
    exact (shield.one h.le).eq_of_nhds
  filter_upwards [hs, hp] with z h g
  rw [film, h, g, Pi.one_apply, one_mul]

variable {e m q}

namespace Audience

variable (ha : e.Audience m q)
include ha

lemma outside_local (ε : ℝ) (y : Pt) :
    ∃ C, ∀ᶠ z in 𝓝 y ×ˢ small, e.outside m q (ε, z.2) z.1 ≠ 0 →
      ∀ [Tick], ‖m.field q z.1‖ ≤ C := by
  by_cases hy : y ∈ e.strip
  swap
  · exact ⟨0, (e.pinch_away hy).mono fun z hz h => ((e.outside_sup m q h).2.2 hz).elim⟩
  obtain ⟨t, ht, rfl⟩ := hy
  by_cases hh : e.Here m q ∧ e.a.pos t = q.1
  · have hg : e.nearBall m q ε =ᶠ[𝓝 (e.a.pos t)] 1 := by
      rw [hh.2, nearBall, ite_eq_left hh.1]
      exact (scaled_reg q ε q.1).continuousAt.eventually
        (shield.one (show ‖scaled q ε q.1‖ ≤ 1/2 by norm_num [scaled]))
    exact ⟨0, (tendsto_fst.eventually hg).mono fun _ hz h => ((e.outside_sup m q h).2.1 hz).elim⟩
  · obtain ⟨C, hC⟩ := ha.field_bd (le_trans ht e.desk32) (fun h he => hh ⟨h, he⟩)
    exact ⟨C, (tendsto_fst.eventually hC).mono fun _ hz _ => hz⟩

lemma outside_limit {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ρ => m.read q (e.outside m q (ε, ρ))) small (𝓝 0) := by
  obtain ⟨D, hD, g⟩ := compact_bd
    (fun D y ρ => e.outside m q (ε, ρ) y ≠ 0 → ∀ [Tick], ‖m.field q y‖ ≤ D)
    (l := small) e.screen_compact (fun hab _ _ h hy _ => (h hy).trans hab)
    (fun y _ =>
      let ⟨D, hD⟩ := ha.outside_local ε y
      ⟨D, hD.filter_mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl)⟩)
  obtain ⟨C, hC, h⟩ := e.noise_bound m q
  let K := dCost*D*C
  let T := j.root.L
  refine squeeze_zero_norm' (a := fun ρ => K*mass ρ*volume.real (Icc 0 T)) ?_
    (by simpa using (mass_small.const_mul K).mul_const (volume.real (Icc 0 T)))
  filter_upwards [self_mem_nhdsWithin, g] with ρ hρ g
  have ht := e.outside_test m q (ε, ρ)
  refine le_of_tendsto (e.relay.tends ha.allow ht).norm (Eventually.of_forall (fun n => ?_))
  let : Tick := ⟨n⟩
  refine mass_dot ht (fun _ hx => ha.field hx) hC hD e.center (fun y _ hy => ?_)
    (fun y hy => (norm_mask (complement_range (e.ball_range ..)) _).trans (h (ε, ρ) hε hρ y hy))
  obtain ⟨hs, _, hp⟩ := e.outside_sup m q hy
  refine ⟨Ioo_subset_Icc_self (e.screen_slot hs), ?_, g y hs hy⟩
  exact lt_of_not_ge fun h => hp (e.pinch_one hρ (Or.inr h))

end Audience

/-! ### Receiver-ball term

Roll the inner term to unit scale (including normalization ε^(5/2)
to cancel the loss). By `Model.scale` it suffices to bound its pairing
with the model distribution; there's an extra ε^(1/2). For this:

* Peel around the dangerous part: axis at zoom limit, outside the
  central open ball. Even absolute integration against prelimit
  field works on this part: use integrable loss again, and field
  uniformly bounded — at zoom limit, microlocal singularities only on
  null rays, whereas axis is timelike!
* For the rest, the localized rolled term is bounded even with derivatives.
  Use the uniform distribution order bound.
-/

open Kernel.Zoom (dest)

section
open StableAttractors.Extensions
omit [c.Ready]
variable (e q)

def slope (ε t : ℝ) := slopeAt e.center q.time t ε

/-- Gap at zoom scale (also defined at ε = 0). -/
def offset (ε : ℝ) (x : Pt) := X.tail x - e.slope q ε (x 0)

lemma offset_cont : Continuous (Function.uncurry (e.offset q)) := by
  change Continuous (fun z : ℝ × Pt =>
    X.tail z.2 - slopeAt e.center q.time (z.2 0) z.1)
  refine Continuous.sub ((X.tailL 3).continuous.comp continuous_snd)
    (continuous_iff_continuousAt.mpr (fun z => ?_))
  have h (f : ℝ → X 3) (s : ℝ) (hf : ∀ x, CAt ⊤ f x) :
      CAt ⊤ (fun z : ℝ × Pt => slopeAt f s (z.2 0) z.1) z := by
    refine contDiffAt_slopeAt (a := fun _ : ℝ × Pt => s)
      (b := fun z : ℝ × Pt => z.2 0) (c := Prod.fst) contDiffAt_const ?_
      contDiffAt_fst ?_ ?_
    · exact (contDiffAt_apply ℝ ℝ 0 _).comp z contDiffAt_snd
    · simpa using hf s
    · simpa using hf _
  exact (h e.center q.time e.center_reg).continuousAt

abbrev ballOne := closedBall (0 : Pt) 1

def danger := ballOne ∩ {x | 1/4 ≤ ‖x‖ ∧ e.offset q 0 x = 0}

lemma danger_closed : IsClosed (e.danger q) :=
  isClosed_closedBall.inter ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_eq ((e.offset_cont q).comp (continuous_const.prodMk continuous_id)) continuous_const))

variable {e q}

lemma Here.dest_gap (hh : e.Here m q) (ε x) :
    e.gap (dest (q, ε) x) = ε • e.offset q ε x := by
  have he := sub_eq_zero.mp hh.gap
  simp only [Emitter.gap, dest, X.tail_add, X.tail_smul, Pi.add_apply, Pi.smul_apply,
    offset, slope, smul_sub, smul_slopeAt, Port.time, he]
  abel

lemma Here.negative (hh : e.Here m q) (hx : x ∈ e.danger q) :
    (j.root.glass q.1).bil x x < 0 := by
  have ht := e.beam8.axis _ hh.span
  have hv : deriv e.a.pos q.time = X.cons 1 (deriv e.center q.time) := by
    have hg := (e.center_reg q.time).differentiableAt (by simp)
    have hd := (hasDerivAt_id q.time).xcons hg.hasDerivAt
    refine (hd.congr_of_eventuallyEq ?_).deriv
    filter_upwards [e.spanLong.one hh.span] with u hu
    change X.cons u _ = X.cons u (e.center u)
    rw [center, hu, Pi.one_apply, one_smul]
  have he : x = x 0 • deriv e.a.pos q.time := by
    have h := sub_eq_zero.mp hx.2.2
    rw [slope, slopeAt_zero] at h
    rw [hv]
    rw [← X.cons_smul, mul_one, ← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul,
      mul_one, ← h, X.cons_tail]
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.2.1)
  have hz : x 0 ≠ 0 := fun h => hn (by rw [he, h, zero_smul])
  rw [he, Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, hh.pos]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hz) ht.timelike.1

end

variable (e m q)

def rolled (r : Size) (x : Pt) :=
  (r.1 ^ (5/2 : ℝ)) • shield.val x • e.noise m q r (dest (q, r.1) x)

omit [c.Ready] in
lemma rolled_supp (r) : tsupport (e.rolled m q r) ⊆ ballOne := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have h : 1 ≤ ‖x‖ := le_of_not_ge (by simpa [ballOne] using hn)
  exact hx (by rw [rolled, (shield.zero h).eq_of_nhds, Pi.zero_apply, zero_smul, smul_zero])

lemma rolled_test (r) : Test ballOne (e.rolled m q r) := by
  refine ⟨?_, (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _)
    (e.rolled_supp ..), e.rolled_supp ..⟩
  exact (contDiff_const (c := r.1 ^ (5/2 : ℝ))).smul ((contDiff_iff_contDiffAt.mpr shield.reg).smul
    ((e.noise_test m q r).smooth.comp
      (show ContDiff _ _ (dest (q, r.1)) by unfold dest; fun_prop)))

variable {e m q}

omit [c.Ready] in
lemma cancel {a : ℝ} (ha : 0 < a) : a ^ (5/2 : ℝ)*loss a = 1 := by
  rw [loss, ← Real.rpow_add ha]
  norm_num

lemma rolled_bd (hh : e.Here m q) :
    ∃ C > 0, ∀ (r : Size), 0 < r.1 → 0 < r.2 → ∀ x, e.offset q r.1 x ≠ 0 →
      ‖e.rolled m q r x‖ ≤ C * loss ‖e.offset q r.1 x‖ := by
  obtain ⟨C, hC, h⟩ := e.noise_bound m q
  refine ⟨C, hC, fun r hε hρ x hx => ?_⟩
  have g := h r hε hρ (dest (q, r.1) x) (by rw [hh.dest_gap]; exact smul_ne_zero hε.ne' hx)
  rw [hh.dest_gap, norm_smul, Real.norm_of_nonneg hε.le, loss,
    Real.mul_rpow hε.le (norm_nonneg _)] at g
  rw [rolled, norm_smul, norm_smul, Real.norm_of_nonneg (shield.range x).1,
    Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (shield.range x).2).trans g)
      (Real.rpow_nonneg hε.le _)).trans_eq ?_
  rw [mul_left_comm, ← mul_assoc _ (loss r.1), cancel hε, one_mul]

omit [c.Ready] in
lemma scaled_center (hh : e.Here m q) (hε : 0 < r.1) (hx : ‖x‖ ≤ 1/4) :
    e.noise m q r =ᶠ[𝓝 (dest (q, r.1) x)] e.burst := by
  have he : scaled q r.1 (dest (q, r.1) x) = x := Zoom.back_dest (z := (q, r.1)) hε x
  have hs := e.shutter_zero m q hh (by rw [he]; exact hx)
  filter_upwards [hs.eventuallyEq_nhds] with y hy
  exact e.noise_burst _ _ _ (hy.mono fun _ h => by rw [film, h, Pi.zero_apply, zero_mul])

lemma rolled_fast_aux (hh : e.Here m q) {p : ℋ Size} {u : ℋ Pt}
    (hε : Ev (p.1 ∈ Ioc 0 1)) (hρ : Ev (0 < p.2)) (hu : Ev (u ∈ ballOne))
    (hg : Ev (‖u‖ ≤ 1/4) ∨ ordinary.Dom p.1 ‖e.gap (dest (q, p.1) u)‖) :
    ordinary.Sym ⊤ (e.rolled m q p) u 1 1 := by
  have hd : Pace p.1 :=
    ⟨hε.mono (fun h => h.1), Dom.of_le (hε.mono fun h => by
      simpa [abs_of_pos h.1] using h.2)⟩
  have hs := Safe.of_compact (G := ordinary) (isCompact_closedBall ..) hu
  have ht := e.noise_fast m q hd.pos hd.pos hρ (hg.imp_left fun hg =>
    ⟨hd.bd, (hd.pos.and hg).mono fun h => scaled_center hh h.1 h.2⟩)
  have hv : ordinary.Sym ⊤ (fun v : Pt => p.1 • v) u 1 p.1 :=
    ((Sym.const Dom.refl).smul (hs.sym (fun _ _ => contDiffAt_id))).mono
      (by simpa using Dom.refl)
  have hw : ordinary.Drift ⊤ (dest (q, p.1)) u 1 p.1 := (Drift.const q.1).add hv.drift
  have hz := ht.comp (hw.fits fun _ =>
    Dom.refl.congr_right (hd.ne.mono fun h => inv_mul_cancel₀ h))
  have h1 := ((hs.sym fun _ _ => shield.reg _).smul hz)
  exact ((Sym.const (Dom.refl (a := p.1 ^ (5/2 : ℝ)))).smul h1).mono
    (Dom.refl.congr_right (hd.pos.mono fun h => by rw [one_mul, cancel h]))

-- Uniform bounds with derivatives away from danger. Test in the
-- double limit: if tsupport and away from center then limiting
-- offset is nonzero, allowing unscaled estimates at d = ε.

lemma scaled_CBd (hh : e.Here m q) (f : Pt → ℝ)
    (hf : ∀ x, CAt ⊤ f x) (hs : ∀ x ∈ e.danger q, f =ᶠ[𝓝 x] 0) (k : ℕ) :
    ∃ B, ∀ᶠ ε in small, ∀ ρ > 0, CBd k (fun x => f x • e.rolled m q (ε, ρ) x) B := by
  let g := fun r x => f x • e.rolled m q r x
  suffices ∃ B, ∀ᶠ p in small ×ˢ 𝓟 (Ioi 0), CBd k (g p) B by
    simpa only [eventually_prod_principal_iff]
  refine uniform_of_follows (fun _ _ h _ hu => hu.mono h) (fun p hp => ?_)
  have ht : Cv p.1 0 := hp.fst.mono_right nhdsWithin_le_nhds
  have hb (u : ℋ Pt) : ordinary.Sym ⊤ (g p) u 1 1 := by
    by_cases hu : Ev (u ∈ tsupport (g p))
    swap
    · exact Sym.zero.congr ((Ev.not_iff.mpr hu).mono fun h => notMem_tsupport_iff_eventuallyEq.mp h)
    have hx := hu.mono fun h => e.rolled_supp m q _ (tsupport_smul_subset_right _ _ h)
    have hf := (Safe.of_compact (G := ordinary) (isCompact_closedBall ..) hx).sym (fun _ _ => hf _)
    have hε : Ev (p.1 ∈ Ioc 0 1) := hp.fst (Ioc_mem_nhdsGT zero_lt_one)
    refine (hf.smul (rolled_fast_aux hh hε (hp.snd (mem_principal_self _)) hx ?_)).mono
      (by simpa using Dom.refl)
    by_cases hn : Ev (‖u‖ ≤ 1/4)
    · exact Or.inl hn
    obtain ⟨x, hball, hx⟩ := exists_cv_mem (isCompact_closedBall ..) hx
    have hx' := hx.mem_closed (isClosed_tsupport f)
      (hu.mono fun h => tsupport_smul_subset_left _ _ h)
    have hg : Cv (e.offset q p.1 u) (e.offset q 0 x) :=
      (e.offset_cont q).continuousAt.tendsto.comp (ht.prodMk_nhds hx)
    have hd : ordinary.Dom (1 : ℋ ℝ) ‖e.offset q p.1 u‖ := by
      by_contra hd
      exact notMem_tsupport_iff_eventuallyEq.mpr (hs _ ⟨hball, ge_of_tendsto hx.norm
        ((Ev.not_iff.mpr hn).mono fun h => le_of_not_ge h),
          tendsto_nhds_unique hg (cv_zero_iff.mpr hd)⟩) hx'
    right
    refine Dom.refl.abs_right.trans ?_
    simpa [hh.dest_gap, norm_smul] using hd.mul_left ‖p.1‖
  obtain ⟨B, ⟨C, hc⟩, h⟩ := cb_of_sym (k := k) (fun u => (hb u).lower le_top)
  exact ⟨C, (hc.and h).mono fun hh => hh.2.mono ((le_abs_self _).trans (by simpa using hh.1))⟩

section
variable (M : Zoom.Model j.root e.R q 2)

omit [c.Ready] in
lemma ball_slab : ballOne ⊆ Zoom.slab 2 := by
  intro x hx
  have hn : ‖x‖ < 2 := lt_of_le_of_lt (by simpa [ballOne] using hx) (by norm_num : (1 : ℝ) < 2)
  exact ⟨lt_of_le_of_lt (norm_le_pi_norm x 0) hn, hn⟩

omit [c.Ready] in
lemma ball_D : ballOne ⊆ M.D := fun _ hx => M.slab (ball_slab hx)

-- Peel around `danger` where singular bounds on the tests need only
-- be integrated (no uniform control on many derivatives needed).

abbrev Peel (e : Emitter j) (q : Port) := Mask {x | (j.root.glass q.1).bil x x = 0} (e.danger q)

omit [c.Ready] in
lemma peel_smooth (f : Peel e q) :
    ∃ C > 0, ∀ᶠ ε in small, ∀ x ∈ ballOne, f.val x ≠ 0 →
      ∀ [Tick], ‖M.field (q, ε) x‖ ≤ C := by
  refine compact_bd _ (isCompact_closedBall ..) (fun h _ _ g hn _ => (g hn).trans h) ?_
  intro x hx
  by_cases hg : (j.root.glass q.1).bil x x = 0
  · exact ⟨0, (tendsto_fst.eventually ((f.zero hg).filter_mono nhdsWithin_le_nhds)).mono
      fun _ hz hn => (hn hz).elim⟩
  · have h := pwf_empty_iff (M.pw M.base (ball_D M hx))
    have hn (ξ) (hw : PWF M.rep (q, 0) x ξ) : False :=
      hg (Zoom.Flat.null (q := Zoom.eye (q, 0)) M.flat rfl (M.inlet M.base).ne
        (M.front (ball_slab hx) hw) hw.1)
    obtain ⟨C, hC⟩ := uniform_bd (h.mp hn)
    refine ⟨C, ?_⟩
    filter_upwards [((tendsto_const_nhds.prodMk_nhds
      (tendsto_snd.mono_right nhdsWithin_le_nhds)).prodMk_nhds
        (tendsto_fst.mono_right nhdsWithin_le_nhds)).eventually hC]
      with z hz _ t
    exact hz ((), Tick.n)

lemma peel_bound (hh : e.Here m q) (f : Peel e q) :
    ∃ C, ∀ᶠ ε in small, (q, ε) ∈ M.U → ∀ ρ > 0,
      |M.T (q, ε) (fun x => f.val x • e.rolled m q (ε, ρ) x)| ≤ C := by
  obtain ⟨A, hA, ha⟩ := rolled_bd hh
  obtain ⟨D, hD, hd⟩ := peel_smooth M f
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (show IsCompact ballOne from isCompact_closedBall ..)).exists_bound_of_continuousOn
      (e.offset_cont q).continuousOn
  refine ⟨dCost*D*A*mass (R+1)*volume.real (Icc (-1) (1 : ℝ)), ?_⟩
  filter_upwards [hd, Ioc_mem_nhdsGT zero_lt_one] with ε hd hε hu ρ hρ
  let g := fun x => f.val x • e.rolled m q (ε, ρ) x
  have ht : Test ballOne g := (e.rolled_test ..).smul fun x _ => f.reg x
  refine le_of_tendsto (M.tends hu (ht.mono (ball_D M))).norm (Eventually.of_forall fun n => ?_)
  let : Tick := ⟨n⟩
  have hc : COn ⊤ (M.field (q, ε)) ballOne := fun x hx =>
    ((M.pw hu (ball_D M hx)).smooth ()).comp x (contDiffAt_const.prodMk contDiffAt_id)
  refine mass_dot ht hc hA hD (e.slope q ε) (fun x hx hz => ?_)
    (fun x hx => (norm_mask (f.range x) _).trans (ha (ε, ρ) hε.1 hρ x hx))
  have hn : f.val x ≠ 0 := fun h => hz (by unfold g; rw [h, zero_smul])
  exact ⟨abs_le.mp ((norm_le_pi_norm x 0).trans (by simpa [ballOne] using hx)),
    (hR (ε, x) ⟨Ioc_subset_Icc_self hε, hx⟩).trans_lt (lt_add_one _), hd x hx hn⟩

omit [c.Ready] in
lemma closed_null (g : Mat 4) : IsClosed {x : Pt | g.bil x x = 0} :=
  isClosed_eq (without_expected_type Mat.smooth_bil.continuous.comp ((continuous_const (y := g)).prodMk
    (continuous_id.prodMk continuous_id))) continuous_const

lemma rolled_read_bd (hh : e.Here m q) :
    ∃ C, ∀ᶠ ε in small, (q, ε) ∈ M.U ∧ ∀ ρ > 0,
      |M.T (q, ε) (e.rolled m q (ε, ρ))| ≤ C := by
  obtain ⟨K, hK, h0, hU⟩ := exists_compact_subset M.openU M.base
  obtain ⟨k, C, hC, h⟩ := M.bound hK hU
  let f : Peel e q := mask (closed_null (j.root.glass q.1))
    (e.danger_closed q) (disjoint_left.mpr fun _ hx hd => (hh.negative hd).ne hx)
  obtain ⟨D, hD⟩ := peel_bound M hh f
  have hf' (x) : CAt ⊤ (1-f.val) x := contDiffAt_const.sub (f.reg x)
  obtain ⟨B, hB⟩ := scaled_CBd hh (1-f.val) hf' (fun x hx => (f.one hx).mono
    (fun _ h => sub_eq_zero.mpr h.symm)) k
  refine ⟨D + C*B, ?_⟩
  have hK : ∀ᶠ ε in small, (q, ε) ∈ K :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_right nhdsWithin_le_nhds))
      (mem_interior_iff_mem_nhds.mp h0)
  filter_upwards [hK, hD, hB] with ε hK hd hb
  refine ⟨hU hK, fun ρ hρ => ?_⟩
  let g := e.rolled m q (ε, ρ)
  have ht : Test M.D g := (e.rolled_test ..).mono (ball_D M)
  change |M.T _ g| ≤ _
  rw [show g = (fun x => f.val x • g x) + (fun x => (1-f.val) x • g x) by
        funext x; simp [sub_smul],
    (M.linear (hU hK)).add (ht.smul fun x _ => f.reg x) (ht.smul fun x _ => hf' x)]
  exact (abs_add_le ..).trans (add_le_add (hd (hU hK) ρ hρ)
    (h (ht.smul fun x _ => hf' x) (hb ρ hρ) ⟨_, hK⟩))

end

namespace Audience

variable (ha : e.Audience m q)
include ha

lemma inBall_eq (hh : e.Here m q) (M : Zoom.Model j.root e.R q 2)
    (hε : 0 < r.1) (hu : (q, r.1) ∈ M.U) :
    m.read q (e.inBall m q r) =
      r.1 ^ (1/2 : ℝ) * M.T (q, r.1) (e.rolled m q r) := by
  have he : e.rolled m q r ∘ Zoom.back (q, r.1) =
      (r.1 ^ (5/2 : ℝ)) • e.inBall m q r := by
    funext x
    rw [Function.comp_apply, rolled, Zoom.dest_back hε, Pi.smul_apply, inBall, nearBall, ite_eq_left hh]
    rfl
  have h := M.scale hu hε ((e.rolled_test m q r).mono (ball_D M))
  change j.root.direct.read q _ = r.1^3 * _ at h
  rw [← show m = j.root.direct from hh.1, he,
    ha.action.smul (e.inBall_test ..), smul_eq_mul] at h
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hε (5/2 : ℝ)).ne'
  rw [h, ← mul_assoc, ← Real.rpow_add hε]
  norm_num

lemma inBall_limit : Tendsto (fun r => m.read q (e.inBall m q r)) limits (𝓝 0) := by
  by_cases hh : e.Here m q
  swap
  · apply tendsto_nhds_of_eventually_eq
    exact Eventually.of_forall fun r => by
      rw [show e.inBall m q r = 0 by ext; simp [inBall, nearBall, hh]]
      exact ha.action.zero
  obtain ⟨M⟩ := Zoom.model_exists e.good e.hv.lobby (ha.allow hh.1) 2
  obtain ⟨C, hC⟩ := rolled_read_bd M hh
  have hl : Tendsto (Prod.fst : Size → ℝ) limits (𝓝 0) :=
    (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds
  have h0 := (hl.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1/2))).mul_const C
  rw [Real.zero_rpow (by norm_num : (1 : ℝ)/2 ≠ 0), zero_mul] at h0
  refine squeeze_zero_norm' ?_ h0
  rw [limits, eventually_curry_iff]
  filter_upwards [hC, self_mem_nhdsWithin] with ε h hε
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [ha.inBall_eq (r := (ε, ρ)) hh M hε h.1, norm_mul, Real.norm_of_nonneg
    (Real.rpow_nonneg (le_of_lt hε) _)]
  exact mul_le_mul_of_nonneg_left (h.2 ρ hρ) (Real.rpow_nonneg (le_of_lt hε) _)

lemma noise_limit : Tendsto (fun r => m.read q (e.noise m q r)) limits (𝓝 0) := by
  have h : Tendsto (fun r => m.read q (e.outside m q r)) limits (𝓝 0) :=
    Tendsto.curry (f := fun ε ρ => m.read q (e.outside m q (ε, ρ)))
      ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ => ha.outside_limit)
  rw [← add_zero (0 : ℝ)]
  refine (ha.inBall_limit.add h).congr (fun r => ?_)
  rw [← ha.action.add (e.inBall_test ..) (e.outside_test ..)]
  congr 1
  funext x
  rw [Pi.add_apply, inBall, outside, sub_smul, one_smul, add_sub_cancel]

lemma result :
    Integrable (fun x => e.z x * m.kernel (e.port x) q) e.bag ∧
    m.read q e.burst + m.sound q e.h =
      ∫ x, e.z x * m.kernel (e.port x) q ∂e.bag := by
  obtain ⟨hi, h⟩ := ha.shot_limit
  have hl := ha.noise_limit.add h
  rw [zero_add] at hl
  have : limits.NeBot := by
    rw [← frequently_true_iff_neBot]
    intro h
    exact (eventually_curry_iff.mp h).exists.choose_spec.exists.choose_spec trivial
  exact ⟨hi, tendsto_nhds_unique (tendsto_const_nhds.add ha.sound_limit)
    (hl.congr fun r => ha.identity r)⟩

end Audience

end Emitter

/-! ## Aggregate readings

One device's payment (`due`) by label integration, first against
scalar kernels. Dualize to unstable-valued kernel B; subtract
predicted unstable readings to see the diffuse kernel payments. -/

namespace Emitter

variable {e : Emitter j}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bill (e : Emitter j) (f : Port → E) (x : Pt) : E := e.z x • f (e.port x)

def due (e : Emitter j) (f : Port → E) : E :=
  ∫ t : ℝ, ∫ d, e.bill f (X.cons t d) ∂area 3

def Paid (e : Emitter j) (f : Port → E) := Integrable (e.bill f) e.bag

lemma Paid.integral {f : Port → E} (h : e.Paid f) : e.due f = ∫ x, e.bill f x ∂e.bag := by
  have hm : MeasurableSet e.near := (labels_compact ..).measurableSet
  have he : e.near.indicator (e.bill f) =ᵐ[tags] e.bill f := by
    filter_upwards [ae_areaT 3] with x hx
    by_cases h : e.z x = 0
    · simp [indicator, bill, h]
    exact indicator_of_mem (s := e.near) ⟨hx, e.sup x hx h⟩ _
  have hi : Integrable (e.bill f) tags := ((integrable_indicator_iff hm).mpr h).congr he
  rw [bag, ← integral_indicator hm, integral_congr_ae he, integral_areaT hi]
  rfl

variable [c.Ready] {m : j.root.Listener} {q : Port}

lemma Audience.paid (ha : e.Audience m q) : e.Paid (fun p => m.kernel p q) :=
  ha.result.1

lemma Audience.due (ha : e.Audience m q) :
    m.read q e.burst + m.sound q e.h = e.due (fun p => m.kernel p q) :=
  ha.result.2.trans ha.paid.integral.symm

variable (e)

omit [c.Ready] in
lemma bill_comp (v : j.root.U →L[ℝ] ℝ) :
    e.bill (v ∘ j.root.B) = v ∘ e.bill j.root.B := by
  ext; simp [bill]

lemma paid_comp (v : j.root.U →L[ℝ] ℝ) : e.Paid (v ∘ j.root.B) :=
  (e.audience_some v 0).paid

omit [c.Ready] in
lemma integrable_of_dual {α : Type} [MeasurableSpace α] {μ : Measure α}
    [FiniteDimensional ℝ E] {f : α → E} (h : ∀ v : E →L[ℝ] ℝ, Integrable (v ∘ f) μ) :
    Integrable f μ := by
  let b := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  exact b.integrable_comp_iff.mp (Integrable.of_eval (fun i =>
    h ((ContinuousLinearMap.proj i).comp b.toContinuousLinearMap)))

lemma paid_B : e.Paid j.root.B := by
  have := e.relay.finite
  refine integrable_of_dual (fun v => ?_)
  rw [← e.bill_comp]; exact e.paid_comp v

lemma due_comp (v : j.root.U →L[ℝ] ℝ) : e.due (v ∘ j.root.B) = v (e.due j.root.B) := by
  have := e.relay.finite
  have := FiniteDimensional.complete ℝ j.root.U
  rw [(e.paid_comp v).integral, e.paid_B.integral, e.bill_comp]
  exact v.integral_comp_comm e.paid_B

lemma due_some (v : j.root.U →L[ℝ] ℝ) :
    Station.Listener.read (some v) 0 e.burst = v (e.due j.root.B) := by
  rw [← add_zero (Station.Listener.read _ _ _), ← e.due_comp]
  exact (e.audience_some v 0).due

variable {e}

lemma Audience.diffuse (ha : e.Audience j.root.direct q) :
    e.due (fun p => j.root.K p q) - j.root.C q (e.due j.root.B) =
      e.due (fun p => j.root.diffuse p q) := by
  have hd : e.bill (fun p => j.root.diffuse p q) =
      e.bill (fun p => j.root.K p q) - e.bill (j.root.C q ∘ j.root.B) := by
    ext; simp [Station.diffuse, bill, mul_sub]
  have h₁ : e.Paid (fun p => j.root.K p q) := ha.paid
  have h₂ := e.paid_comp (j.root.C q)
  have h₃ : e.Paid (fun p => j.root.diffuse p q) := by
    rw [Paid, hd]
    exact Integrable.sub h₁ h₂
  rw [← e.due_comp, h₁.integral, h₂.integral, h₃.integral, hd]
  exact (integral_sub h₁ h₂).symm

end Emitter

/-! ### Assembly of the aggregate pulse -/

structure Session (j : Job c) where
  hj : Ground j
  v : j.Venue
  R : ℝ
  hv : v.Central R
  u : Harp j
  y : Signal j
  Z : Signal j
  h : j.Id → ℤ → TenF
  f : TenF
  g : TenF
  he : Emits v u y Z h f g
  hs : COn ⊤ (pullTen j.base.phi (g-f)) j.arena

namespace Session

variable (s : Session j)

abbrev force (n) := (pullTen j.base.phi (s.g-s.f)) ∘ j.echo n

variable (n : ℤ)

def e (i : j.Id) : Emitter j :=
  ⟨s.v, s.R, i, s.hj, s.hv, s.Z i n, s.he.profile i n, s.he.support i n,
    s.h i n, s.he.hollow i n, s.force n,
    fun x hx => (s.hs _ ((j.echo_arena s.hj.deck n).mpr hx)).comp x (j.echo_reg n x),
    s.he.local_eq i n⟩

def aggregate := ∑ i, (s.e n i).burst

/-- `pay` on this period's signal (also using negative period indices). -/
def tab {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Port → E) :=
  ∑ i, (s.e n i).due f

variable {x : Pt}

lemma slot (hx : s.aggregate n x ≠ 0) : x 0 ∈ Ioo 0 j.root.L := by
  by_contra hn
  apply hx
  rw [aggregate, Finset.sum_apply]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  let e := s.e n i
  exact by_contradiction (fun hy => hn (e.screen_slot (e.burst_screen (subset_closure hy))))

lemma seam {L t : ℝ} {k : ℤ} (ht : t ∈ Icc 0 L) (hk : t + k*L ∈ Ioo 0 L) : k = 0 := by
  have hL := hk.1.trans hk.2
  have hlo : -1 < (k : ℝ) := (mul_lt_mul_iff_of_pos_right hL).mp
    (by linarith only [ht.2, hk.1])
  have hhi : (k : ℝ) < 1 := (mul_lt_mul_iff_of_pos_right hL).mp
    (by linarith only [ht.1, hk.2])
  norm_cast at hlo hhi
  omega

variable [c.Ready]

lemma test : Test j.root.clear (s.aggregate n) :=
  Test.sum (fun i _ => (s.e n i).burst_test)

lemma change (ha : x ∈ j.arena) (ht : x 0 ∈ Icc 0 j.root.L) :
    s.aggregate n x = s.force n x := by
  rw [aggregate, Finset.sum_apply]
  by_cases h : ∃ i, x ∈ scene s.v i
  · obtain ⟨i, hi⟩ := h
    refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_).trans
      ((s.e n i).burst_eq hi ha)
    intro l _ hne
    by_contra hn
    let e := s.e n l
    have hl := e.screen_stage (e.burst_screen (subset_closure hn))
    exact hne (s.hv.isolated l i 0 x (e.stage_big hl)
      (by rw [j.echo_zero]; exact (s.e n i).stage_big hi)).1
  rw [Finset.sum_eq_zero]
  swap
  · intro i _
    by_contra hn
    let e := s.e n i
    exact h ⟨i, e.screen_stage (e.burst_screen (subset_closure hn))⟩
  symm
  -- `Emits.off` assumes outside *all* echoed stages. If our force is
  -- nonzero, pull it back to a nonzero burst on one such stage, so
  -- the shift to that stage didn't change the time slot.
  by_contra hn
  apply hn
  apply s.he.off _ ((j.echo_arena s.hj.deck n).mpr ha)
  intro i k hk
  rw [← j.echo_add] at hk
  let e := s.e (-k) i
  have hb : e.burst (j.echo (k+n) x) ≠ 0 := by
    rw [e.burst_eq hk ((j.echo_arena s.hj.deck _).mpr ha)]
    change s.force (-k) _ ≠ 0
    rwa [force, Function.comp_apply, ← j.echo_add, neg_add_cancel_left]
  have hs := e.screen_slot (e.burst_screen (subset_closure hb))
  rw [j.echo_time] at hs
  rw [seam ht hs, j.echo_zero] at hk
  exact h ⟨i, hk⟩

lemma relay : j.root.Relay s.R := s.hj.deck.good.relay s.hv.lobby

lemma read_aggregate {m : j.root.Listener} {q} (h : m.Allowed s.R q) :
    m.read q (s.aggregate n) = ∑ i, m.read q (s.e n i).burst :=
  (s.relay.action.action () h).sum (fun i _ => (s.e n i).burst_test)

lemma output : j.root.orbit.retU (pullTen j.base.psi (s.aggregate n)) = s.tab n j.root.B := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr (fun v => ?_)
  let m : j.root.Listener := some v
  have ha : m.Allowed s.R 0 := fun h => by unfold m at h; cases h
  change m.read 0 _ = _
  rw [s.read_aggregate n ha, tab, map_sum]
  exact Finset.sum_congr rfl (fun i _ => (s.e n i).due_some v)

variable {i : j.Id} (hx : x ∈ (s.e n i).desk)
include hx

lemma far (k : ℤ) (l : j.Id) (hf : ¬(i = l ∧ k = 0)) :
    (s.e n l).Far ((j.port i x).shift (k*j.root.L)) := by
  let e := s.e n i
  have hx := e.desk_wide hx
  constructor
  · rw [Port.shift_time, j.port_time]
    intro hy
    change |_ - j.tv l| ≤ _ at hy
    have hi : |x 0 - j.tv i| ≤ 32*j.w := labels_time hx
    have hw := s.hv.narrow_T.le
    exact hf (s.hv.isolated_times s.hv.toSeams (hi.trans hw) (hy.trans hw))
  · intro t
    obtain ⟨t, rfl⟩ := (add_right_surjective (k*j.root.L)) t
    rw [Port.shift_time, j.port_time, Port.hit_shift (e.good.glass_periodic.int_mul k)]
    intro ht h
    refine hf (s.hv.isolated i l k _ ?_ h)
    change (e.port x).hit _ t ∈ _
    rw [e.hit hx.1]
    exact Or.inl (Beam.fire_mem hx ((le_of_add_le_add_right ht).trans (e.beam.lt_hi hx).le))

lemma audience (k : ℤ) (l : j.Id) :
    (s.e n l).Audience j.root.direct ((j.port i x).shift (k*j.root.L)) := by
  let e := s.e n i
  have ha := e.audience_here hx
  by_cases h : i = l ∧ k = 0
  · rcases h with ⟨rfl, rfl⟩
    rw [Int.cast_zero, zero_mul, Port.shift_zero]
    exact ha
  exact ⟨fun _ => (s.hv.lobby.inlet_shift e.good _).mpr (ha.allow rfl),
    fun _ => (j.echo_vertices k).mpr (ha.vertex rfl),
    fun _ => Or.inr (s.far n hx k l h)⟩

lemma audience_zero (l : j.Id) : (s.e n l).Audience j.root.direct (j.port i x) := by
  simpa only [Int.cast_zero, zero_mul, Port.shift_zero] using s.audience n hx 0 l

lemma direct :
    let q := j.port i x
    j.root.direct.read q (s.aggregate n) + reading j.G (s.h i n) q =
      s.tab n (fun p => j.root.K p q) := by
  intro q
  have hz (l) (h : l ≠ i) : reading j.G (s.h l n) q = 0 := by
    have hh := s.far n hx 0 l (fun he => h he.1.symm)
    rw [Int.cast_zero, zero_mul, Port.shift_zero] at hh
    exact hh.zero
  rw [s.read_aggregate n (s.audience_zero n hx i).allow]
  rw [← Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (f := fun l => reading j.G (s.h l n) q) (fun l _ => hz l), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun l _ => (s.audience_zero n hx l).due)

lemma delayed (k : ℤ) (hk : 0 < k) :
    let q := (j.port i x).shift (k*j.root.L)
    j.root.direct.read q (s.aggregate n) - j.root.C q (s.tab n j.root.B) =
      s.tab n (fun p => j.root.diffuse p q) := by
  intro q
  rw [s.read_aggregate n (s.audience n hx k i).allow, tab, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have ha := s.audience n hx k l
  have hz : j.root.direct.sound q (s.e n l).h = 0 :=
    (s.far n hx k l (fun h => hk.ne' h.2)).zero
  have h := ha.due
  rw [hz, add_zero] at h
  rw [h]
  exact ha.diffuse

lemma rate_int : IntegrableOn (rate j.G (s.h i n) (j.port i x)) (Iic (j.port i x).time) :=
  (s.e n i).rate_int ((s.e n i).desk_wide hx)

end Session
end

-- end internal

/-- Represent one period of forcing change by a pulse. -/
public theorem Ground.pulse [c.Ready] (hj : Ground j) {v : j.Venue} {R : ℝ} (hv : v.Central R)
    {u y Z h f g} (he : Emits v u y Z h f g)
    (hs : COn ⊤ (pullTen j.base.phi (g-f)) j.arena) (n : ℕ) :
    ∃ φ, KernelPulse Z h (g-f) n φ := /-impl-/ by
  let s : Session j := ⟨hj, v, R, hv, u, y, Z, h, f, g, he, hs⟩
  refine ⟨s.aggregate n, s.test n, fun _ => s.slot n, fun _ => s.change n, s.output n, ?_⟩
  intro i x hx
  change x ∈ (s.e n i).desk at hx
  exact ⟨s.rate_int n hx, s.direct n hx, s.delayed n hx⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
