module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.AnchorI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# Replay dailies

The absolute prototype and the segment solver let us extract classical
**takes**, each already having stability and forecast estimates for the
whole half-infinite movie. We don't need a periodic movie. We'll loop a
segment to achieve exponential asymptotic synchronization for each fixed
launch. Here we do the extraction and work out launch readiness at any
chosen sequence of starting frames, before doing any looping.

Plan:

* At frozen year, the CPU's calendar stays late at all times. All actual
  tickets are close to the anchor and the film tracks such a ticket tightly
  at each point, so we have an all-time comparison at low orders.
* Likewise we have the CPU's high-precision seam estimates at **every**
  seam. The exponent can be chosen for readiness, after all other decisions.
* We are not staying on this single film in the limit of growing launch index!
  Instead, note that the anchor, console and choices of orders and rates
  are standard at ticket level; and the scale and low-order errors are
  infinitesimal even there. Thus we actually have takes of arbitrarily high
  accuracy, with these same parameters.
* This gives `Dailies`: a sequence of classical takes with accuracy improving
  to zero. This is our launch index.
* Use an `Interior.Scene` and `BiSeries` for the launch parameter settings
  and seam reference germs; we obtain `Launch.ReadyToSplice`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Replay

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.FilterAll

open Filter Set SmoothBranching.PDE SmoothBranching.Interior SmoothBranching.EAlg SmoothBranching.EAlg.Reduced
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "ord" => Merger.reserve Target.r

open SmoothBranching.Interior.Console

/-- Common settings. `q` is the requested launch accuracy exponent
from the encoder; `J` the seam order for readiness; `D` the allowed
growth exponent for the background there; `Q` how small its residuals
must be to ensure readiness under this growth allowance. -/
structure Plan where
  d : Console
  f : Segment.Format
  cost : ℕ → ℕ → ℕ → ℕ

def Plan.q (s : Plan) := s.f.d * (s.f.j + 30)
def Plan.J (s : Plan) := s.f.j + 15
def Plan.D (s : Plan) := Shine.exposure s.J
def Plan.Q (s : Plan) := s.cost s.f.j s.q s.D

/-- `h` is the base scale of the whole take; `η` the low-order
approximation error, not required to match any power of `h`. -/
structure Take where
  c : Camera
  h : ℝ
  η : ℝ

section
variable [Target] [BaseStation] [BiGauge]

structure Aligned (s : Plan) : Prop where
  ok : BaseOK
  cd : ∀ x : V 4, rad (sp x) ≤ 0.1325 → ContDiffAt ℝ ord BaseStation.i x
  sliced : ∀ p ∈ Launch.seam, Sliced (BaseStation.gi p)
  smooth : ∀ p ∈ Launch.seam, ContDiffAt ℝ ∞ BiGauge.i p
  period : BaseStation.P = s.d.T
  static : BiGauge.i = s.d.static
  rule : Cal.SeamRule s.cost

def High (J Q : ℕ) (c : Camera) (h : ℝ) : Prop :=
  ∀ (i : ℕ) (x : V 3), rad x ≤ 0.1323 →
    Hit J (tx 0 x) (c.printout i) (h ^ Shine.exposure J)⁻¹ ∧
    Hit J (tx 0 x) (Ein.C c.static (c.printout i)) (h ^ Q) ∧
    Hit J (tx 0 x) (Ein.F c.static (c.printout i)) (h ^ Q)

def Close (c : Camera) (η : ℝ) : Prop :=
  ∀ x, rad (sp x) ≤ 0.1325 → Hit ord x (decode ∘ c.U - BaseStation.i) η

/-- A single take already has seam accuracy for all choices of seam,
with one fixed choice of cost bound. -/
structure Clear (s : Plan) (t : Take) : Prop where
  console : t.c.toConsole = s.d
  on : Segment.OnAir t.c s.f t.h 1
  close : Close t.c t.η
  high : High s.J s.Q t.c t.h
  le : t.h ≤ t.η

structure Fine (s : Plan) (t : Take) : Prop extends Clear s t where
  encodes : Camera.Encodes s.f.j s.f.book.B (s.f.ε t.h)
  tiny : s.f.ε t.h ≤ 1 / 4

/-- Takes of increasing accuracy, for a common anchor and with common settings. -/
structure SetUp (s : Plan) (t : ℕ → Take) : Prop extends Aligned s where
  takes : ∀ n, Fine s (t n)
  tends : Tendsto (fun n => (t n).η) atTop (𝓝 0)

def Available : Prop := ∃ s t, SetUp s t

end

open SmoothBranching.Ultra

class Dailies [Target] [Anchor] : Prop where
  ev : Ev (fun [_] => @Available _ Anchor.base Anchor.gauge)

/-! ## Extraction of takes -/

section
variable [Target] [BaseStation] [BiGauge]

private theorem extract {s : Plan} (a : Aligned s)
    (raw : ∀ η > 0, ∃ t, Clear s t ∧ t.η = η) :
    Available := by
  obtain ⟨r, pr, enc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((Camera.encodes s.f.j s.f.book.B).and (Ioc_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)))
  change 0 < r at pr
  obtain ⟨u, -, pos, tends⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose t clear eq using fun n => raw _ (lt_min (pos n) pr)
  refine ⟨s, t, a, fun n => ?_, ?_⟩
  · have c := clear n
    have sm : s.f.ε (t n).h ≤ (t n).h :=
      pow_le_of_le_one c.on.tiny.1.le c.on.tiny.2.le c.on.positive.ne'
    obtain ⟨h, b⟩ := enc (show s.f.ε (t n).h ∈ Ioc 0 r from
      ⟨pow_pos c.on.tiny.1 _, sm.trans (c.le.trans ((eq n).trans_le (min_le_right ..)))⟩)
    exact ⟨c, h, b.2⟩
  · simpa only [eq, min_eq_left pr.le] using tends.min (tendsto_const_nhds (x := r))

end

open SmoothBranching.CPU SmoothBranching.Param

section
open scoped SmoothBranching.Ultra.Grow
variable [Clock] [ClockOK] [Scale]

private def Frost : Prop :=
  Ev (∀ t, Param.Y ≤ yr t ∧ hc t = hh)

private lemma Frost.alive (fr : Frost) (t : Hy ℝ) : Alive t := by
  have b := fr.all t
  apply alive_iff.mpr
  exact ⟨late_Y.mono b.left, filter_all _ => (¡(hc_pos t)).trans_eq (¡b.right), by ugrow [b.right]⟩

private lemma Frost.small (fr : Frost) {r : Hy ℝ}
    (sr : Std TicketLvl r) (pr : Ev (0 < r)) : Ev (hh ≤ r) :=
  let a := fr.alive 0
  filter_all _ => ((inv_lt_inv₀ ¡pr ¡a.ok.pos).mp ¡(a.huge_ticket _ (sr.map Inv.inv))).le

variable [Target]

-- As in `Shine.sharp_ev`, here all frames.

private lemma high [ReducedAPI] (fr : Frost) {c : Hy Camera} {w : Hy Stockroom}
    (h : Shine c w 1) (shield : Shield c) {k q : Hy ℕ} (sk : Std YY k) (sq : Std YY q) :
    Ev (High k q c hh) := by
  refine ev_forall.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have a := fr.alive (i * c.T)
  obtain ⟨b, t⟩ := h.sharp shield a hx k sk
  have e := a.ok.powb_strict_iff.mp t _ (sq.map Nat.cast)
  simp only [Real.rpow_natCast] at e
  exact filter_all _ => by
    obtain ⟨cd, hi⟩ := (¡b)
    have hi' := (jnorm_prodMk cd.fst cd.snd).symm.trans_le hi
    have lo := (jnorm_prodMk cd.snd.fst cd.snd.snd).symm.trans_le ((le_abs_self _).trans (¡e).le)
    exact ⟨⟨cd.fst, (max_le_iff.mp hi').1⟩,
      ⟨cd.snd.fst, (max_le_iff.mp lo).1⟩, ⟨cd.snd.snd, (max_le_iff.mp lo).2⟩⟩

private lemma dailies_of [ReducedAPI] [Anchor] (fr : Frost)
    (base : Std TicketLvl Anchor.base) {c : Hy Camera} {w : Hy Stockroom} {s : Hy Plan}
    (ss : Std YY s) (h : Shine c w 1) (shield : Shield c)
    (aligned : Ev (fun [_] => @Aligned _ Anchor.base Anchor.gauge s))
    (on : Ev (c.toConsole = s.d ∧ Segment.OnAir c s.f hh 1))
    (close : ∀ η : Hy ℝ, Std TicketLvl η → Ev (0 < η) →
      Ev (fun [_] => @Close _ Anchor.base c η)) :
    Dailies := by
  have raw : Ev (fun [_] => ∀ η > 0, ∃ t, @Clear _ Anchor.base s t ∧ t.η = η) := by
    have hi := high fr h shield (ss.map Plan.J) (ss.map Plan.Q)
    have test := base.map₂ (ss.mono YY_le_TicketLvl)
      (fun b s η => 0 < η → ∃ t, @Clear _ b s t ∧ t.η = η)
    refine test.ev_forall.mpr fun η se => ev_imp.mpr fun pe => ?_
    exact filter_all _ =>
      letI := Anchor.base
      ⟨⟨c, hh, η⟩, ⟨¡on.left, ¡on.right, ¡(close η se pe), ¡hi, ¡(fr.small se pe)⟩, rfl⟩
  exact ⟨filter_all _ => @extract _ Anchor.base Anchor.gauge s ¡aligned ¡raw⟩

end

section
open SmoothBranching.Cal SmoothBranching.Interior.Film
open SmoothBranching.Stab hiding Console

variable [Target] [Bench] [Scope] [Stock] [Cal.Device] [Cal.Program]
    [Anchor] [AnchorI] [Built]
    [Annual] [AnnualOK] [Prototype] [CPU.Drum] [Formal] [DrumOK] [DeviceOK] [CbLow]
    [DrumForecast] [DrumClean]

private lemma low [Scale] (fr : Frost) (p : Hy Pack) (η : Hy ℝ)
    (se : Std TicketLvl η) (pe : Ev (0 < η)) :
    Ev (fun [_] => @Close _ Anchor.base (Premier.negative p) η) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  let label : Hy Plate := cal.label (cal.cycle (x 0))
  have here := flash (.current (fr.alive (x 0))) hx
  have pos := pe.mono half_pos
  have st := se.map (· / 2)
  have near := AnchorI.close (AnnualOK.late label) st pos
  filter_upwards [here, hx, near, fr.small st pos] with _ h r c e
  have e₁ := (h.of_le (show ord ≤ panel from Nat.le_add_right ..)).mono e
  have e₂ : Hit ord x (decode ∘ uT (ticket label) - Anchor.base.i) (η / 2) :=
    ⟨c.contDiffAt x r, c.bound x r⟩
  simpa only [label, sub_add_sub_cancel, add_halves] using! e₁.add e₂

variable [DrumActual] [Attic] [VaultOK] [ActualLease]
    [Interior.High.TestAPI] [Response.API]
    [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stab.Stage] [Gear.Climate]
    [Venue] [Display] [CoreSeed] [Channel] [ChannelOK] [StockOK] [TransmissionChannel]
    [Ha.WardAPI] [Ha.SiegeAPI]
    [Segment.API] [ReducedAPI]

theorem dailies [Cal.Frozen] : Dailies := by
  let : Scale := ⟨hc 0⟩
  have fr : Frost := .of_forall fun t =>
    ⟨(frozen_year t).ge, (frozen_hc t).trans (frozen_hc 0).symm⟩
  obtain ⟨p, w⟩ := premiere
  obtain ⟨f, sf, open_⟩ := Segment.API.openLines fr w.shine
    (action w.time_std w.positive w.compatible)
  obtain ⟨cost, sc, paid⟩ := AnchorI.rule
  let s : Hy Plan := ⟨p.d, f, cost⟩
  have ss : Std YY s := w.d_std.map₂ (sf.map₂ sc Prod.mk) fun d v => Plan.mk d v.1 v.2
  refine dailies_of fr AnchorI.base ss w.shine w.shield ?_
    (filter_all _ => ⟨rfl, ¡open_.right⟩) (low fr p)
  exact filter_all _ => by
    let := Anchor.base
    let := Anchor.gauge
    refine ⟨¡AnchorI.ok, ¡AnchorI.cd, ¡AnchorI.sliced, ¡AnchorI.smooth,
      (¡AnchorI.period).trans (¡w.work).period.symm, ?_, ¡paid⟩
    change Anchor.gauge.i = p.d.setup.localS.uncurry
    rw [(¡w.work).setup]
    exact ¡AnchorI.setup

end

/-! ## Launch parameter settings for any starting frames -/

@[instance_reducible]
def Plan.scene (s : Plan) (t : ℕ → Take) : Scene := ⟨fun n => (t n).h, s.f.j, s.q⟩
def Take.seed (t : Take) (i : ℕ) := decode ∘ t.c.plate i

section One

variable [Target] [BaseStation] [BiGauge]
  {s : Plan} (al : Aligned s) {t : Take} (f : Fine s t)

include f

omit [BiGauge] in
private lemma Fine.seed_cd (i : ℕ) (x) : ContDiffAt ℝ ∞ (t.seed i) x :=
  decode_cd (f.on.smooth.contDiffAt.comp x (contDiffAt_id.add contDiffAt_const))

include al

lemma Fine.period : BaseStation.P = t.c.T :=
  al.period.trans (congrArg Console.T f.console.symm)

lemma Fine.static : BiGauge.i = t.c.static :=
  al.static.trans (congrArg Console.static f.console.symm)

lemma Fine.periodic (i : ℕ) : Function.Periodic BaseStation.i (t.c.zv i) := by
  let := al.ok
  unfold zv
  rw [← f.period al, show tx (i * BaseStation.P) (0 : V 3) = i • tx BaseStation.P 0 by
    simpa only [smul_zero, Nat.cast_smul_eq_nsmul] using tx_smul BaseStation.P (0 : V 3) i]
  exact BaseOK.period_i.nsmul i

lemma Fine.hit (i : ℕ) {x : V 4} (hx : rad (sp x) ≤ 0.1325) :
    Hit ord x (t.seed i - BaseStation.i) t.η := by
  have h := f.close (x + t.c.zv i) (by rwa [sp_add, sp_zv, add_zero])
  rw [show t.seed i - BaseStation.i =
      fun y => (decode ∘ t.c.U - BaseStation.i) (y + t.c.zv i) by
        funext y; simp only [Pi.sub_apply, f.periodic al i y]; rfl]
  exact ⟨h.1.comp x (contDiffAt_id.add contDiffAt_const),
    (jnorm_comp_add_right ..).trans_le h.2⟩

end One

namespace SetUp
open SmoothBranching.Extensions

variable [Target] [BaseStation] [BiGauge] {s : Plan} {t : ℕ → Take}
  (p : SetUp s t) (a : ℕ → ℕ)
include p

lemma timing : s.d.Timing := (p.takes 0).console ▸ (p.takes 0).on.book.toTiming
lemma d_pos : 0 < s.f.d := (p.takes 0).on.positive

lemma h_tends : Tendsto (fun n => (t n).h) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds p.tends
    (fun n => (p.takes n).on.tiny.1.le) (fun n => (p.takes n).le)

lemma budget : Tendsto (fun n => (t n).h ^ s.q) atTop (𝓝 0) := by
  have h : 0 < s.q := Nat.mul_pos p.d_pos (Nat.add_pos_right _ (by decide))
  simpa only [zero_pow h.ne'] using p.h_tends.pow s.q

private lemma seed_tends {x} (hx : rad (sp x) < 0.1325) :
    TendsCAt ord atTop (fun n => (t n).seed (a n)) BaseStation.i x := by
  refine .of_tendsto_jnorm_sub (p.cd x hx.le)
    (.of_forall fun z => ((p.takes z.1).seed_cd _ _).of_le (WithTop.coe_le_coe.mpr le_top)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (p.tends.comp tendsto_fst) (.of_forall fun _ => jnorm_nonneg ..) ?_
  have h := (continuous_rad.comp continuous_sp).continuousAt (x := x)
  exact (tendsto_snd.eventually (h.eventually (ge_mem_nhds hx))).mono
    fun z hz => ((p.takes z.1).hit p.toAligned _ hz).2

local notation "P" => BaseStation.P

private lemma paste :
    ∃ _ : BiSeries, ∀ n x, |x 0| < P / 2 → BiSeries.i n x = (t n).seed (a n) x := by
  let := p.ok
  let k (y : V 4) := (SmoothBranching.cycle P (y 0 + P / 2)).toNat
  refine ⟨⟨fun y => (t (k y)).seed (a (k y)) (y - tx ((k y) * P) 0), 0, 0⟩, fun n x hx => ?_⟩
  have e : SmoothBranching.cycle P ((tx (n * P) 0 + x : V 4) 0 + P / 2) = n := by
    rw [cycle_eq_iff BaseOK.P_pos, Pi.add_apply, tx_zero, Int.cast_natCast, add_assoc]
    obtain ⟨l, r⟩ := abs_lt.mp hx
    exact ⟨le_add_of_nonneg_right (neg_le_iff_add_nonneg.mp l.le),
      add_lt_add_right ((add_lt_add_left r _).trans_eq (add_halves _)) _⟩
  simp only [BiSeries.i, k, e, Int.toNat_natCast, add_sub_cancel_left]

open SmoothBranching.Launch

omit p [Target] [BaseStation] [BiGauge] in
private lemma weight {x : V 4} {k : ℕ∞ω} :
    ContDiffAt ℝ k (fun y : V 4 => Real.exp (2 * stamp 0 (y 0))) x :=
  (contDiffAt_const.mul ((contDiff_apply ℝ ℝ 0).contDiffAt.neg.add contDiffAt_const)).exp

omit p [Target] [BaseStation] [BiGauge] in
private lemma toBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : V 4 → E} {k : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y, rad y ≤ 0.1323 → Hit k (tx 0 y) f b)
    (e : ∀ y, g =ᶠ[𝓝 (tx 0 y)] f) : CBall k seam g b :=
  ⟨hb, by rintro _ ⟨y, r, rfl⟩; exact (h y r).1.congr_of_eventuallyEq (e y),
    by rintro _ ⟨y, r, rfl⟩; exact (jnorm_congr (e y)).trans_le (h y r).2⟩

lemma launch :
    let _ := s.scene t
    ∃ _ : BiSeries, ReadyToSplice ∧
      ∀ n y, BiSeries.i n =ᶠ[𝓝 (tx 0 y)] (t n).seed (a n) := by
  intro sc
  obtain ⟨series, pasted⟩ := p.paste a
  let := p.ok
  have strip (y : V 3) : ∀ᶠ x in 𝓝 (tx 0 y), |x 0| < P / 2 :=
    (continuous_apply 0).abs.continuousAt.eventually
      (gt_mem_nhds ((abs_zero).trans_lt (half_pos BaseOK.P_pos)))
  have germ n y := (strip y).mono fun x hx => pasted n x hx
  refine ⟨series, p.rule ?_ s.D ?_, germ⟩
  · refine ⟨.of_forall (fun n => (p.takes n).on.tiny.1), p.h_tends,
      p.smooth, p.sliced, ?_, .of_forall fun n => ?_, .of_forall fun n => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have ht : TendsCAt ord atTop BiSeries.i BaseStation.i (tx 0 y) :=
        (p.seed_tends a (by rw [sp_tx]; exact hy.trans_lt (by norm_num))).congr
          ((tendsto_snd.eventually (strip y)).mono fun z hz => (pasted z.1 z.2 hz).symm) .rfl
      have hm : ContDiff ℝ ord (fun x : ℝ × Mat 4 4 => x.1 • x.2) :=
        contDiff_fst.smul contDiff_snd
      have h := (weight.tendsCAt.prodMk ht).andThen hm.contDiffAt.tendsCAt
      exact h.of_le (Nat.cast_le.mpr (Nat.add_le_add_left (by decide) _))
    · rintro _ ⟨y, -, rfl⟩
      exact weight.smul (((p.takes n).seed_cd _ _).congr_of_eventuallyEq (germ n y))
    · rintro _ ⟨y, -, rfl⟩
      filter_upwards [germ n y] with x he
      unfold protoPhys contracting; rw [he]; exact (decode_sym _).smul _
  · refine .of_forall fun n => ?_
    have f := p.takes n
    rw [f.static p.toAligned]
    have hp := pow_nonneg f.on.tiny.1.le
    have hi := f.high (a n)
    have e y : protoPhys n =ᶠ[𝓝 (tx 0 y)] (t n).c.printout (a n) :=
      (germ n y).mono fun x hx => congrArg (_ • ·) hx
    exact ⟨toBall (inv_nonneg.mpr (hp s.D)) (fun y r => (hi y r).1) e,
      toBall (hp s.Q) (fun y r => (hi y r).2.1) fun y =>
        (e y).eventuallyEq_nhds.mono fun _ eq => Ein.C_congr .rfl eq,
      toBall (hp s.Q) (fun y r => (hi y r).2.2) fun y =>
        (e y).eventuallyEq_nhds.mono fun _ eq => Ein.F_congr .rfl eq⟩

end SetUp
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Replay.dailies

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Replay
