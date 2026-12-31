module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Glass.LensStudio
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Alignment
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.BillsOnJetOnlyBoxes
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Theory

/-!
# Binning and patch data; through-patch plots; tickets and oracle

Given the chart's issued grid, a Board of lens/kick designs.
We need no mask nonvanishing when we validate *full* lens and
kick anywhere on the island. After the spatial plot analysis we
assemble:

* a pressure oracle for the chart, with the required nonvanishing
  response and spatial bounds;
* sharp-arena access and tickets (single and double shots), as soon
  as we identify the arena on this patch.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Glass

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Estimates FastMatrix
open PlaneKinematics Sharp KernelSynthesis PressureLaw

-- Calibrate lemmas under common hypotheses throughout each stage.

variable [Scale] [p : Params] [HarmonicTransfer.FarApart]

variable [Trip]
open Trip Beam GramTriple Loom

open Terminal (units)
open Index

namespace Studio

variable {ι : Type} [Index ι] (j : Studio)

def wish (f : ι → 𝓡) (i) (x) := request (j.o x) (f i)
def fix (f : 𝓡) (b : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) : Fix := ⟨j.o x, f, b x⟩
def set (g : Grid ι) (i) := j.fix (g.focus i) (g.b i)
abbrev field (j : Studio) (ι : Type) [Index ι] := (count ι).idx ×ˢ j.U

namespace Ready

variable {j} (H : j.Ready)
include H

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {U : Set X} {x : X → AsymptoticVector3} (n : NearlyInternalOn x U) (m : MapsTo x U j.U)
include n m

section

omit [HarmonicTransfer.FarApart]

lemma reel_forms (a) : Reel U (fun z t => j.forms a (t, x z)) :=
  ⟨(H.forms a).ni.comp (NearlyInternalOn.id.snd.prod (joint_const n))
      (fun _ hp => ⟨route hp.2, m hp.1⟩),
    fun z hz t ht => H.positive a (t, x z) ⟨route ht, m hz⟩⟩

-- Change forms only now, not under NI; keeps defeq cheap.
lemma reel (a) : Reel U (fun z => (j.o (x z)).g a) := H.reel_forms n m a

lemma request_ni {t} (i : NearlyInternalOn t U) (ht : MapsTo t U tape) :
    NearlyInternalOn (fun z => request (j.o (x z)) (t z)) U :=
  let w := H.reel n m α
  ((NearlyInternalOn.const _).mul (joint_at w.clock (.const _) (fun _ _ => Lineup.turn_tape))).div
    (joint_at w.D i ht) (fun _ hz => (w.pos _ hz _ (ht hz)).2.ne')

end

end

lemma request_disc {s} (w : Sweep j.U .raw s) {t} (ht : t ∈ road) :
    Disc (fun z => request (j.o (s.atZ z)) t) := by
  simp only [request, div_eq_mul_inv]
  exact ((Disc.const _).mul (H.clock w .base turn_mem)).mul (H.pane w .base t ht).invD

lemma target {f : ι → 𝓡} (t : Timing f) : Target j.chart (j.wish f) := by
  have ft := fun i => wide_tape (focus_wide (t.mem i))
  refine Bill.jet_of_disc (steps_region H.width_target)
    (H.request_ni NearlyInternalOn.id.snd (fun _ hp => hp.2)
      (t.varies.ni.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)) (fun _ _ => ft _))
        (by trop []) ?_ ?_
  · exact fun i => H.width_target.lines _ (fun _ a =>
      H.request_disc a.target.turn (route (ft i)))
  · intro i x hx
    rw [wish]
    trop [price (H.ray _ hx) (t.mem i)]

end Ready

/-- Single appointment. -/
structure Row (f : 𝓡) (b : AsymptoticVector3 → 𝓡) : Prop where
  ready : j.Ready
  time : f ∈ focusRange
  law : ∀ x ∈ j.U, (j.fix f b x).Law
  ni : NearlyInternalOn b j.U
  disc : ∀ s, Sweep j.U .gear s → Disc (fun z => b (s.atZ z))

/-- Whole appointment family. -/
structure Board (g : Grid ι) : Prop where
  row : ∀ i, j.Row (g.focus i) (g.b i)
  lineup : Lineup (j.field ι) (fun p => j.set g (decode p.1) p.2)

namespace Row

variable {j f b} (h : Row j f b)
include h

omit [HarmonicTransfer.FarApart] in
lemma center : f ∈ tape := wide_tape (focus_wide h.time)

omit [HarmonicTransfer.FarApart] in
lemma sweep {s w} (k : Sweep j.U w s) :
    Lineup units (fun z => j.fix f b (s.atZ z)) :=
  let n : NearlyInternalOn s.atZ units :=
    (NearlyInternalOn.const _).add (NearlyInternalOn.id.smul (.const _))
  ⟨fun _ hz => h.law _ (k.through hz), .const _, h.ni.comp n k.through,
    fun a _ => (h.ready.reel n k.through a).ni⟩

end Row

namespace Ready

variable {j} (H : j.Ready)
include H

lemma board_of_law {g : Grid ι} (k : g.OK j.chart)
    (law : ∀ i, ∀ x ∈ j.U, (j.set g i x).Law) :
    j.Board g where
  row i :=
    let t := k.price.tab i
    ⟨H, k.mem i, law i, t.reg.ni,
      fun _ w => t.jet_disc (steps_region H.width_gear) w.center w.shift⟩
  lineup :=
    ⟨fun _ hp => law _ _ hp.2,
      k.timing.ni.comp NearlyInternalOn.id.fst (fun _ hp => hp.1), k.price.store.idx.ni,
      fun a _ => (H.reel NearlyInternalOn.id.snd (fun _ hp => hp.2) a).ni⟩

lemma board {κ : Type} [Index κ] {g : Grid (ι × κ)} {f : ι → 𝓡}
    (k : g.Issued j.chart f (j.wish f)) : j.Board g := by
  refine H.board_of_law k.toOK (fun i x hx => ⟨H.ray x hx, k.mem i, ?_⟩)
  change ‖g.b i x - request (j.o x) (g.focus i)‖ ≤ _
  rw [k.focus i]
  exact (k.error.tab i).jet_norm hx

end Ready
end Studio

/-!
## Wide and narrow patches through final inclination

Through the two slots the *column* map can stay fairly wide. The final
inclined shape plot uses a narrower price; here it matters that it's
the ratio of lengths, not Gram entries, that competes with our narrowing.
-/

variable {t : 𝓡}

namespace Fix

/-- Pivot mounted columns. -/
def hub (d : Fix) (t) := d.mountP.push (d.F₁ t)

namespace Law

variable {d} (h : Law d)
include h

lemma hub_valid (ht : t ∈ road) : (d.hub t).Valid :=
  h.hit₁.post.valid h.full.valid ht

lemma hub_axis (ht : t ∈ road) : Band ‖(d.hub t).d‖ (R t)⁻¹ (cap 351.1) := by
  rw [← GramTriple.norm_D]
  change Band ‖(d.gP t).D‖ _ _
  rw [h.D_p ht]
  exact (h.true.all .base ht).D

lemma hub_length (ht : t ∈ road) :
    ‖(d.gP t).Q‖ = (‖(d.hub t).d‖ / ‖(d.hub t).ky‖) ^ 2 :=
  Ellipse.norm_Q (h.hub_valid ht)

lemma image_axis (ht : t ∈ road) : Band ‖(d.image t).d‖ (R t)⁻¹ (cap 351.1) := by
  rw [← GramTriple.norm_D]
  change Band ‖(d.g₂ t).D‖ _ _
  rw [h.D_see ht]
  exact (h.true.all .base ht).D

omit h [Trip] in
lemma late_price {z} (l : LateOK z) : ‖z‖ ≤ ‖B‖ ^ 2 * cap 729 := by
  have r : ‖z.r‖ = ‖z.Q‖ / ‖z.D‖ := norm_div _ _
  change max (max (max ‖z.Q‖ ‖z.η‖) ‖z.D‖) ‖z.T‖ ≤ _
  trop [r, l.r_bound, l.D_bound, l.D_lo, l.eta_bound, l.T_bound]

lemma receipt (ht : t ∈ finalWatch) : LateOK (d.wire.state (d.o.g α) t) :=
  h.state_eq (watch_tape ht) ▸ h.reading (route (watch_tape ht)) ht.1

omit h [Trip] in
lemma focus_price {z} (l : Focus.OK z) : ‖z.2‖ ≤ cap 729 := by
  change max ‖z.D‖ ‖z.L‖ ≤ _
  trop [l.D_bound, l.L_bound]

variable {d'} (h' : Law d')
include h'

lemma hub_uniform (ht : t ∈ road) :
    ‖(d.hub t).ky‖ ≤ ‖(d'.hub t).ky‖ * cap 653 := by
  have info := And.intro (h.hub_axis ht) (h'.hub_axis ht)
  have eq := And.intro (h.hub_length ht) (h'.hub_length ht)
  rcases le_total t crest with a | a
  · trop [eq, info, h.clear_first ht a, h'.clear_first ht a]
  · trop [eq, info, h.clear_last ht a, h'.clear_last ht a]

/-- Wide dark-angle loss paid after the kick. -/
lemma image_uniform (ht : t ∈ road) :
    ‖(d.image t).ky‖ ≤ ‖(d'.image t).ky‖ * kp 0.84 := by
  rw [(h.valid ht).norm_ky, (h'.valid ht).norm_ky]
  trop [h.image_axis ht, h'.image_axis ht, h.window ht, h'.window ht]

end Law
end Fix

/-! For the signal argument: even over the full history, the clock measured
in widths isn't too expensive; with narrowing we'll have it flat enough
for composition with the toot. -/

namespace Call

omit p [HarmonicTransfer.FarApart] [Trip] in
lemma pitch_disc (c : Call) (B : Toot c.bump)
    {r : 𝓡 → 𝓡} (dr : Disc r) (stay : ∀ z ∈ units, ‖r z - r 0‖ ≤ 1) :
    Disc (fun z => dirDerivWithin univ 1 c.note (r z)) := by
  refine dr.compose_cjet zero_lt_one (fun _ hz => stay _ (unit_mem hz))
    (((c.regular B).cd uniqueDiffOn_univ 1).mono (subset_univ _))
    (A := 1 * (max ‖r 0‖ 1) ^ c.j) ?_
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  refine JetBound.cd (JetBound.mul ?_ ((JetBound.id (by trop [hy])
    (fun _ hv => le_trans hv (le_max_right _ _))).pow c.j)) (show ‖(1 : 𝓡)‖ ≤ 1 by simp)
  exact JetBound.comp_linear (c.facing • ContinuousLinearMap.id 𝓡 𝓡)
    (B.unit _) (fun v hv => show ‖c.facing * v‖ ≤
      1 by rw [norm_mul, c.facing_norm, one_mul]; exact hv)

end Call

lemma Fix.Law.y_size {d : Fix} (H : d.Law) (c) (ht : t ∈ road) :
    ‖d.y c t‖ ≤ kp 0.83 := by
  have sight := view c.θ
  change Sight c.a at sight
  rw [Fix.y, Fix.width]
  trop [H.true.elapsed sight ht, H.true.elapsed sight H.f_mem,
    (H.true.all sight H.f_mem).Q, after_gate H.f_gate]

/-! Spatial plots: passing through two rotations. -/

namespace Studio.Row

variable {j : Studio} {f b} (h : j.Row f b) {s : Slit}
include h

local notation "d" => j.fix f b
local notation "d[" z "]" => j.fix f b (s.atZ z)

omit [HarmonicTransfer.FarApart] in
lemma along {w} (k : Sweep j.U w s) {z} (hz : z ∈ units) : d[z].Law :=
  h.law _ (k.through hz)

section
variable (k : Sweep j.U .gear s)
include k

lemma power : Disc (fun z => d[z].L) := by
  simp only [Fix.L, div_eq_mul_inv]
  exact (h.disc _ k).mul (h.ready.stem k.gear.target)

section

omit [HarmonicTransfer.FarApart]

lemma pivot : Disc (fun z => d[z].pivot) :=
  ((h.disc _ k).neg.prodMk (.const _)).prodMk (.const _)

lemma hinge : Disc (fun z => d[z].h) :=
  (Disc.const _).add ((Disc.const _).mul (h.disc _ k))

lemma tip : Disc (fun z => d[z].tip) :=
  ((Disc.const _).prodMk (h.hinge k).neg).prodMk ((Disc.const _).prodMk (h.disc _ k).neg)

end

lemma pin : Disc (fun z => d[z].h⁻¹) :=
  disc_inv_uniform (h.hinge k) (fun _ hz => (h.along k hz).hinge)

lemma slope : Disc (fun z => tangentSlope α d[z].b) := by
  simp only [tangentSlope, div_eq_mul_inv]
  have a : Disc (fun z => 1 - α * d[z].b) :=
    (Disc.const _).sub ((Disc.const _).mul (h.disc _ k))
  exact (h.disc _ k).mul (disc_inv_uniform a (fun _ hz => (h.along k hz).denominator))

omit [HarmonicTransfer.FarApart] in
lemma mountP : Disc (fun z => d[z].mountP) :=
  disc_rotate (.const (mount j.e α)) (h.pivot k)

lemma F₁ (ht : t ∈ road) : Disc (fun z => d[z].F₁ t) :=
  h.ready.lens k.gear.target.turn .base (h.power k) ht

lemma hub (ht : t ∈ road) : Disc (fun z => d[z].hub t) :=
  disc_push (h.mountP k) (h.F₁ k ht)

end

lemma paneP (k : Sweep j.U .pivot s) : RoadPane (fun z => d[z].gP) :=
  fun t ht => k.pane Width.pivot_room h.ready.width_gear (fun x => (d x).hub t)
    (fun _ w => h.hub w ht)
    (fun _ hx => (h.law _ hx).hub_valid ht)
    (cap 653) (by tfast)
    (fun _ hx _ hy => by trop [(h.law _ hx).hub_axis ht, (h.law _ hy).hub_axis ht])
    (fun _ hx _ hy => (h.law _ hx).hub_uniform (h.law _ hy) ht)

section
variable (k : Sweep j.U .frame s)
include k

lemma pulse_inv : Disc (fun z => (pathT d[z].gP f)⁻¹) :=
  k.inv Width.frame_room h.ready.width_pivot (fun x => pathT (d x).gP f)
    (fun _ w => (h.paneP w).clock (fun _ hz => (h.along w hz).rollsP.toMoves)
      (route h.center))
    (cap 721) (by tfast) (fun x hx y hy => by
      change ‖pathT (d x).gP (d x).f‖ ≤ ‖pathT (d y).gP (d y).f‖ * _
      trop [(h.law _ hx).parked, (h.law _ hy).parked])

lemma gain : Disc (fun z => d[z].C) := by
  simp only [Fix.C, div_eq_mul_inv]
  exact (((Disc.const _).mul (h.pin k.frame.pivot)).sub
    (h.paneP k.frame _ (route h.center)).η).mul (h.pulse_inv k)

lemma kick : Disc (fun z => d[z].kick) :=
  (h.slope k.frame.pivot).prodMk (h.gain k)

lemma focus : Disc (fun z => d[z].focus) := by
  have m := route h.center
  have w := k.frame.pivot
  have p := h.ready.pane w.gear.target.turn .base f m
  simp only [Fix.focus, mul_inv, ← inv_pow]
  exact ((Disc.const f).prodMk (((h.pin w).pow 2).mul
    (h.paneP k.frame f m).invr)).prodMk (p.D.prodMk (h.power w))

lemma F₂ (m) (ht : t ∈ road) : Disc (fun z => d[z].F₂ m t) :=
  disc_hit (h.mountP k.frame.pivot) (F := fun z => d[z].F₁)
    (fun _ hz => (h.along k hz).hit₁.post)
    (fun _ ht => h.F₁ k.frame.pivot ht) (h.paneP k.frame)
    ((Disc.const m).mul (h.gain k))
    (fun _ hz => (h.along k hz).hit₂ m) ht

lemma image (ht : t ∈ road) : Disc (fun z => d[z].image t) :=
  disc_push (.const (mount j.e α₂)) (h.F₂ k 1 ht)

end

section
variable (k : Sweep j.U .watch s)
include k

lemma pane₂ : RoadPane (fun z => d[z].g₂) :=
  fun t ht => k.pane Width.watch_room h.ready.width_frame (fun x => (d x).image t)
    (fun _ w => h.image w ht)
    (fun _ hx => (h.law _ hx).valid ht)
    (kp 0.84) (by tfast)
    (fun _ hx _ hy => by trop [(h.law _ hx).image_axis ht, (h.law _ hy).image_axis ht])
    (fun _ hx _ hy => (h.law _ hx).image_uniform (h.law _ hy) ht)

lemma reel_plot :
    ReelPlot (fun z => d[z]) (fun z => d[z].o.g α) := by
  have w := k.watch.frame.pivot
  have g := h.sweep k
  exact ⟨g, g.reel .base, (h.ready.pane w.gear.target.turn .base).lit,
    h.power w, h.pivot w,
    fun _ ht => ((h.paneP k.watch.frame).lit _ ht).congr
      (fun _ hz => (h.along k hz).pivot_eq ht),
    h.gain k.watch, h.tip w,
    fun _ ht => ((h.pane₂ k).lit _ ht).congr
      (fun _ hz => (h.along k hz).final_eq ht)⟩

end

-- Abstract the projection to avoid costly defeq checks on full plot terms.
omit h p [Trip] [HarmonicTransfer.FarApart] in
private lemma disc_state_D {g : 𝓡 → State} (dp : Disc g) :
    Disc (fun z => (g z).D) := dp.fst.snd

/-- In the slightly narrower aperture we can meet the late plot
hypothesis even with lens data in motion. -/
lemma reading_plot (k : Sweep j.U .voice s) :
    Terminal.Plot gate finish (fun z => d[z].focus)
      (fun z => d[z].wire.state (d[z].o.g α)) := by
  have small z (hz : z ∈ units) :
      max ‖d[z].focus.D - d[0].focus.D‖ ‖d[z].focus.L - d[0].focus.L‖ ≤ (cap 751)⁻¹ :=
    (k.shift_price Width.voice_room h.ready.width_watch (fun x => (d x).focus.2)
      (fun _ w => (h.focus w.watch).snd)
      (fun _ hx => Fix.Law.focus_price (h.law _ hx).focus) hz).trans (by trop [])
  have reel := h.reel_plot k.voice
  have time (z) : d[z].focus.time = f := rfl
  refine ⟨(fun _ hz => (h.along k hz).nominal), reel.group.focus, h.focus k.voice.watch,
    joint_watch (reel.group.state reel.input), fun _ ht => reel.state _ (watch_tape ht),
    fun z _ => (time z).trans (time 0).symm,
    fun _ hz => (max_le_iff.mp (small _ hz)).1,
    fun _ hz => (max_le_iff.mp (small _ hz)).2, ?_, ?_, ?_⟩
  · exact fun _ hz => (k.shift_price Width.voice_room h.ready.width_watch
      (fun x => (d x).focus.r)
      (fun _ w => (h.focus w.watch).fst.snd)
      (fun _ hx => (h.law _ hx).focus.r_bound) hz).trans (by trop [])
  · exact fun _ hz t ht => (k.shift_price Width.voice_room h.ready.width_watch
      (fun x => ((d x).wire.state ((d x).o.g α) t).D)
      (fun _ w => disc_state_D ((h.reel_plot w).state _ (watch_tape ht)))
      (fun _ hx => ((h.law _ hx).receipt ht).D_bound) hz).trans (by trop [])
  · exact fun _ hz t ht => (k.shift_price Width.voice_room h.ready.width_watch
      (fun x => (d x).wire.state ((d x).o.g α) t)
      (fun _ w => (h.reel_plot w).state _ (watch_tape ht))
      (fun _ hx => Fix.Law.late_price ((h.law _ hx).receipt ht)) hz).trans (by trop [])

/-!
## Pressure oracle through the short-path chain

The shape readers use both flags and both halves; here
we assemble their legality, nonzero tests and signal-field prices
on the nominal grid.
-/

variable (c : Call)

section
variable (k : Sweep j.U .raw s)
include k

lemma sensor : LitPane (fun z => d[z].o.g c.a) :=
  (h.ready.pane k (view _)).lit

lemma bandwidth : Disc (fun z => (d[z].width c)⁻¹) := by
  simp only [Fix.width, mul_inv]
  exact (h.sensor c k _ h.center).invQ.mul (.const _)

lemma y : LitDisc (fun z => d[z].y c) := by
  intro t ht
  simp only [Fix.y, div_eq_mul_inv]
  exact ((h.ready.clock k (view _) (route ht)).sub
    (h.ready.clock k (view _) (route h.center))).mul (h.bandwidth c k)

end

variable (k : Sweep j.U .voice s) (B : Toot c.bump)
include k B

lemma pitch (ht : t ∈ tape) : Disc (fun z => dirDerivWithin univ 1 c.note (d[z].y c t)) := by
  have w := k.mono Width.voice_raw
  exact c.pitch_disc B (h.y c w t ht) (fun _ hz =>
    (k.shift_price Width.voice_raw h.ready.width_raw (fun x => (d x).y c t)
      (fun _ a => h.y c a t ht) (fun _ hx => (h.law _ hx).y_size c (route ht)) hz).trans
        (by trop []))

lemma impulse : LitDisc (fun z => d[z].impulse c) := by
  intro t ht
  have w := k.mono Width.voice_raw
  have u := h.sensor c w
  simp only [Fix.impulse, Fix.pitch _ _ B, div_eq_mul_inv]
  exact ((Disc.const _).mul (u _ ht).D).mul
    (((u _ h.center).r.mul (h.bandwidth c w)).mul
      ((h.pitch c k B ht).mul ((Disc.const 1).mul (h.bandwidth c w))))

lemma pulse : LitDisc (fun z => d[z].pulse c) := by
  have u := h.sensor c (k.mono Width.voice_raw)
  have i := h.sweep k
  have p : LitDisc (fun z => d[z].push c) :=
    fun _ ht => (u _ ht).Q.mul (lit_intervalIntegral (i.impulse c B) (h.impulse c k B) c.tip _ ht)
  have tall : LitDisc (fun z => d[z].height c) :=
    lit_intervalIntegral (i.push c B) p c.tip
  have sway : LitDisc (fun z => d[z].sway c) :=
    fun _ ht => ((u _ ht).η.mul (tall _ ht)).sub
      (lit_intervalIntegral (g := fun z t => (d[z].o.g c.a t).η * d[z].push c t)
        ((i.sensor c).η.mul (i.push c B)) (fun _ ht => (u _ ht).η.mul (p _ ht)) c.tip _ ht)
  exact fun _ ht => (((u _ ht).Q.mul (tall _ ht)).prodMk (sway _ ht)).prodMk (.const _)

lemma beginTest : LitDisc (fun z => d[z].beginTest c) := by
  intro t ht
  have p := h.sensor c (k.mono Width.voice_raw) _ ht
  have rotated : Pane (fun z => c.sensor.rotate (d[z].o.g c.a t)) :=
    ((h.reel_plot k.voice).pane _ ht).congr (fun _ hz => (h.along k hz).returned (route ht) c)
  exact p.drotate (.const _) rotated.Q (h.pulse c k B t ht)

lemma answer [Terminal] [Terminal.Law] : Disc (fun z => d[z].answer c) :=
  (h.reel_plot k.voice).hear ((h.sweep k).beginTest c B) (h.beginTest c k B)
    c.side (h.reading_plot k)

end Studio.Row

namespace Studio

variable {ι : Type} (j : Studio) (g : Grid ι)

omit [HarmonicTransfer.FarApart] in
lemma toot (c : Call) (i x) :
    j.chart.toot c.bump c.θ x (g.focus i) c.side c.j = (j.set g i x).tone c := by
  unfold Chart.toot Chart.width
  rw [j.g, j.clock]
  rfl

omit [HarmonicTransfer.FarApart] in
lemma pulse (c : Call) (i x) :
    j.chart.pulse c.θ x c.side ((j.set g i x).tone c) = (j.set g i x).pulse c := by
  unfold Chart.pulse
  rw [j.g, j.clock]
  rfl

variable [Terminal]

def oracle : Oracle ι := fun i x => (j.set g i x).hear

omit [HarmonicTransfer.FarApart] in
lemma response (c : Call) (i x) :
    (j.oracle g).k j.chart c.bump g c.θ c.side c.j i x = (j.set g i x).answer c := by
  rw [Oracle.k, Chart.listen, j.toot, j.pulse, j.g]
  rfl

omit [HarmonicTransfer.FarApart] in
lemma signal (bump θ side) :
    (j.oracle g).k j.chart bump g θ side =
      fun n i x => (j.set g i x).answer ⟨θ, side, bump, n⟩ :=
  funext fun n => funext fun _ => funext fun _ => j.response g ⟨θ, side, bump, n⟩ _ _

namespace Board

variable [Index ι] {j g} (h : Board j g)
include h

omit [HarmonicTransfer.FarApart] [Terminal] in
lemma law (i) {x} (hx : x ∈ j.U) : (j.set g i x).Law := (h.row i).law _ hx

theorem ok [Terminal.Law] {bump} (B : Toot bump) : (j.oracle g).OK j.chart bump g where
  hearing i _ hx s := (h.law i hx).hearing s
  sensor i _ hx := (h.law i hx).sensor
  signal θ side := by
    rw [j.signal]
    let c (n) : Call := ⟨θ, side, bump, n⟩
    obtain ⟨p, hp, price⟩ := Fix.reception
    have fee := fun n i x (hx : x ∈ j.U) => price _ (h.law i hx) (c n) B
    refine ⟨fun n _ => h.lineup.answer (c n) B, fun n _ i =>
      (h.row i).ready.width_voice.lines (fun x => (j.set g i x).answer (c n))
        (fun _ w => (h.row i).answer (c n) w B), ?_, ?_⟩
    · exact fun i x hx => (fee 0 i x hx).1.trans' (by trop [hp.1])
    · intro n _ i x hx y hy
      change ‖(j.set g i y).answer (c n)‖ ≤ swift _ * ‖(j.set g i x).answer (c 0)‖
      trop [fee n i y hy, fee 0 i x hx, hp.1]

end Board
end Studio

/-!
## Projection of the lens to the sharp arena

Only uses the agreement of the arena with the studio data and a few
timing inclusions.
-/

abbrev patchWidth : Width := ⟨0.04, 800.8⟩

omit [Trip] in
lemma patch_room : Width.frame.Room patchWidth 0.005 := by constructor <;> tfast

omit [Trip] in
lemma wide_patch : Arena.wide ⊆ patchWidth.box := by
  intro v hv
  refine ⟨?_, by trop [hv.2]⟩
  rw [norm_asymptoticVector3]
  trop [hv.1, hv.2]

namespace Studio

variable (j : Studio) (w : Arena)

/-- Identification of this island with the arena where tickets are requested. -/
structure Maps : Prop where
  patch : w.patch ⊆ j.U
  domain : w.c.U' ⊆ road
  launch : w.c.a' = Trip.launch
  depth : w.r = Trip.R
  e : w.e = j.e
  short : ∀ x, w.N x = (j.o x).F
  late : w.late ⊆ road
  after : w.late ⊆ Ici gate
  night : w.c.S ⊆ road
  moon : ∀ t s, w.moon t s → t ≤ hand 1 ∧ s ≤ hand 1 ∧ ‖s - t‖ ≤ (slow 205)⁻¹

def panel (f : 𝓡) (b : AsymptoticVector3 → 𝓡) : Lens :=
  ⟨fun x => (j.fix f b x).L, fun x => (j.fix f b x).kick, fun x => (j.fix f b x).focus⟩

namespace Maps

variable {j w} (m : Maps j w)
include m

omit [HarmonicTransfer.FarApart] in
lemma one (a L x) : w.one a L x = (j.o x).lens a L := by
  rw [Arena.one, m.short, m.e, m.launch]; rfl

lemma span (H : j.Ready) (F : AsymptoticVector3 → Sharp.Path)
    (columns : ∀ x ∈ j.U, ∀ t ∈ road, Columns j.e (F x t) (R t))
    (disc : ∀ t ∈ road, ∀ s, Sweep j.U .frame s → Disc (fun z => F (s.atZ z) t)) :
    w.Panel F where
  columns _ hx _ ht := by
    rw [m.e, m.depth]
    exact columns _ (m.patch hx) _ (m.domain ht)
  disc x hx t ht v hv :=
    H.width_frame.lines (fun x => F x t) (disc t (m.domain ht))
      x (m.patch hx) v (patch_room.subset (wide_patch hv))

lemma access (H : j.Ready) : w.Access where
  strong a ha L c := by
    rw [funext (m.one a L)]
    exact m.span H _ (fun _ hx _ => (H.ray _ hx).columns ha c)
      (fun _ ht _ k => H.lens k.frame.pivot.gear.target.turn ha (.const _) ht)
  wedge a ha L c x hx t ht := by
    rw [m.one]
    exact (H.ray _ (m.patch hx)).wedge ha c (m.late ht) (m.after ht)

variable {f : 𝓡} {b : AsymptoticVector3 → 𝓡}

omit [HarmonicTransfer.FarApart] in
lemma start (x) :
    (j.panel f b).start w x = (j.fix f b x).F₁ :=
  m.one _ _ x

omit [HarmonicTransfer.FarApart] in
lemma frame (amp x) :
    (j.panel f b).frame w amp x = (j.fix f b x).F₂ amp := by
  rw [Lens.frame, m.start, m.e, m.launch]
  rfl

lemma ticket (h : j.Row f b) : (j.panel f b).Ticket w where
  power _ hx := (h.law _ (m.patch hx)).cost
  kick _ hx := (h.law _ (m.patch hx)).brake
  panel amp ha := by
    rw [funext (m.frame amp)]
    exact m.span h.ready _ (fun _ hx _ => (h.law _ hx).columns ha)
      (fun _ ht _ k => h.F₂ k amp ht)
  low_kick x hx := by
    rw [m.start, m.e]
    intro t ht s hs moon
    obtain ⟨l, l', d⟩ := m.moon _ _ moon
    exact ((h.law _ (m.patch hx)).moon (m.night ht) (m.night hs) l l' d).1
  low_end x hx := by
    rw [m.frame, m.e]
    intro t ht s hs moon
    obtain ⟨l, l', d⟩ := m.moon _ _ moon
    exact ((h.law _ (m.patch hx)).moon (m.night ht) (m.night hs) l l' d).2
  focus x hx := by
    rw [m.frame, m.e, m.launch]
    exact (h.law _ (m.patch hx)).profile m.late m.after

end Maps

/-! ### Raw data -/

lemma Row.wide {j f b} (h : Row j f b) :
    ∀ x ∈ j.U, ∀ v ∈ steps 0.04 800.8,
      Disc (fun z => raw (j.panel f b) (x + z • v)) :=
  (h.ready.width_frame.mono patch_room.subset).lines _ (fun _ k =>
    let s := k.mono patch_room
    ((h.power s.frame.pivot).prodMk (h.kick s)).prodMk (h.focus s))

variable {ι : Type} [Index ι]

def panels (g : Grid ι) (i) := j.panel (g.focus i) (g.b i)

lemma Board.raw_ni {j} {g : Grid ι} (h : Board j g) :
    NearlyInternalOn (fun p => raw (j.panels g (Index.decode p.1)) p.2) (j.field ι) :=
  (h.lineup.power.prod h.lineup.kick).prod h.lineup.focus

end Studio
end PressureFeedback.ShearAmplifier.Glass

end

end OAI.MathematicalPhysics.NavierStokes
