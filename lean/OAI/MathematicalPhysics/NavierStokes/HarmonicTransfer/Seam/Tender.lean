module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seam.Cross
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.SheetCirculation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packet.Recut
import OAI.Analysis.AsymptoticField.SmoothSawtooth

/-!
# Memory costs at launch; free packet

Paper II A14 and flight launch. `gratis` reads the ordinary density program
in ideal free phase and is exactly transported by lane speed.
Compare to reading actual density with actual phase, on the launch patch.
This error must see *localization*, not just small absolute size.

Here we prove memory estimates for the cost of such a comparison
(`Earn`: budget for a coefficient at one point, with probe
derivatives, carrier demodulation and label weighting).
For velocity, comparison to pure cruise.

The estimates `mass_earn`, `speed_earn` use readings on the whole
flight domain (via cross-reading, with clock `rewind`). On launch
patch they apply to actual fields, as verified in Quay.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Launch profile -/

@[expose] public noncomputable section

namespace HarmonicTransfer.Seam

open Analysis.AsymptoticField Set Filter Topology Slot LayerCharging CylinderEvolution
open FiberEquations
open scoped FastPack FastFlight
-- Progressive context; lemmas in a block have common wiring dependencies.
open Memory

section
wvariable FarApart Capacity
variable {n : ThroughLayer.Note}

private lemma stress (hn : n ∈ ThroughLayer.noteSet) : ‖n.stress‖ ≤ presetCost :=
  hn.call.request.stress.trans (by trop [])

wvariable Pedal
/-- Corresponding charging load. -/
def ticket (n : ThroughLayer.Note) : Load := preset n.gr n.stress

wvariable PedalLaw

lemma admitted (hn : n ∈ ThroughLayer.noteSet) : Connected (ticket n) :=
  preset_connected hn.gr (stress hn)

lemma ticket_rig : RigOn ticket ThroughLayer.noteSet :=
  fun _ hd hm => preset_disc hd.snd hd.fst.fst.snd.snd
    (fun _ hz => (hm _ hz).gr) (fun _ hz => stress (hm _ hz))

wvariable Calibrated
abbrev logbook (n : ThroughLayer.Note) (b : Block) (i : Strip) := (perform (ticket n)).reel b i

lemma latched (b : Block) (i : Strip) (hn : n ∈ ThroughLayer.noteSet) :
    Latch b i (logbook n b i).note.phase :=
  (Calibrated.lane (admitted hn) b i).1

end

wvariable FarApart LayoutBounds EmissionCurve.Props

variable {b : Block} {i : Strip} {x : TZYQ}

namespace Earn

variable {l : Label} {F G : TZYQ → 𝓒} {M N : ℝ}

lemma congr (h : Earn b i x l F M) (e : G =ᶠ[𝓝 x] F) :
    Earn b i x l G M :=
  Key.Sees.congr h (EventuallyEq.rfl.mul e)

lemma mono (h : Earn b i x l F M) (hm : M ≤ N) :
    Earn b i x l F N :=
  Key.Sees.mono h (mul_le_mul_of_nonneg_right hm ((chart.key (Itin.lab b i) x).weight.nonneg l))

lemma add (h : Earn b i x l F M) (k : Earn b i x l G N) :
    Earn b i x l (fun y => F y + G y) (max M N) := by
  rw [Earn, max_mul_of_nonneg _ _ ((chart.key (Itin.lab b i) x).weight.nonneg l)]
  exact (Key.Sees.add h k).congr (Eventually.of_forall fun _ => mul_add ..)

lemma zero : Earn b i x l (fun _ => 0) 0 := by
  rw [Earn, zero_mul]
  exact Key.Sees.zero.congr (Eventually.of_forall fun _ => mul_zero _)

lemma mul (h : Earn b i x l F M) (k : (chart.key (Itin.lab b i) x).Sees G N) :
    Earn b i x l (fun y => G y * F y) (N * M) := by
  rw [Earn, mul_assoc]
  exact (k.mul h).congr (Eventually.of_forall fun _ => mul_left_comm ..)

lemma div (h : Earn b i x l F M) (c : 𝓒) :
    Earn b i x l (fun y => F y / c) (M / ‖c‖) := by
  rw [div_eq_mul_inv, mul_comm, ← norm_inv]
  exact (h.mul (.const (c⁻¹))).congr (Eventually.of_forall fun _ => div_eq_inv_mul ..)

open Classical in
lemma single (h : (chart.key (Itin.lab b i) x).Sees F M) (l : Label) :
    Earn b i x l (fun y => if l = 0 then F y else 0) M := by
  split
  · subst l
    rwa [Earn, Key.dem_zero_label, (chart.key (Itin.lab b i) x).weight.zero, mul_one]
  · exact zero.mono h.nonneg

end Earn

wvariable Iced Choir.Law SkylineLaw MovingLoop.Room

omit [ChargingGeometry.Selected] [SkylineLaw] in
private lemma sees_plain {F : PlainPt → 𝓒} {R : ℝ}
    (hx : x ∈ SpanQ.dom)
    (hf : JetBound (box b i (pastQ rewind x)) F (pastQ rewind x) R) :
    (chart.key (Itin.lab b i) x).Sees (fun z => F (pastQ rewind z)) R := by
  refine .of_probe (hf.reg.comp ((regular_pastQ regular_rewind).regAt univ_mem)) ?_
  intro E _ _ _ _ _ _ _ g u _ hg
  refine JetBound.comp ?_ ((shade hx).probe b i hg.toPath)
  rw [hg.hit]
  exact hf

def scaleRatio (z : TZYQ) : 𝓒 := ratio (ξ z.1.1.2)

omit [FarApart] [Layout] [LayoutBounds] [EmissionCurve.Props] [Skyline] [Choir]
  [Choir.Law] [ChargingGeometry.Selected] [SkylineLaw] [MovingLoop.Room] in
lemma scaleRatio_ne (z) : scaleRatio z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [scaleRatio, norm_algebraMap', norm_ratio]; exact one_ne_zero)

omit [ChargingGeometry.Selected] [SkylineLaw] in
private lemma ratio_fee (hx : x ∈ SpanQ.dom) :
    (chart.key (Itin.lab b i) x).Sees scaleRatio 1 ∧
    (chart.key (Itin.lab b i) x).Sees (fun z => (scaleRatio z)⁻¹) 1 ∧
    (chart.key (Itin.lab b i) x).Sees (fun z => scaleRatio z - 1) (scalePowerNorm (-0.84)) := by
  have ht : Quiet (pastQ rewind x).1.1.1 := (shade hx).quiet
  have j := (ratio_box ht b i).ofReal
  refine ⟨sees_plain hx j, sees_plain hx ((j.inv (scaleRatio_ne x)
    (by rw [norm_algebraMap', norm_ratio])).mono (inv_one.le)), ?_⟩
  have jr := ((ratio_jet_sub _).comp (f := fun p : PlainPt => p.1.1.2)
    (box_z ht b i)).ofReal
  simp only [map_sub, map_one] at jr
  exact sees_plain hx jr

wvariable PedalLaw Calibrated ScoreSpec
variable {n : ThroughLayer.Note}

-- Henceforth focus on a single `logbook` in the chosen performance.
-- `ordinary n.gr` is the ordinary mass program; its `sample` has the
-- `earns` localization proved below.
omit [LayoutBounds] [EmissionCurve] [EmissionCurve.Props] [Iced] [Skyline]
  [Choir.Law] [ChargingGeometry.Selected] [SkylineLaw] [MovingLoop.Room] in
private lemma loads (hn : n ∈ ThroughLayer.noteSet) (b i) :
    Loads b i (ordinary n.gr b i) (logbook n b i).v (logbook n b i).note.D := by
  suffices h : lead b ((ticket n).2 b i) = ordinary n.gr b i from
    h ▸ (Calibrated.lane (admitted hn) b i).2
  unfold lead
  split
  next h => exact preset_front n.gr n.stress b h i
  next h => exact (ScoreSpec.ordinary_tail hn.gr _ (le_of_not_gt h) _).symm

variable (b i) in
/-- Cross-reading for this logbook; vary the slip parameter (`r` in `cross`
definition) between 0 for ideal and 1 for actual phase on launch patch. -/
abbrev sample (n : ThroughLayer.Note) := cross b i rewind (logbook n b i).note.phase

omit [EmissionCurve] [EmissionCurve.Props] [Iced] [Skyline] [Choir.Law]
  [ChargingGeometry.Selected] [SkylineLaw] [MovingLoop.Room] [Protocol] [Score]
  [PedalLaw] [Meter] [Calibrated] [KPop] [DPop] [PadPop] [GratingSpectrum] [ScoreSpec] in
private lemma cross_sub (f g : Echo) (l : Label) :
    sample b i n (f - g) l 1 x =
      sample b i n f l 1 x - sample b i n g l 1 x := rfl

omit [Skyline] [Choir.Law] [ChargingGeometry.Selected] [SkylineLaw] [Protocol] [Score]
  [PedalLaw] [Meter] [Calibrated] [KPop] [DPop] [PadPop] [GratingSpectrum] [ScoreSpec] in
private lemma call_mass (hx : x ∈ SpanQ.dom) {M : Echo} (w : LayerCharging.Plain) (l : Label) :
    sample b i n (call w * M) l 1 x =
      w (pastQ rewind x) * sample b i n M l 1 x := by
  rw [sample, cross, call_def, Pack.single_mul_apply, sub_zero,
    TrigonometricField.mul_apply, TrigonometricField.fst_apply]
  · rfl
  · exact ⟨(shade hx).past_mem, trivial⟩

variable (b i) in
omit [LayoutBounds] [EmissionCurve] [EmissionCurve.Props] [Floe] [MovingLoop.Wind]
  [Iced] [Skyline] [Choir.Law] [ChargingGeometry.Selected] [SkylineLaw]
  [MovingLoop.Room] [Pedal] [Protocol] [PedalLaw] [Meter] [Engine] [Calibrated] in
private lemma melody (hn : n ∈ ThroughLayer.noteSet) :
    Carries b i (ordinary n.gr b i) (‖rStar‖ ^ 2 * ‖L0‖) where
  clear := (ScoreSpec.play hn.gr false b i).clear
  at_quiet hx _ := ScoreSpec.at_bound hn.gr b i hx

variable (b i x) in
abbrev spot : Site := ⟨b, i, x.1.1, x.1.2, x.2⟩

-- Localization survives a slip: compare the phase residues.
private lemma local_of (hx : x ∈ SpanQ.dom) (hn : n ∈ ThroughLayer.noteSet)
    {l : Label} {r} (hr : ‖r‖ ≤ 1)
    (ne : sample b i n (ordinary n.gr b i) l r x ≠ 0) :
    Localized (spot b i x) := by
  obtain ⟨hs, hw⟩ := ScoreSpec.support hn.gr (shade hx).past_mem ne
  refine ⟨hs, ?_⟩
  change x.2 ∈ _ at hs
  change ‖(dial b i).beat ((dial b i).chi x.2 _)‖ ≤ _ at hw
  rw [beat_needle hx.2] at hw
  have slipBound : ‖slip b i rewind (logbook n b i).note.phase r x‖ ≤ slack := by
    rw [← show play b i x = slack from ite_eq_left hs]
    exact (((shade hx).listen (latched b i hn) (G := univ) (u := (0 : 𝓡)) .const
      ((JetBound.const r).mono (hr.trans (by trop [])))).slip (ang_of_stripe hs)).norm
  refine (chart.bar_bound _ ((Itin.lab b i).A x)).trans (max_le (hw.trans (by trop [])) ?_)
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  exact slipBound.trans (by trop [])

private lemma off (hn : n ∈ ThroughLayer.noteSet) (hx : x ∈ SpanQ.dom)
    (hout : ¬ Localized (spot b i x)) (l : Label) {r} (hr : ‖r‖ ≤ 1) :
    sample b i n (ordinary n.gr b i) l r =ᶠ[𝓝 x] fun _ => 0 := by
  have cl : IsClosed (Itin.lab b i).stripe :=
    isClosed_const.and isClosed_Icc
  refine of_not_not fun hf => hout ?_
  have h : ∃ᶠ z in 𝓝 x, Localized (spot b i z) :=
    ((not_eventually.mp hf).and_eventually (SpanQ.isOpen.mem_nhds hx)).mono
      fun _ hz => local_of hz.2 hn hr hz.1
  refine ⟨cl.mem_of_frequently_of_tendsto (h.mono fun _ hz => hz.1)
    continuous_snd.continuousAt, ?_⟩
  have ca := (Chart.regularAt_A (Itin.lab b i) x hx.2).continuousAt
  obtain ⟨z, hz, hb⟩ :=
    (h.and_eventually (ca.eventually (Metric.ball_mem_nhds _ zero_lt_one))).exists
  rw [dist_comm, dist_eq_norm] at hb
  exact (chart.bar_bound ..).trans (max_le hz.2 (hb.le.trans (by trop [])))

open Classical in
private def rent (s : Site) (R : ℝ) : ℝ := if Localized s then R else 0

private lemma earns (hn : n ∈ ThroughLayer.noteSet) (hx : x ∈ SpanQ.dom) (l : Label) :
    let F := sample b i n (ordinary n.gr b i) l
    let R := ‖rStar‖ ^ 2 * ‖L0‖
    (∀ r, ‖r‖ ≤ 1 → Earn b i x l (F r) (rent (spot b i x) R)) ∧
    Earn b i x l (fun z => F 1 z - F 0 z) (rent (spot b i x) (R / gain)) := by
  dsimp only
  unfold rent
  split
  · have hh := latched b i hn
    have hm := melody b i hn
    exact ⟨fun _ => hm.earn hx hh l, hm.earn_sub hx hh l⟩
  · rename_i hf
    refine ⟨fun _ hr => Earn.zero.congr (off hn hx hf l hr), Earn.zero.congr ?_⟩
    filter_upwards [off hn hx hf l (r := 1) (by simp), off hn hx hf l (r := 0) (by simp)]
      with z h1 h0
    rw [h1, h0, sub_self]

omit [KPop] [DPop] [PadPop] [GratingSpectrum] [ScoreSpec] in
private lemma Tiny.low {f} (hf : Tiny b i f) (hn : n ∈ ThroughLayer.noteSet)
    (hx : x ∈ SpanQ.dom) (l) :
    Earn b i x l (sample b i n f l 1) (scalePowerNorm (-9000)) :=
  hf.earn hx (latched b i hn) l (by simp)

/-- Velocity error in terminal units (reading minus cruising velocity).
Use calibration: a plain velocity and tiny jitter, to be read with slip
parameter 1. Include the factor `ratio` from the frozen coordinate
change and a change of velocity unit. -/
lemma speed_earn (hn : n ∈ ThroughLayer.noteSet) (hx : x ∈ SpanQ.dom) (l : Label) :
    Earn b i x l
      (fun z => scaleRatio z * sample b i n (logbook n b i).v l 1 z / (vStar : 𝓒) - cruise b i l z)
      (scalePowerNorm (-1.75)) := by
  obtain ⟨u, ht, hj⟩ := (loads hn b i).speed
  have hv := sees_plain hx (hj _ (shade hx).past_mem (shade hx).quiet)
  have fee := ((ht.low hn hx l).mul (ratio_fee hx).1).add (Earn.single hv l)
  refine ((fee.div (vStar : 𝓒)).mono (by trop [])).congr ?_
  filter_upwards [SpanQ.isOpen.mem_nhds hx] with z hz
  rw [cruise, Atlas.proto, cross_sub, mul_sub]
  split
  · subst l
    have eq : error b i u (pastQ rewind z) =
        scaleRatio z * sample b i n (call u) 0 1 z - ↑((Itin.lab b i).v z.2) * (vStar : 𝓒) := by
      rw [sample, cross, pickUp, call_zero_apply u (shade hz).past_mem, ← map_mul]
      rfl
    rw [Pack.single_self, Atlas.protoFld_apply _ hz, eq, sub_add_sub_cancel, sub_div,
      mul_div_cancel_right₀]
    exact (map_ne_zero _).mpr vStar_pos.ne'
  · rename_i ne
    simp only [Pack.single_of_ne ne, sample, cross, call_ne_zero u ne, TrigonometricField.zero_apply,
      sub_zero, add_zero, mul_zero]

variable [Memory.Theory]

def ideal (b : Block) (i : Strip) (x : TZYQ) : EchoPt :=
  (pastQ rewind x, needle b i x 0)

/-- Free packet — sampled at the drum argument corresponding
to ideal phase. -/
def gratis (n : ThroughLayer.Note) : Fleet := fun b i =>
  ((rStar : 𝓒) ^ 2)⁻¹ • Packet.recut SpanQ (ideal b i) (ordinary n.gr b i)

variable (b i) in
private lemma adapt (hn : n ∈ ThroughLayer.noteSet) :
    Packet.Adapts SpanQ (ideal b i) (ordinary n.gr b i) := by
  refine .of_fits fun l => ?_
  have h := ideal_fit (latched b i hn) (melody b i hn).clear l
  unfold cross at h
  simpa only [pickUp_zero, ideal] using h

private lemma gratis_cross (hn : n ∈ ThroughLayer.noteSet) (hx : x ∈ SpanQ.dom) (l) :
    gratis n b i l x = sample b i n (ordinary n.gr b i) l 0 x / (rStar : 𝓒) ^ 2 := by
  rw [gratis, Pack.smul_apply, TrigonometricField.smul_apply, (adapt b i hn).coeff _ hx,
    smul_eq_mul, div_eq_inv_mul, sample, cross, pickUp_zero, ideal]

/-- Density error in terminal units. `w` is a width correction; after
accounting for the coordinate change and `w`, the comparison to
`gratis` has two further errors — the tiny remainder and the phase slip. -/
lemma mass_earn (hn : n ∈ ThroughLayer.noteSet) (hx : x ∈ SpanQ.dom) (l : Label) :
    Earn b i x l
      (fun z =>
        (scaleRatio z)⁻¹ * sample b i n (logbook n b i).note.D l 1 z / (rStar : 𝓒) ^ 2 -
          gratis n b i l z)
      (patches (fun _ => scalePowerNorm (-0.65)) (fun _ => scalePowerNorm (-1100)) (spot b i x)) := by
  obtain ⟨w, ht, hj⟩ := (loads hn b i).width
  have hw := sees_plain hx (hj _ (shade hx).past_mem (shade hx).quiet)
  obtain ⟨-, hinv, hr⟩ := ratio_fee (b := b) (i := i) hx
  have diff := hw.sub hr
  simp only [sub_sub_sub_cancel_right, max_self] at diff
  obtain ⟨hm, hslip⟩ := earns (b := b) (i := i) hn hx l
  have fee := ((ht.low hn hx l).add ((hm 1 (by simp)).mul diff)).mul hinv
  refine (((fee.add hslip).div ((rStar : 𝓒) ^ 2)).mono ?_).congr ?_
  · unfold rent patches
    split <;> trop []
  filter_upwards [SpanQ.isOpen.mem_nhds hx] with z hz
  rw [gratis_cross hn hz, cross_sub, call_mass hz, ← sub_div]
  congr 1
  rw [sub_mul, sub_add_sub_cancel, mul_sub, ← mul_assoc _ (scaleRatio z),
    inv_mul_cancel₀ (scaleRatio_ne _), one_mul]
  exact (sub_add_sub_cancel ..).symm

lemma gratis_rig : RigOn gratis ThroughLayer.noteSet := by
  have hr : RigOn (fun n => ordinary n.gr) ThroughLayer.noteSet :=
    ScoreSpec.rig.comp RigOn.id.snd fun _ hn => hn.gr
  exact RigOn.pi fun b => RigOn.pi fun i => (RigOn.const _).smul
    (Packet.Adapts.rigOn (fun _ hx => ⟨(shade hx).past_mem, trivial⟩)
      ((hr.apply b).apply i) (fun _ hn => adapt b i hn))

private lemma real (hn : n ∈ ThroughLayer.noteSet) : star (gratis n) = gratis n := by
  funext b i
  rw [Pi.star_apply, Pi.star_apply, gratis, star_smul, star_inv₀, star_pow, star_ofReal,
    (adapt b i hn).real (melody b i hn).clear.real]

lemma gratis_formula (hn : n ∈ ThroughLayer.noteSet) (b i l) (x) (hx : x ∈ SpanQ.dom) :
    gratis n b i l x =
      SeedWidth.data n.gr b i x.1.2 x.2 (chart.bar ((Itin.lab b i).A x)) l := by
  rw [gratis_cross hn hx, sample, cross, pickUp_zero,
    ScoreSpec.ordinary_eq hn.gr _ _ _ (shade hx).past_mem,
    mul_div_cancel_left₀ _ (pow_ne_zero _ ((map_ne_zero _).mpr rStar_pos.ne'))]
  have e := beat_needle (b := b) (i := i) hx.2 0
  rw [add_zero] at e
  rw [← e]
  rfl

-- Transport along a free line.

private lemma advect (hn : n ∈ ThroughLayer.noteSet)
    (l : Label) (hx : x ∈ SpanQ.dom) :
    dirDerivWithin univ (((1, (Itin.lab b i).v x.2), 0), 0) (gratis n b i l) x = 0 := by
  let w : TZYQ := (((1, (Itin.lab b i).v x.2), 0), 0)
  refine (hasDerivAt_dirDerivWithin_line ((gratis n b i l).diff hx) w).unique
    ((hasDerivAt_const _ (gratis n b i l x)).congr_of_eventuallyEq ?_)
  have ray : Tendsto (fun t : 𝓡 => x + t • w) (𝓝 0) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [ray (SpanQ.isOpen.mem_nhds hx)] with t ht
  rw [gratis_formula hn _ _ _ _ ht, gratis_formula hn _ _ _ _ hx]
  simp [Atlas.A, w, add_mul]

private lemma transport (hn : n ∈ ThroughLayer.noteSet) :
    page.dtL (gratis n) + cruise * page.dxL (gratis n) = 0 := by
  funext b i
  rw [Pi.add_apply, Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
    page, pkt_dtL, pkt_dxL, cruise]
  refine ((Itin.lab b i).free_eq _).symm.trans ?_
  refine Pack.ext fun l => TrigonometricField.ext fun _ hx => ?_
  exact (Chart.free_dirDerivWithin _ l hx).trans (advect hn l hx)

private lemma cyclic (hn : n ∈ ThroughLayer.noteSet) (b i) :
    (gratis n b i).ZPeriodic EmissionCurve.per := by
  intro l x hx hx'
  rw [gratis_formula hn _ _ _ _ hx', gratis_formula hn _ _ _ _ hx]
  have per : Function.Periodic chart.bar EmissionCurve.per :=
    cbar_periodic EmissionCurve.per_pos.le
  simp [Atlas.A, Frame.ez_prod, Frame.ez_base]
  rw [add_sub_right_comm, per]

lemma background (hn : n ∈ ThroughLayer.noteSet) :
    Background (ThroughLayer.stringVol win.slab n.stress) (gratis n) where
  tension :=
    ⟨ThroughLayer.stringVol_real _, fun b i => ThroughLayer.stringVol_periodic _ _ _ _,
      fun hs => (ThroughLayer.stringVol_pays _ _ _ _ _ hs.2).mono
        (ThroughLayer.price_small hn.call.request.stress)⟩
  transport := transport hn
  budget :=
    ⟨real hn, cyclic hn, by
      intro s hs
      refine ⟨hs.2, fun l => ?_⟩
      have hm := (earns (b := s.b) (i := s.i) hn hs.2 l).1 0 (by simp)
      refine ((hm.div ((rStar : 𝓒) ^ 2)).mono ?_).congr ?_
      · change rent s (‖rStar‖ ^ 2 * ‖L0‖) / _ ≤ _
        unfold rent patches
        split <;> trop []
      filter_upwards [SpanQ.isOpen.mem_nhds hs.2]
        with z hz using gratis_cross hn hz _⟩

end HarmonicTransfer.Seam

end

end OAI.MathematicalPhysics.NavierStokes
