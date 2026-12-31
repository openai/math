module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Late.VacuumEstimatesForMotion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Retention
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Safety
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seam.Clock
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gauge.Velocity
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.VacuumOfShortConstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Late.TransferToDisplacedBanks
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Geometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousThroughLayerCoordinate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Guard.Late

open Analysis.AsymptoticField Set
open scoped FastPack

/-!
## Off-rail velocity values
-/

section OffStep

open ChamberSolution ThroughLayer Seam CylinderEvolution
open Slot hiding late

private theorem real_le [Scale] (x : Fin 3 → 𝓒) :
    ‖Bore.re x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (norm_cre_le _).trans (norm_le_pi_norm _ i)

private theorem real_dist [Scale] (x y : Fin 3 → 𝓒) :
    ‖Bore.re x - Bore.re y‖ ≤ ‖x - y‖ := by
  rw [← map_sub]
  exact real_le _

/-! ### Long flight -/

section
wvariable PreludeSafety MovingLoop.Room Seam.Iced Cavity.RefGood

/-- Velocity inherited from the quiet reference. -/
private theorem below_v {p : Prompt} (hp : p.OK) {σ t : 𝓡} (hσ : σ ∈ disk)
    (ht : t ∈ win.tile.dom) (x : AsymptoticVector3) :
    let s := Slot.slot (CylinderEvolution.zeta t)
    let old := Prelude.reel p σ
    ‖(Seam.below (old.vac s) (fun i => old.branch i s) x).2‖ ≤ Real.exp (-0.22) / ‖t‖ := by
  intro s old
  obtain ⟨a, hf, -, hb, hv, -⟩ := PreludeSafety.good hp
  have ha := hf.valid (p := (seam, σ)) ⟨seam_first, hσ⟩
  have hq : Quiet s := Quiet.zeta ht
  change ‖(below (fun y => (Prelude.reel p).vac ((s, σ), y))
    (fun i y => (Prelude.reel p).branch i ((s, σ), y)) x).2‖ ≤ _
  rw [hv, hb]
  refine (Inheritance.vel ha hq.mem hq.still.rest x).trans ?_
  obtain ⟨-, lo, up⟩ := win_bounds ht
  trop [lo, up]

end

section
wvariable Route.Palimpsest EmissionCurve.Props

private theorem long_change {n} (hn : n ∈ noteSet) {t x} (ht : t ∈ win.tile.dom)
    (hx : x ∈ ChamberSolution.outside) : ‖((addendum n).current t x).2‖ ≤ Real.exp (-0.22) / ‖t‖ := by
  obtain ⟨l, F, g, hb⟩ := (voyage n hn).budget t ht
  obtain ⟨Y, hY⟩ := EmissionCurve.SolveTheory.clear_iff.mpr (domain_iff.mpr hx)
  refine (real_le _).trans ((EmissionCurve.JumpSolver.sea_bound hb ht hY).v.norm.trans ?_)
  rcases win_bounds ht with ⟨-, lo, up⟩
  have h : ‖K‖⁻¹ ≤ CylinderEvolution.stretch t := by unfold CylinderEvolution.stretch; trop [lo]
  rw [min_eq_right h]
  trop [lo]

end

section
wvariable PreludeSafety MovingLoop.Room Seam.Iced Cavity.RefGood
  EmissionCurve.Props Route.Palimpsest HarpOK TuneOK

/-- Estimate over the whole long window (beyond retention). -/
private theorem long_bound {p : Prompt} (hp : p.OK) {σ t} (hσ : σ ∈ disk)
    (ht : t ∈ win.tile.dom) {x} (hx : x ∈ ChamberSolution.outside) :
    ‖((longReel p σ).vac t x).2‖ ≤ Real.exp (-0.22) / ‖t‖ := by
  rw [long_vac, Prod.snd_add]
  exact um_add (below_v hp hσ ht x)
    (long_change (hp.request (disk_loose hσ)).note ht hx)

variable {p : Prompt} {σ t : 𝓡}

private theorem freeze_old (hp : p.OK) (hσ : σ ∈ disk) (ht : t ∈ late)
    (hs : t ∈ Segment.full.tile.dom) {q : Prop} {i} (hi : Need t q i)
    {x} (hx : x ∈ ChamberSolution.outside) :
    ‖(freezeSpeed t • (longReel p σ).vac (ThroughLayer.freeze t) x).2‖ ≤ i.fee t := by
  cases i
  · have h := long_bound hp hσ (longTimes_mem (freeze_long hs)) hx
    rw [Segment.norm_freeze hs] at h
    have ht0 : 0 < ‖t‖ := norm_pos_iff.mpr (lt_of_le_of_lt hi Time.start_neg).ne
    rw [Prod.smul_snd, norm_smul, Signal.fee]
    exact ((mul_le_of_le_one_left (norm_nonneg _)
      (jet_freezeSpeed (Segment.norm_le hs)).norm).trans h).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le ht0 (Segment.norm_le hs))
  all_goals
    rw [last_freezeSpeed (to_emit ht hi.1), zero_smul, Prod.snd_zero,
      norm_zero, Signal.fee]
    exact (Real.exp_pos _).le

end

/-! ### Short change -/

open Gauge Schwarz

section
variable [Scale]

private theorem cost_fee {t : 𝓡} (ht : t ∈ Segment.full.tile.dom) {q : Prop} {i}
    (hi : Need t q i) : ThroughLayer.cost (-1.7) ≤ i.fee t := by
  cases i
  · have hp : 0 < ‖t‖ := norm_pos_iff.mpr (lt_of_le_of_lt hi Time.start_neg).ne
    unfold Signal.fee
    trop [hp, Segment.norm_le ht]
  all_goals unfold Signal.fee; trop []

end

section
wvariable Bore.DryFormula

omit [Params] in
private theorem bore_formula (t x) :
    Signal.bore.model t x = Bore.combR (Bore.Vel dryDatum) (t, lift t x) := by
  rw [Signal.model, Bore.DryFormula.eq]
  dsimp only [Bore.raw]
  have T_ne := emissionTimescale_pos.ne'
  rw [smul_add, mul_div_cancel₀ _ T_ne, mul_smul, inv_smul_smul₀ T_ne,
    inv_smul_smul₀ T_ne, add_sub_cancel_right]

wvariable EmissionCurve.Props

variable {d : Delta} {t : 𝓡}

/-- In the center, precision of the cylinder reading (pre-patch). -/
private theorem rim_cost (h : Precise d) (ht : t ∈ Segment.full.tile.dom)
    (hs : Time.start ≤ t → t ∈ timeTile.dom) {x : AsymptoticVector3} (hx : ‖x‖ ≤ edge)
    {i} (hi : Need t (inner x) i) :
    ‖Bore.re (velocity d .full (EmissionCurve.rimSide x) t (lift t x)) - i.model t x‖ ≤ i.fee t := by
  have hm : lift t x ∈ (PhysicalExtension.cartTile (EmissionCurve.rimSide x)).dom :=
    EmissionCurve.mem_cartTile (hx.trans (by unfold edge; trop [])) _
  have fee : Real.exp (-20) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by norm_num)
  cases i with
  | pre =>
    rw [Signal.model, Pi.zero_apply, sub_zero]
    exact (real_le _).trans (h.pre _ ht hi _ hm)
  | exterior =>
    have hg : ¬ EmissionCurve.rimGap x < 0 := fun h => hi.2 ⟨hx, h⟩
    rw [EmissionCurve.rimSide, ite_eq_right hg] at hm ⊢
    rw [Signal.model, Pi.zero_apply, sub_zero]
    exact (real_le _).trans ((h.outer (hs hi.1) _ hm).trans fee)
  | bore =>
    rw [EmissionCurve.rimSide, ite_eq_left hi.2.2] at hm ⊢
    rw [bore_formula]
    exact (real_dist ..).trans ((h.inner (hs hi.1) _ hm).trans fee)

variable [Inflator] {e : EchoEnd}

private theorem patch_faint (h : Precise d) (w : WorldFit d e)
    (ht : t ∈ Segment.full.tile.dom) (hs : Time.start ≤ t → t ∈ timeTile.dom) :
    Faint t (fun x => (Addendum.current (patch d e .full) t x).2) := by
  intro x hx i hi
  by_cases hm : ‖x‖ ≤ edge
  · refine um_trans ?_ (rim_cost h ht hs hm hi)
    have ha := hm.trans (show edge ≤ scalePowerNorm 0.1 by unfold edge; trop [])
    exact (real_dist ..).trans ((w.near _ _ ht _ (domain_iff.mpr hx) ha).trans (cost_fee ht hi))
  · have he : i.model t x = 0 := by cases i; rfl; rfl; exact absurd hi.2.1 hm
    rw [he, sub_zero]
    have ha : scalePowerNorm 0.097 ≤ ‖x‖ := le_trans (by unfold edge; trop []) (le_of_not_ge hm)
    exact (real_le _).trans ((w.remote _ _ ht _ (domain_iff.mpr hx) ha).trans (cost_fee ht hi))

end

section
wvariable Bore.DryFormula Gauge.VelocityLaw HarpOK ShortWorld EmissionCurve.Props

/-- Short change in isolation. From Schwarz feedback, then cylinder reading. -/
private theorem update {r : Request} (hr : r.OK) {t} (ht : t ∈ Segment.full.tile.dom)
    (hs : Time.start ≤ t → t ∈ timeTile.dom) :
    Faint t (fun x => (Addendum.current (Short.jump .full r) t x).2) := by
  obtain ⟨e, w⟩ := ShortWorld.witness hr
  rw [w.jump]
  exact patch_faint (VelocityLaw.precise hr.call) w.world ht hs

end

/-! ### Actual reel -/

section
wvariable FarApart Impulse.RecordOK EmissionCurve.Props

private theorem kick_tiny {p : Prompt} (hp : p.OK) {σ} (hσ : σ ∈ disk)
    {t} (ht : t ∈ Impulse.clock.dom) {x} (hx : x ∈ ChamberSolution.outside)
    {q : Prop} {i} (hi : Need t q i) :
    ‖((Impulse.Record.jump p σ).current t x).2‖ ≤ i.fee t := by
  refine le_trans ?_ (cost_fee (clock_short ht) hi)
  obtain ⟨F, g, h⟩ := (Impulse.RecordOK.good hp (disk_loose hσ)).budget
  obtain ⟨Y, hY⟩ := EmissionCurve.SolveTheory.clear_iff.mpr (domain_iff.mpr hx)
  refine (real_le _).trans ((EmissionCurve.JumpSolver.sea_bound (h t ht) ht hY).v.norm.trans ?_)
  rw [min_self]
  trop []

end

public theorem offRail :
    WStep (PreludeSafety MovingLoop.Room Seam.Iced Cavity.RefGood EmissionCurve.Props
      Route.Palimpsest HarpOK TuneOK
      Bore.DryFormula Gauge.VelocityLaw ShortWorld
      Retention Impulse.RecordOK FarApart)
      (: OffRail) := by
  filter_upwards with prm
  intros
  refine ⟨?_, Retention.rig⟩
  intro p hp σ hσ t ht x hx i hi
  dsimp only
  have hl := disk_loose hσ
  -- Read retained long solution while in the long/short overlap.
  by_cases ho : ThroughLayer.Overlap t
  · have hm := long_mem ht ho
    have hn : ¬ Time.start ≤ t := fun h =>
      norm_emissionTimescale_lt_Dawn.not_ge ((win_bounds hm).2.1.trans (Time.norm_le (to_emit ht h)))
    cases i
    · rw [(Retention.long hp _ hl).vac ⟨ht, ho⟩ hx,
        Signal.model, Pi.zero_apply, sub_zero]
      exact long_bound hp hσ hm hx
    all_goals exact False.elim (hn hi.1)
  -- Next, the frozen long solution plus short change; finally also add kick.
  have hs := shortTimes_mem (shortTimes_of_not_overlap ht ho)
  have short : ‖((shortReel p σ).vac t x).2 - i.model t x‖ ≤ i.fee t := by
    rw [short_vac, Prod.snd_add, add_sub_assoc]
    exact um_add (freeze_old hp hσ ht hs hi hx)
      (update (hp.request hl) hs (to_emit ht) x hx i hi)
  rcases le_total t Impulse.start with hk | hk
  · rw [(Retention.short hp _ hl).vac ⟨⟨ht, hs⟩, hk⟩ hx]
    exact short
  · have hc := clock_of ht hk
    rw [(Retention.kick hp _ hl).vac hc hx, kick_vac, Prod.snd_add, add_sub_right_comm]
    exact um_add short (kick_tiny hp hσ hc hx hi)

end OffStep

/-!
## Reading through the change to aperture coordinates
-/

section Frame

open ChamberSolution
open Slot hiding late
open Bore.DryFlow

variable [Scale] [Params]

omit [Params] in
private theorem lift_here (s x) : lift (s * emissionTimescale) (here s x) = x := sub_add_cancel ..

private theorem carry (b s x) :
    emissionTimescale • localLab b (s * emissionTimescale) (here s x) = payload b s x := by
  rw [payload, put_here, localLab, slot_mul, div_eq_mul_inv, mul_smul]

variable {s : 𝓡} {x : AsymptoticVector3} {r : Set AsymptoticVector3}

omit [Params] in
private theorem push {f g : AsymptoticVector3 → AsymptoticVector3} (hr : 0 ∈ r)
    (h : JetBound r f (here s x) (Real.exp (-10)))
    (e : ∀ y, emissionTimescale • f (here s y) = g y) : JetBound r g x (Real.exp (-9)) := by
  have m : PositiveOrderJetBound r (here s) x r :=
    (PositiveOrderJetBound.id hr Subset.rfl).sub_const _
  rw [← funext e]
  exact ((JetBound.const emissionTimescale).smul (h.comp m)).mono (by trop [])

variable [Bore.DryFlow]
variable {b : Body} {q : Prop}

omit [Params] in
private theorem Reading.pre {f t} (h : Reading t q f x r) (ht : t ≤ Time.start) :
    JetBound r f x (Real.exp (-0.22) / ‖t‖) := by
  simpa only [Signal.model, Signal.fee, Pi.zero_apply, sub_zero] using h.jet (i := .pre) ht

private theorem Reading.exterior
    (h : Reading (s * emissionTimescale) q (localLab b (s * emissionTimescale)) (here s x) r)
    (hs : s ∈ now) (hr : 0 ∈ r) (hq : ¬ q) :
    JetBound r (payload b s) x (Real.exp (-9)) := by
  refine push hr (h.jet (i := .exterior) ⟨now_term hs, hq⟩) ?_
  intro y
  rw [Signal.model, Pi.zero_apply, sub_zero, carry]

private theorem Reading.emit
    (h : Reading (s * emissionTimescale) q (localLab b (s * emissionTimescale)) (here s x) r)
    (hs : s ∈ now) (hr : 0 ∈ r) (hq : q) :
    JetBound r (fun y => wind b s y - dry (s, y)) x (Real.exp (-9)) := by
  refine push hr (h.jet (i := .bore) ⟨now_term hs, hq⟩) ?_
  intro y
  rw [Signal.model]
  dsimp only
  rw [lift_here, mul_div_cancel_right₀ _ emissionTimescale_pos.ne', smul_sub, carry,
    smul_sub, smul_inv_smul₀ emissionTimescale_pos.ne', boost_wind, sub_sub_eq_add_sub]

variable [FarApart]

private theorem Reading.outer {t f} (h : Reading t q f x r) (ht : t ∈ late) (hq : ¬ q) :
    JetBound r f x (Real.exp (-0.22) / max ‖emissionTimescale‖ ‖t‖) := by
  rcases le_total t Time.start with hs | hs
  · rw [max_eq_right (early_start.mono hs).norm_le]
    exact h.pre hs
  · rw [max_eq_left (Time.norm_le (to_emit ht hs))]
    have u := h.jet (i := .exterior) ⟨hs, hq⟩
    simp only [Signal.model, Signal.fee, Pi.zero_apply, sub_zero] at u
    exact u.mono (by trop [])

private theorem clear_of_reading (h : ∀ t ∈ late, ∀ y ∈ heart,
    Reading t True (localLab b t) y (width y)) :
    Clear b dry where
  pre ht hx := (h _ (old_late ht) _ hx).pre ht.2
  emission hs hx := by
    have u := h _ (now_late hs) _ (heart_here hs hx)
    rw [width_here] at u
    exact u.emit hs (cap_width _ cap_zero) trivial

variable [EmissionCurve] [EmissionCurve.Props]

private theorem sound_of_reading {l : Gap.Height} {σ : 𝓡}
    {F : 𝓡 → Set AsymptoticVector3} (hl : Shift l)
    (h : ∀ t ∈ late, ∀ y : AsymptoticVector3, rStar • y ∉ F (slot t) →
      ((t, σ), y) ∈ tunnel.outside l ∧ Reading t (Lit l (t, σ) y) (localLab b t) y cap) :
    Sound b F dry := by
  have use (s : 𝓡) (hs : s ∈ now) (y : AsymptoticVector3) (hy : put s y ∉ F (phi s)) :=
    h _ (now_late hs) (here s y) (by rwa [slot_mul, ← put_here])
  constructor
  · exact fun ht hx => (h _ (old_late ht) _ hx).2.pre ht.2
  · let step (p : 𝓡 × AsymptoticVector3) := ((p.1 * emissionTimescale, σ), here p.1 p.2)
    refine ⟨test l ∘ step, ?_, ?_⟩
    · refine hl.test_ni.comp (f := step) ?_ ?_
      · unfold step here
        fun_prop
      · rintro ⟨s, y⟩ ⟨hs, hc, hy⟩
        exact ⟨(use _ hs _ hy).1, (center_iff (here_close hs y)).mpr hc⟩
    · intro s hs y hy
      have h' := (use s hs y hy).2
      dsimp only [Function.comp_apply, test, step]
      split
      · rename_i hq
        have hb : area (here s y) ∈ Bore.strip := h'.zone hq
        rw [area_here] at hb
        refine ⟨by norm_num, fun _ => ⟨?_, hb, h'.emit hs cap_zero hq⟩, by norm_num⟩
        exact (center_iff (here_close hs y)).mp hq.1
      · rename_i hq
        exact ⟨one_ne_zero, by norm_num, fun _ => h'.exterior hs cap_zero hq⟩

end Frame

/-!
## Transferring late estimates to physical space

* `CutTransferData` from the right report: now the off-rail estimates hold
  (with the new signed test) up to the *actual* banks.
* Physical identification in vacuum. Throughout the heart the
  reading is still that of the pre-refill exterior recipe; this gives
  rigid dependence there.
-/

section SpeedStep

open ChamberSolution ChamberSolution.Report ThroughLayer Gap Bore.DryFlow Filter
open Slot hiding late
open scoped Topology

section

variable [Scale] [Capacity] [Params] [MovingLoop] [MovingLoop.Wind] [Skyline] [EmissionCurve]
  [Prelude] [Finale] [Annals] [Report]

section

variable (p : Prompt)

private abbrev reel := Finale.reel p

private abbrev level := inlayCut (right p).toSlab (reel p).height

private abbrev oil : Gap.Vacuum := ((reel p).vac, (reel p).branch)

end

/-- Bundle the choice of refilled velocity in the archival report. -/
private structure Edition (p : Prompt) (v : Water) : Prop where
  ok : p.OK
  news : News p
  layer : Inlay (right p) tunnel (reel p).height (oil p) v (reel p).inc

variable {p : Prompt}

private theorem issued [ReportLaw] (hp : p.OK) : ∃ v, Edition p v :=
  let news := ReportLaw.news hp
  news.secondEra.inlay.imp fun _ hv => ⟨hp, news, hv⟩

namespace Edition

variable {v : Water} (h : Edition p v)
include h

private theorem base {q} (hq : q ∈ tunnel.base) : q ∈ (right p).base :=
  h.layer.base.symm ▸ hq

private theorem atlas : PhysicalLayer.Atlas (right p).toSlab :=
  h.layer.atlas fun _ hs => (h.news.secondEra.neg _ hs).ne

variable {t s σ : 𝓡} {x : AsymptoticVector3}

/-- We work off the closed film to pass velocity jets. -/
private abbrev Free (p : Prompt) (t σ : 𝓡) (x : AsymptoticVector3) :=
  ((t, σ), x) ∉ (right p).place '' (right p).film

omit h [MovingLoop] [MovingLoop.Wind] [Skyline] [EmissionCurve] [Prelude] [Finale] [Annals] in
private theorem free (hx : rStar • x ∉ wall p σ (slot t)) : Free p t σ x := by
  rintro ⟨⟨_, y⟩, hy, e⟩
  cases e
  apply hx
  refine ⟨((slot t, σ), y), ⟨?_, hy.2⟩, Prod.ext rfl ?_⟩
  · change (term (slot t), σ) ∈ (right p).base
    rw [term_slot]
    exact hy.1
  · change rStar • (right p).Y ((term (slot t), σ), y) = _
    rw [term_slot]

private theorem vacuum (hq : (t, σ) ∈ tunnel.base) (hx : Free p t σ x) :
    ((t, σ), x) ∈ (right p).vacuum :=
  ⟨⟨h.base hq, trivial⟩, fun ⟨y, hy, e⟩ => hx ⟨y, PhysicalLayer.Slab.interiorFilm hy, e⟩⟩

private theorem germ (hq : (t, σ) ∈ tunnel.base) (hx : Free p t σ x) :
    localLab (fun s => (Annals.layer p).b (s, σ)) t =ᶠ[𝓝 x] wet v (t, σ) := by
  have g : IsOpen {y | Free p t σ y} :=
    (h.atlas.slice_kSet (h.base hq)).isClosed.isOpen_compl
  filter_upwards [g.mem_nhds hx] with y hy
  rw [localLab, (h.news.at_vacuum (h.vacuum hq hy)).2,
    inv_smul_smul₀ vStar_pos.ne', h.layer.vac_eq]
  rfl

variable [FarApart] [Seam.Floe] [ChamberSolution.FinaleLaw]

private theorem thin {z : ChamberSolution.Spot} (hz : z ∈ (right p).full) :
    ‖(reel p).height z‖ < skirt := by
  have hq : z.1 ∈ tunnel.base := h.layer.base ▸ hz.1
  have hw : z.2 2 ∈ wide.dom := h.news.secondEra.levels ▸ hz.2
  let a := readPin (z.2 2)
  have hm : ChamberSolution.probe a z ∈ sites late :=
    ⟨hq.1, a.y_mem, (readPin_covers _).mem hw⟩
  exact (FinaleLaw.phase h.ok).narrow _ (disk_loose hq.2) _ _ _ hm

private theorem shift : Shift (level p) :=
  ⟨h.layer.cut, fun hq _ => h.thin ⟨h.base hq, h.layer.mid_level⟩⟩

variable [EmissionCurve.Props]

private theorem core (hx : x ∈ heart) : Free p t σ x := by
  rintro ⟨y, hy, e⟩
  have f := h.layer.of_film hy
  exact (heart_clear hx).2.away
    ⟨_, h.thin f, (h.layer.eqn f).symm.trans (congrArg Prod.snd e)⟩

/-- Through the core the vacuum reading is still that of the old cut. -/
private theorem recipe (hq : (t, σ) ∈ tunnel.base) (hx : x ∈ heart) :
    Annals.layer p (slot t, σ) (rStar • x) = 0 ∧
    (Annals.layer p).b (slot t, σ) (rStar • x) = vStar • ((reel p σ).vac t x).2 := by
  have e := h.news.at_vacuum (h.vacuum hq (h.core hx))
  have far := h.shift.past_of_far hq (heart_clear hx).2.away
  rw [h.layer.vac_eq, Function.comp_apply, h.shift.agree h.layer.good h.layer.refill far] at e
  exact e

variable [Bore.DryFlow] [OffRail]

omit [EmissionCurve.Props] in
private theorem span (d : Tuning) : CutTransferData (level p) (oil p) v where
  shift := h.shift
  old := h.layer.good
  refill := h.layer.refill
  faint _ hq := OffRail.faint h.ok _ hq.2 _ hq.1
  dry := d

variable [NearlyInternal.ColKernelTheory]

private theorem sound (d : Tuning) (hσ : σ ∈ disk) :
    Sound (fun s => (Annals.layer p).b (s, σ)) (wall p σ) dry := by
  apply sound_of_reading (σ := σ) h.shift
  intro t ht x hx
  have hq : (t, σ) ∈ tunnel.base := ⟨ht, hσ⟩
  have ho := h.layer.vacuum_sub (h.vacuum hq (free hx))
  exact ⟨ho, ((h.span d).transfer ho).adjust (h.germ hq (free hx)) Subset.rfl⟩

private theorem bank (d : Tuning) (ht : t ∈ late) (hσ : σ ∈ disk)
    (he : x 2 = (right p).top) :
    JetBound cap (fun y => (right p).bVac ((t, σ), y)) ((right p).Y ((t, σ), x))
      (Real.exp (-0.22) / max ‖emissionTimescale‖ ‖t‖) := by
  have hq : (t, σ) ∈ tunnel.base := ⟨ht, hσ⟩
  have hf : ((t, σ), x) ∈ (right p).faces := ⟨h.base hq, Or.inr he⟩
  have hm := h.layer.of_film (h.layer.of_face hf)
  have ho := h.layer.vacuum_sub (h.atlas.vac_face hf)
  have hy : surface (reel p).height ((t, σ), x) ∈ tunnel.half (level p) .outer :=
    ⟨h.layer.maps hm, h.layer.face_side (i := .outer) hf he⟩
  rw [h.layer.vac_eq]
  refine ((h.span d).transfer ho).outer ht ?_
  rw [h.layer.eqn hm]
  intro bad
  cases ((h.shift.lit_half hy).mp bad).2

end Edition

end

/-!
## Mixing through the core

Use the sharp estimates also with the first variation mixed in. The
readouts on the heart are analytic in this parameter (pre-mix), so
as in Join the derivative cost is covered by the small mixing coefficient.
-/

section Combine

section

variable [Scale] [Params] [FarApart] [Capacity] [Stress]
variable {f : Prompt → 𝓡 → AsymptoticVector3 → AsymptoticVector3} {p : Prompt}

/-- If a value/jet estimate holds for the difference between a scaled reading
and a reference model, it's preserved under mixing. -/
private theorem mix_jet (h : JoinedLayer.Gauge.Clear f heart)
    (hp : p.OK) {x : AsymptoticVector3} (hx : x ∈ heart)
    (c : 𝓡) {g : AsymptoticVector3 → AsymptoticVector3} (hg : RegularOn g heart) {P A}
    (b : ∀ σ ∈ disk, JetBound P (fun y => c • f p σ y - g y) x A) :
    JetBound P (fun y => c • JoinedLayer.Gauge.play f p y - g y) x A := by
  let a := fun q σ y => c • f q σ y - g y
  have ready : JoinedLayer.Gauge.Clear a heart :=
    ⟨h.isOpen,
     fun q hq => ((RegularOn.const c).smul (h.reg q hq)).sub hg.liftRight,
     fun y hy => ((RigOn.const c).smul (h.rig y hy)).sub (RigOn.const _)⟩
  apply (ready.plays_jet hp hx b).congr
  filter_upwards [h.isOpen.mem_nhds hx] with y hy
  dsimp only [JoinedLayer.Gauge.play, a]
  have r := h.slice hp hy
  simp only [sub_eq_add_neg]
  rw [JoinedLayer.Gauge.mix_plus ((RegularAt.const c).smul r) (.const (-g y)),
    JoinedLayer.Gauge.mix_const, JoinedLayer.Gauge.mix_scale r]

end

section

variable [NearlyInternal.ColKernelTheory]
wvariable FarApart ReportLaw AnnalsLaw OffRail ChamberSolution.FinaleLaw
  EmissionCurve.Props

/-- Readings in the lab frame. Velocity still in slot units. -/
private def view (t : 𝓡) (p : Prompt) (σ : 𝓡) (x : AsymptoticVector3) :=
  (Annals.layer p).b (slot t, σ) (rStar • x)

private theorem view_clear {t} (ht : t ∈ late) : JoinedLayer.Gauge.Clear (view t) heart where
  isOpen := open_heart
  reg p hp := by
    have pull : RegularOn (fun z : 𝓡 × AsymptoticVector3 => ((slot t, z.1), rStar • z.2))
      (disk ×ˢ heart) :=
      ((RegularOn.const _).prod RegularOn.id.fst).prod ((RegularOn.const _).smul RegularOn.id.snd)
    have h := (AnnalsLaw.historic hp).toEvolving.reg_b.comp pull
      (fun _ h => ⟨⟨second_hours ht, h.1⟩, trivial⟩)
    exact h
  rig x hx := by
    have r := OffRail.rig ht (heart_clear hx).2.out
    refine ((RigOn.const vStar).smul (r.mono (Set.prod_mono Subset.rfl disk_loose)).snd).congr ?_
    rintro ⟨p, σ⟩ ⟨hp, hσ⟩
    obtain ⟨_, h⟩ := issued hp
    exact (h.recipe ⟨ht, hσ⟩ hx).2.symm

variable [Stress]

private theorem clear (d : Tuning) {p : Prompt} (hp : p.OK) :
    Clear (Annals.layer p).combined dry := by
  obtain ⟨_, h⟩ := issued hp
  have sub : heart ⊆ Bore.bore := fun _ hx => bore_inner (heart_clear hx).1
  apply clear_of_reading
  intro t ht x hx
  refine ⟨fun _ => sub hx, ?_⟩
  intro i hi
  refine mix_jet (view_clear ht) hp hx vStar⁻¹
    (d _ ht _ i hi heart open_heart (fun _ => sub)).reg ?_
  intro σ hσ
  have hq : (t, σ) ∈ tunnel.base := ⟨ht, hσ⟩
  exact (((h.span d).core hq hx).adjust (h.germ hq (h.core hx)) Subset.rfl).jet hi

end

end Combine

public theorem speed [NearlyInternal.ColKernelTheory] :
    WStep (FarApart OffRail EmissionCurve.Props
      Bore.DryLaw Bore.DryLocal ReportLaw AnnalsLaw ChamberSolution.FinaleLaw) (: Speeds) := by
  filter_upwards
  intros
  constructor
  · intro p hp t ht R x he
    obtain ⟨_, h⟩ := issued hp
    exact h.bank tuning ht ChamberSolution.zero_mem_disk he
  · intro p hp
    obtain ⟨_, h⟩ := issued hp
    exact h.sound tuning ChamberSolution.zero_mem_disk
  · intro p s σ x hp hs hσ hx
    obtain ⟨_, h⟩ := issued hp
    have e := (h.recipe (t := term s) ⟨term_late.mpr hs, hσ⟩ hx).1
    rwa [slot_term, smul_inv_smul₀ rStar_pos.ne'] at e
  · intro _ p hp
    exact clear tuning hp
  · intro _ s x hs hx
    have r := (view_clear (term_late.mpr hs)).plays_rig hx
    unfold JoinedLayer.Gauge.play view at r
    rw [slot_term, smul_inv_smul₀ rStar_pos.ne'] at r
    exact r

end SpeedStep

end HarmonicTransfer.Guard.Late

end

end OAI.MathematicalPhysics.NavierStokes
