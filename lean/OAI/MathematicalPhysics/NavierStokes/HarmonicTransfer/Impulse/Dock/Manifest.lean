module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AirFieldsOfIncidentPotential
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.SolvingWithBoundsAndExactEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ferries
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Retention
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Steer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Resize

/-! # Corrected history -/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
namespace Dock
open Analysis.AsymptoticField TrigonometricField FiberEquations
open Set hiding pi
open EmissionCurve.Shoal (et ex ea)
open scoped FastPack

/-! ## Feeding the extra incident -/

section

open Incident Match

variable [Scale] [Params] [EmissionCurve] {d : ℕ}

/-- Extra incident on our tile. -/
def whiff (k : Kick d) : Air Cloud := k.wind.via narrowC

lemma get_whiff (k : Kick d) (u : Air.Key) : u.get (whiff k) = narrowC (u.get k.wind) :=
  u.via ..

lemma same_whiff (k : Kick d) : SameAir tile.dom k.wind (whiff k) := by
  have h f : SameSky tile.dom f (narrowC f) :=
    fun p hp y hy => (narrowC_apply f (x := (p, y)) ⟨hp, hy⟩).symm
  exact ⟨h _, h _, h _, h _⟩

variable [KickLaw] {k : Kick d}

lemma whiff_zero : whiff (0 : Kick d) = 0 := by
  rw [whiff, KickLaw.zero]
  have e := map_zero narrowC
  exact Prod.ext e (Prod.ext e (Prod.ext e e))

omit [EmissionCurve] [KickLaw] in
private lemma read {a : Tile ((𝓡 × 𝓡) × 𝓡)} {c : Air (TrigonometricField a.sky)} {d : Air Cloud}
    (h : SameAir tile.dom c d) {x} (hx : x ∈ tile.dom) {y} (hy : ‖y‖ < Column.reach) :
    c.via (fun f => f (x, y)) = d.via (fun f => f (x, y)) :=
  Prod.ext (h.φ _ hx _ hy)
    (Prod.ext (h.r _ hx _ hy) (Prod.ext (h.z _ hx _ hy) (h.ang _ hx _ hy)))

lemma whiff_eval (hk : k.OK) {t x a h} (ht : t ∈ clock.dom) (hh : ‖h‖ < Column.reach) :
    (whiff k).via (fun f => f (((t, x), a), h)) = sample k.veil t x a h := by
  have hx : ((t, x), a) ∈ tile.dom := mem_tile.mpr ht
  exact (read (same_whiff k) hx hh).symm.trans ((KickLaw.good hk).eval ⟨hx, hh⟩)

variable [FarApart]

lemma whiff_clear [EmissionCurve.Props] (hk : k.OK) : platform.Clear (whiff k) :=
  wide_tile.vacuum (EmissionCurve.same_surface wide_tile.left wide_tile.right)
    (same_whiff k) (KickLaw.good hk).vacuum

lemma whiff_cost (hk : k.OK) (u : Air.Key) :
    highLoom.major.Fits (u.get (whiff k)) ∧ ‖u.get (whiff k)‖ ≤ fleck := by
  have h := KickLaw.good hk
  rw [get_whiff]
  refine cloud_fit ?_ ⟨u.all h.periodic, u.all h.angular⟩ (D := {y | ‖y‖ ≤ 1})
    (norm_zero.le.trans zero_le_one) ?_
  · exact (u.star_get _).trans (congrArg u.get h.real)
  · exact fun p hp => (u.all h.jet p hp).mono_set fun _ hv =>
      ⟨hv.1.1.1, le_trans hv.1.1.2 (show ‖K‖⁻¹ ≤ 1 by tfast),
        le_trans hv.1.2 (show ‖K‖⁻¹ ≤ 1 by tfast), hv.2⟩

omit [FarApart] in
lemma whiff_early (hk : k.OK) (u : Air.Key) (p) (hp : p ∈ tile.sky.dom)
    (he : p.1.1.1 ≤ start) : u.get (whiff k) p = 0 := by
  rw [get_whiff, narrowC_apply _ hp]
  have e := congrArg u.get ((KickLaw.good hk).zero (p := p) hp he)
  rw [u.via] at e
  exact e.trans (by cases u <;> rfl)

lemma puff_whiff [EmissionCurve.Props] {k : Probe → Kick d} (hk : ∀ p, Live p → (k p).OK)
    (hd : ∀ b, Disc (fun z => k (z, b))) (hr : ∀ z : 𝓡, ‖z‖ < 1 → k (z, false) = 0) :
    Puff (fun p => whiff (k p)) := by
  have cost (u : Air.Key) :
      Impulse.Good highLoom.major.mood (fun p => u.get (whiff (k p))) fleck := by
    refine ⟨fun b => ?_, fun hz => ?_, fun hz b => (whiff_cost (hk (_, b) hz) u).2⟩
    · simp only [get_whiff]
      have hg := KickLaw.disc (hd b) (fun z hz => hk (z, b) hz)
      exact (u.disc hg).map (narrowC.restrictScalars 𝓡)
    · exact Weave.Pair.mem
        ⟨fun b => (whiff_cost (hk (_, b) hz) u).1, fun p hp he =>
          (whiff_early (hk (_, false) hz) u p hp (le_of_lt he)).trans
            (whiff_early (hk (_, true) hz) u p hp (le_of_lt he)).symm⟩
  exact ⟨⟨cost .r, cost .z, cost .a⟩, (cost .pot).mono (by tfast),
    fun p hp => whiff_clear (hk p hp), fun z hz => by rw [hr z hz, whiff_zero]⟩

end

/-!
## Returning from a launch

For archiving, read the final story on the tile. The caps required
for the light fields (excluding pressure) use terminalRate, compatible
with the pace rate. For short-time flow control we only pay for a single
spatial derivative of the layer-coordinate velocity.
-/

section

open ChamberSolution Story
open scoped Matrix.Norms.Elementwise FastScroll

variable [Scale] [cfg : Params]

/-! ### Ferry stability -/

variable [EmissionCurve]

lemma stable [FarApart] (s : Scroll tile)
    (u : ‖s.story.film.u‖ ≤ pocket) (v : ‖s.story.film.v‖ ≤ pocket)
    (w : ‖s.story.film.w‖ ≤ pocket) :
    s.Ferries clock.dom := by
  have win : Steer.Window tile clock.dom := {
    op := clock.isOpen
    ord := clock_ord
    span := fun _ ht => (norm_clock ht).trans (by tfast)
    dom := fun _ => mem_tile.mpr
    wide := by
      intro x a hx ha
      have hw : Steer.width ≤ ‖physK‖⁻¹ := by tfast
      exact ⟨⟨clock.zero_mem_cap, hx.trans hw⟩, ha.trans hw⟩
    radius := by tfast }
  intro b i y hy
  refine (win.swift hy u v w ?_).mono Subset.rfl (by tfast)
  exact fun _ hs _ ht => (mul_le_mul_of_nonneg_left (length hs _ ht) (by tfast)).trans_lt (by tfast)

/-! ### Light costs and periodicity -/

variable [FarApart] {S : Spine loom}

omit [EmissionCurve] in
private lemma heavy : floorCap (Real.exp (-cfg.B 2000)) ⊆ tile.qSlab.cap := by
  refine floor_in ?_ ?_ ?_
  · intro v hv; change ‖v‖ ≤ timeWidth; exact le_trans hv (by tfast)
  · intro v hv; change ‖v‖ ≤ ‖physK‖⁻¹; exact le_trans hv (by tfast)
  · tfast

private lemma split_light (t : 𝓡) (v : Site) (h : v ∈ lightCap (terminalRate t)) :
    ∃ s : 𝓡, ‖s‖ ≤ (rate t)⁻¹ ∧ v - s • loom.q.time.dir ∈ tile.qSlab.cap := by
  have l : Real.exp (-cfg.B 240) ≤ scalePowerNorm (-1000) := by tfast
  obtain ⟨hv, ht⟩ := norm_floor l h.1
  refine ⟨v.t, ?_, heavy ⟨um_sub hv ?_, ?_⟩⟩
  · rw [← one_div, le_div_iff₀' (rate_pos _)]
    change (max width⁻¹ (‖Slot.hStar‖ * terminalRate t)) * _ ≤ _
    rw [max_mul_of_nonneg _ _ (norm_nonneg _), mul_assoc]
    exact max_le ((mul_le_mul_of_nonneg_left ht (by tfast)).trans (by tfast))
      ((mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)).trans (by tfast))
  · have e : ‖loom.q.time.dir‖ = 1 := by
      change ‖((((((1 : 𝓡), 0), 0), 0), 0) : Site)‖ = _
      simp [Prod.norm_def]
    rw [norm_smul, e, mul_one]
    exact ht.trans l
  · change ‖v.t - v.t * 1‖ ≤ _
    rw [mul_one, sub_self, norm_zero]
    exact (Real.exp_pos _).le

lemma zlap : EmissionCurve.per • Frame.ez = loom.q.lap false := by
  change EmissionCurve.per • (((ex, 0), 0)) = ((EmissionCurve.per • ex, 0), 0)
  simp

lemma poised {f : TrigonometricField tile.qSlab}
    (r : star f = f) (h : loom.q.Turns f) : Scroll.Poised f := by
  refine ⟨r, ?_, h true⟩
  rw [ZPeriodic, zlap]
  exact h false

/-! ### Export final story -/

abbrev Kit.scroll (k : Kit) : Scroll tile := (k.finish.story, k.draft.coeff, k.finish.full)

variable [EmissionCurve.Props] [PagesTheory]

namespace Launch
variable {k : Probe → Kit} (h : Launch S k)
include h

def tally : Patch.Var → ℝ
  | .cell .p => roof
  | _ => purse

abbrev issue (v : Kit) :=
  Patch.ofStory v.scroll.story v.finish.u

lemma panel : ∀ j, Good S.mood (fun p => (issue (k p)).part j) (tally j) := by
  have H := h.after
  have l : pocket ≤ purse := by tfast
  rw [Patch.Var.all, CellVar.all]
  exact ⟨⟨⟨⟨H.vx.mono l, H.spin.mono l, H.drift.mono l⟩,
        H.density (budget S), H.h.size.val.mono (show _ ≤ purse by tfast), H.pressure (budget S)⟩,
      ⟨H.wx.val.mono l, H.wa.val.mono l⟩, H.wq.val.mono l, H.inv_length.mono l⟩,
    H.u.r.mono l, H.u.z.mono l, H.u.a.mono l⟩

lemma cell (j) :
    Good S.mood (fun p => (k p).scroll.story.cell j) (tally (.cell j)) := by
  simpa only [issue, Patch.cell_ofStory] using h.panel (.cell j)

lemma base : ∀ j, Good loom.major.mood (fun p => (k p).scroll.story.base j) roof :=
  BaseVar.all.mpr
    ⟨⟨(h.after.rims .inner).size.val.mono (by tfast), h.after.rim_pressure (budget S) .inner⟩,
      (h.after.rims .outer).size.val.mono (by tfast), h.after.rim_pressure (budget S) .outer⟩

lemma story_disc (b) : Disc (fun z => (k (z, b)).scroll.story) :=
  Story.disc_iff.mpr
    ⟨fun j => (h.cell j).disc b, fun j => (h.base j).disc b⟩

variable {z : 𝓡} (hz : ‖z‖ < 1)
include hz

lemma vel : (k (z, true)).scroll.velocity = (k (z, true)).finish.u :=
  (h.chronicles hz).vel

lemma calibre : (k (z, true)).scroll.Calibre := by
  have e : (k (z, true)).scroll.panel = issue (k (z, true)) := by
    rw [Scroll.panel, h.vel hz]
  refine ⟨heavy, ?_, ?_⟩
  · rw [e]
    exact fun j => ((h.panel j).norm hz true).trans (by unfold tally; split <;> tfast)
  rw [e]
  intro j hj b i s hs
  have hn := (h.panel j).norm hz true
  have hp := ((Spine.pair ((h.panel j).mem hz)).fits true b i).pace
  exact (Cloth.Quick.jet hp hs (split_light _)).mono
      (((FiberEquations.strip_norm_le ..).trans hn).trans
        (by unfold tally; split; contradiction; tfast))

lemma sound [Skyline] (σ)
    (weight : ∀ b i, ∀ {s}, s ∈ tile.qSlab.dom →
      (k (z, true)).draft.coeff b i s = ↑(weight (terminalCoeff σ) b i s))
    (quiet : ∀ b i, ∀ {s : Site}, s ∈ tile.qSlab.dom → s.q ∈ qBand.rims →
      (k (z, true)).draft.story.film.w b i s = 0)
    (marker : ∀ b i, ∀ {s : Site}, s ∈ tile.qSlab.dom →
      Skyline.night b i s.q = 1 → Skyline.gamma b i s.q = 0 →
      (k (z, true)).draft.story.film.w b i s = 0) :
    (k (z, true)).scroll.Sound σ where
  laws := (h.chronicles hz).laws
  traces := (h.chronicles hz).traces
  poised := .of_all (fun j b i =>
    let m := (Spine.pair ((h.cell j).mem hz)).fits true b i
    poised m.real m.turns) (fun _ => trivial)
  realAir s := by
    have r {f c} (hf : Good highLoom.major.mood f c) : star (f (z, true)) = f (z, true) :=
      ((Weave.pair (hf.mem hz)).fits true).real
    have H := h.after.full s
    have a := r ((h.after.sky s).add h.after.incident)
    have b := r H.r
    have c := r H.z
    have d := r H.a
    exact ⟨a, b, c, d⟩
  height := (h.after.h.size.val.norm hz true).trans_lt (by tfast)
  rim
    | .inner => ((h.after.rims .inner).size.val.norm hz true).trans_lt (by tfast)
    | .outer => ((h.after.rims .outer).size.val.norm hz true).trans_lt (by tfast)
  coefficient := weight
  quiet := quiet
  marker := marker
  speed := by
    rw [h.vel hz]
    have H := h.after.u
    rw [Prod.norm_def, Prod.norm_def]
    exact (max_le (H.r.norm hz true) (max_le (H.z.norm hz true)
      (H.a.norm hz true))).trans (by tfast)
  density := ((h.after.density (budget S)).norm hz true).trans (by tfast)

lemma ferries : (k (z, true)).scroll.Ferries clock.dom :=
  stable _ (h.after.vx.norm hz true) (h.after.spin.norm hz true) (h.after.drift.norm hz true)

lemma seam :
    SameStory (nodes (clock.dom ∩ Iic start)) (k (z, true)).scroll.story
      (k (z, true)).draft.story := by
  rw [← h.story_false hz]
  refine .of_all (fun j x hx b i y hy q hq => ?_) (fun j x hx => ?_)
  · exact ((Spine.pair ((h.cell j).mem hz) b i).seam.iic ((x, y), q)
      ⟨⟨mem_tile.mpr hx.1, hy⟩, hq⟩ hx.2).symm
  · exact ((Weave.pair ((h.base j).mem hz)).seam.iic x
      (mem_tile.mpr hx.1) hx.2).symm

lemma rested (he : (k (z, true)).wind = 0) :
    (k (z, true)).scroll.story = (k (z, true)).draft.story := by
  change (k (z, true)).finish.story = _
  rw [Kit.rest _ he]
  exact (h.before_exact (p := (z, true)) hz).2.2

end Launch

end

/-! ## Reading the last part of a short scroll -/

section

open ChamberSolution ThroughLayer
open scoped FastScroll FastEnds

variable [Scale] [Params] [FarApart]

abbrev stop := Segment.full
/-- For receiving the short story. -/
abbrev lobby := stop.flimsy
/-- Larger macro caps; for receiving rims (also vacuum, adding height). -/
abbrev hall := stop.skin

lemma within : tile.dom ⊆ lobby.dom :=
  fun _ hx => (stop.flimsy_mem).mpr (clock_short (mem_tile.mp hx))

lemma fit : tile.cap ⊆ lobby.cap :=
  fun _ hv => stop.flimsy_cap.mpr
    ⟨le_trans hv.1.1 (by rw [timeWidth_eq]; tfast), hv.1.2, hv.2⟩

lemma below : tile.qSlab.dom ⊆ lobby.qSlab.dom :=
  prod_mono (prod_mono within Subset.rfl) Subset.rfl

lemma below_cap : tile.qSlab.cap ⊆ lobby.qSlab.cap :=
  prod_mono (prod_mono fit Subset.rfl) Subset.rfl

lemma hall_dom : tile.dom ⊆ hall.dom := within
lemma hall_cap : tile.cap ⊆ hall.cap := fit.trans stop.flimsy_le

lemma from_lobby : SameArea tile.dom lobby tile :=
  ⟨tile.isOpen, within, Subset.rfl⟩
lemma from_hall : SameArea tile.dom hall tile :=
  ⟨tile.isOpen, hall_dom, Subset.rfl⟩

def receiveB : TrigonometricField lobby →L[𝓒] Ground := TrigonometricField.restrict within fit
def receiveQ : TrigonometricField lobby.qSlab →L[𝓒] TrigonometricField tile.qSlab :=
    TrigonometricField.restrict below below_cap
def receiveH : TrigonometricField hall →L[𝓒] Ground := TrigonometricField.restrict hall_dom hall_cap
def receiveC : TrigonometricField hall.sky →L[𝓒] Cloud :=
  TrigonometricField.restrict (prod_mono hall_dom Subset.rfl) (prod_mono hall_cap Subset.rfl)

open ContinuousLinearMap in
def receiveL : lobby.FVol →L[𝓒] Layer :=
  pi (fun b => (pi (fun i => receiveQ.comp (proj i))).comp (proj b))

open ContinuousLinearMap in
lemma receiveL_eq (f b i) : receiveL f b i = receiveQ (f b i) := by
  simp only [receiveL, pi_apply, comp_apply, proj_apply]

lemma receiveB_apply (f) {x} (hx : x ∈ tile.dom) : receiveB f x = f x :=
  restrict_apply _ _ _ hx

lemma receiveQ_apply (f) {x} (hx : x ∈ tile.qSlab.dom) : receiveQ f x = f x :=
  restrict_apply _ _ _ hx

lemma receiveH_apply (f) {x} (hx : x ∈ tile.dom) : receiveH f x = f x :=
  restrict_apply _ _ _ hx

lemma receiveC_apply (f) {x} (hx : x ∈ tile.sky.dom) : receiveC f x = f x :=
  restrict_apply _ _ _ hx

lemma receiveL_apply (f b i) {x} (hx : x ∈ tile.qSlab.dom) : receiveL f b i x = f b i x := by
  rw [receiveL_eq, receiveQ_apply _ hx]

lemma receiveH_le (f) : ‖receiveH f‖ ≤ ‖f‖ := norm_restrict_le ..

lemma receiveL_le (f) : ‖receiveL f‖ ≤ ‖f‖ := by
  refine FiberEquations.norm_le_of_strip (fun b i => ?_)
  rw [receiveL_eq]
  exact (norm_restrict_le ..).trans (FiberEquations.strip_norm_le ..)

lemma sameL (f) : SameLayer tile.dom f (receiveL f) :=
  fun x hx b i y hy q hq => (receiveL_apply f b i (x := ((x, y), q)) ⟨⟨hx, hy⟩, hq⟩).symm

variable [Capacity] [Short] [EmissionCurve] (r : Request)
abbrev inbox := Short.scroll stop r

/-- Baseline data received on our tile. -/
def depot : Draft platform where
  story := (inbox r).story.via receiveB receiveL
  coeff := receiveL (inbox r).coeff
  air s := (Short.air stop r s).via receiveC

namespace depot

lemma cell (j) : (depot r).story.cell j = receiveL ((inbox r).story.cell j) :=
  Story.cell_via ..

lemma base (j) : (depot r).story.base j = receiveB ((inbox r).story.base j) :=
  Story.base_via ..

lemma story : SameStory tile.dom (inbox r).story (depot r).story := by
  refine .of_all (fun j => ?_) (fun j => ?_)
  · rw [cell]
    exact sameL _
  · rw [base]
    exact fun _ hx => (receiveB_apply _ hx).symm

lemma wind (s) : SameAir tile.dom (Short.air stop r s) ((depot r).air s) :=
  let h (f) : SameSky tile.dom f (receiveC f) :=
    fun x hx y hy => (receiveC_apply f (x := (x, y)) ⟨hx, hy⟩).symm
  ⟨h _, h _, h _, h _⟩

lemma air (s) : SameAir tile.dom ((inbox r).air s) ((depot r).air s) := by
  have h (f) : SameSky tile.dom (stop.weakenSky f) f :=
    fun _ hx _ hy => restrict_apply _ _ _ ⟨within hx, hy⟩
  exact SameAir.trans ⟨h _, h _, h _, h _⟩ (wind r s)

variable [Skyline] [Layout] [ShortOK] {r} (hr : r.OK)
include hr

lemma rim (s) : ((depot r).story.rim s).h = receiveH (Short.rim stop r s) := by
  have h := base r (.h s)
  change _ = receiveB ((Short.book stop r).rim s).h at h
  rw [← (hr.good stop).height_eq] at h
  refine h.trans (TrigonometricField.ext (fun x hx => ?_))
  rw [receiveB_apply _ hx, receiveH_apply _ hx]
  exact restrict_apply _ _ _ (within hx)

lemma rim_small (s) : ‖((depot r).story.rim s).h‖ ≤ thin := by
  rw [rim hr]
  exact (receiveH_le _).trans ((hr.good stop).narrow s)

lemma weight (b i) {s} (hs : s ∈ tile.qSlab.dom) : (depot r).coeff b i s =
    ↑(weight (terminalCoeff r.stress) b i s) :=
  (receiveL_apply _ _ _ hs).trans ((hr.good stop).sound.coefficient _ _ (below hs))

lemma quiet (b i) {s : Site} (hs : s ∈ tile.qSlab.dom) (hq : s.q ∈ qBand.rims) :
    (depot r).story.film.w b i s = 0 :=
  (receiveL_apply _ _ _ hs).trans ((hr.good stop).sound.quiet _ _ (below hs) hq)

lemma marker (b i) {s : Site} (hs : s ∈ tile.qSlab.dom) (hn : Skyline.night b i s.q = 1)
    (hg : Skyline.gamma b i s.q = 0) : (depot r).story.film.w b i s = 0 :=
  (receiveL_apply _ _ _ hs).trans ((hr.good stop).sound.marker _ _ (below hs) hn hg)

variable [EmissionCurve.Props]

lemma clear (s) : platform.Clear ((depot r).air s) := by
  exact from_hall.vacuum (EmissionCurve.same_surface hall_dom from_hall.right) (wind r s)
    ((hr.atmosphere.vac stop s).mono hall_dom)

lemma valid [PagesTheory] : (depot r).Valid := by
  have a := EmissionCurve.same_surface within from_lobby.right
  have g := hr.good stop
  exact {
    laws := from_lobby.laws a (story r) (sameL _) (g.sound.laws.mono within)
    traces s := from_lobby.traces a ((story r).rim s) (air r s) (g.sound.rim s)
      ((rim_small hr s).trans_lt (by tfast)) (Page.Meets.mono (g.sound.traces s) within)
    quiet := by
      intro x hx b i y hy q hq e
      change (fld tile et ex ea).lev _ _ _ _ _ _ = _
      rw [fld_lev, TrigonometricField.ev_apply]
      exact quiet hr _ _ ⟨⟨hx, hy⟩, hq⟩ e
    h := (receiveL_le _).trans g.height
    rim
      | .inner => rim_small hr .inner
      | .outer => rim_small hr .outer }

end depot

end

/-! ## Writing to the impulse record

Sufficiency of the readiness hypotheses on one spine, for the actual
short scroll (see `Stock.record`).
-/

section

open ChamberSolution ThroughLayer
open scoped FastScroll FastEnds

variable [Scale] [Params] [FarApart] [Capacity] [Short] [EmissionCurve]

abbrev whirl (p : Prompt) : Bool → Match.Kick degree
  | false => 0
  | true => p.kick

/-- Kit pair with and without extra incident. -/
def cargo (p : Prompt) (σ : 𝓡) (b : Bool) : Kit where
  draft := depot (p.request σ)
  wind := whiff (whirl p b)

abbrev kit (p : Prompt) (σ : 𝓡) := cargo p σ true

abbrev log : Record where
  scroll p σ := (kit p σ).scroll
  jump p σ := (kit p σ).mark

abbrev Requests (r : 𝓡 → Request) := Disc r ∧ ∀ z, ‖z‖ < 1 → (r z).OK

variable [Incident.KickLaw]

lemma idle (p : Prompt) (σ : 𝓡) (e : p.kick = 0) : (kit p σ).wind = 0 := by
  change whiff p.kick = 0
  rw [e, whiff_zero]

lemma play_ok {p : Prompt} (hp : p.OK) (σ) :
    let k := kit p σ
    k.scroll.Play k.mark (older p σ) id (fun _ => 1) p.kick.veil := by
  intro k s t ht x a y hy
  have h : ((t, x), a) ∈ tile.dom := mem_tile.mpr ht
  rw [one_smul, add_right_comm]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (read (depot.air (p.request σ) s) h hy)
    (read (same_jump k.lip k.drift k.sway s) h hy))
    (whiff_eval hp.kick (x := x) (a := a) ht hy).symm).symm

variable [EmissionCurve.Props] [PagesTheory]

/-- Requirement for the baseline: on one spine, ready for all requests. -/
def Stock (S : Spine loom) :=
  ∀ ⦃r : 𝓡 → Request⦄, Requests r → Ready (ferry S) (fun p => depot (r p.1))

variable [Skyline] [Layout] [ShortOK] {S : Spine loom}

abbrev vessel (f : 𝓡 → Prompt × 𝓡) (z : Probe) := cargo (f z.1).1 (f z.1).2 z.2

namespace Stock
variable (h : Stock S)
include h

lemma launch {f : 𝓡 → Prompt × 𝓡} (hd : Disc f)
    (hf : ∀ z, ‖z‖ < 1 → f z ∈ promptSet ×ˢ loose) :
    Launch S (vessel f) := by
  have r : Requests (fun z => (f z).1.request (f z).2) :=
    ⟨hd.fst.fst.fst.prodMk (hd.fst.fst.snd.prodMk hd.snd),
      fun z hz => Prompt.OK.request (hf z hz).1 (hf z hz).2⟩
  refine ⟨h (r := fun z => (f z).1.request (f z).2) r, ?_,
    fun z hz => depot.clear (r := (f z.1).1.request (f z.1).2) (r.2 z.1 hz), fun _ _ => rfl⟩
  exact puff_whiff (k := fun z => whirl (f z.1).1 z.2)
    (fun | (_, false), _ => Match.Kick.ok_zero | (z, true), hz => Prompt.OK.kick (hf z hz).1)
    (fun | false => Disc.const 0 | true => hd.fst.snd) (fun _ _ => rfl)

variable {p : Prompt} (hp : p.OK) {σ : 𝓡} (hs : σ ∈ loose)
include hp hs

lemma test : Launch S (vessel (fun _ => (p, σ))) :=
  h.launch (Disc.const _) (fun _ _ => ⟨hp, hs⟩)

lemma seam :
    SameStory (nodes (common p)) (kit p σ).scroll.story (older p σ).story := by
  have g := h.test hp hs
  have z := (norm_zero (E := 𝓡)).trans_lt zero_lt_one
  have sub : nodes (common p) ⊆ tile.dom := fun _ hx => mem_tile.mpr hx.1
  refine SameStory.trans ?_ ((depot.story (p.request σ)).symm.mono sub)
  by_cases e : p.kick = 0
  · have r : (kit p σ).scroll.story = _ := g.rested (z := 0) z (idle _ _ e)
    rw [r]; exact .refl
  exact (g.seam z).mono (fun _ hx => ⟨hx.1, hx.2.resolve_right e⟩)

lemma blank (t) (ht : t ∈ common p) : Addendum.Blank (kit p σ).mark t := by
  rcases ht.2 with e | e
  · exact fun x a => (h.test hp hs).blank (z := 0) ((norm_zero (E := 𝓡)).trans_lt zero_lt_one)
      (p := ((t, x), a)) (mem_tile.mpr ht.1) e
  · rw [Kit.mark_rest _ (idle _ _ e)]
    exact fun _ _ => ⟨rfl, rfl⟩

lemma good : let _ := log; Record.Good p σ := by
  let _ := log
  have g := h.test hp hs
  have r := hp.request hs
  have z := (norm_zero (E := 𝓡)).trans_lt zero_lt_one
  have v : Live (0, true) := z
  exact {
    sound := g.sound (z := 0) z σ (depot.weight r) (depot.quiet r) (depot.marker r)
    ferries := g.ferries (z := 0) z
    calibre := g.calibre (z := 0) z
    play := play_ok hp σ
    blank := h.blank hp hs
    seam := h.seam hp hs
    derivative_norm := g.mark_derivative (p := (0, true)) v
    budget := g.charge (p := (0, true)) v }

omit hp hs

theorem record : ∃ _ : Record, RecordOK := by
  let a := log
  exact ⟨a, {
    good hp _ hs := h.good hp hs
    story := fun f hd hf => (h.launch (f := f) hd hf).story_disc true
    jump := fun f hd hf => (h.launch (f := f) hd hf).mark_disc true }⟩

end Stock

end

end Dock
end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
