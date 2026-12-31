module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.RealizationByApertureKernel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureColumns.PressureFilmAssemblyOnApertureLots
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.AtlasLight
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Beams

/-!
# Booking pressure columns via KH

We request profiles by filing a program in an album.
After the KH construction serves the request, glue the releases to a film.
-/

open OAI.Analysis AsymptoticField.PlanarIsometry
open AsymptoticField.SeparatedParameters
open scoped AsymptoticField.Hyperfinite NormEstimates
open scoped VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureColumns

open AsymptoticField Set Cadence PressureLaw LocalProgram
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-!
## Requesting KH columns

File the pressure program, lot by lot. Each lot uses the profiles
at the corresponding station. The speaker weight carries the
oscillatory station slice mask; we also trim on approach to ensure
we only have to cover the inner aperture. Pins are not trimmed.
-/

open ShearAmplifier.Loom

section
wvariable Program Atlas.Charts FinalInsertion.Collars
  HarmonicTransfer.BufferedCylinder.Day Cadence.Act LaunchLabels.Address

open Program

def payload (i : Station) (M : Switch.ι → FieldOn AsymptoticMatrix3)
    (j : Switch.ι) : FieldOn AsymptoticMatrix3 :=
  if panel.station j = i then fun p => M j (p.1, push p.2) else fun _ => 0

def source (i : Station) : KernelSynthesis.Source Switch.ι Switch.σ where
  sensor := payload i panel.sensor
  actor := payload i panel.actor
  pin j k x := panel.pin j k (push x)
  weight _ x := Booking.trim i x * mask i x

abbrev album : Album where
  focus _ := panel.focus
  source := source

/-- Our album has this particular set of requests.
For use after fulfillment; the laws realizing them will then be
matched back up to the intended panel. -/
class AlbumData [Album] : Prop where
  requested (i : Station) : Album.source i = source i

end

/-!
## Alignment to through-screen frames

For the entire high pressure calendar, short-path screen motion has
*the same germ* on lots as the long-path hat motion. The pressure
vacuum frame may have a different third column, but agrees on the
horizontal test direction. On `wide`, after undoing label recharting, that
direction is exactly proportional to the Roll flag axis, with
a fixed (positive) factor. Vacuum strain also the same, because
these are active A lanes.
-/

open Canvas

namespace Booking
open Stages hiding chart
open Shade

variable [Scale]

def factor (i : Station) : 𝓡 := AsymptoticField.fixed (Real.sqrt (1 + (i.val : ℝ) ^ 2))⁻¹

lemma factor_pos (i) : 0 < factor i :=
  by rw [factor, ← fixed_zero (F := ℝ), fixed_lt]; positivity

lemma pole (i : Station) (a) :
    (GramTriple.mount (station i).e a).d = factor i • PressureLaw.fixed i := by
  change mk3 ![-(factor i * -1), factor i * AsymptoticField.fixed (i.val : ℝ)] 0 = _
  rw [fixed_natCast]
  ext j
  fin_cases j
  · change -(factor i * -1) = factor i * 1
    rw [mul_neg, neg_neg]
  · rfl
  · exact (mul_zero (factor i)).symm

lemma screen_smul {c : 𝓡} (hc : c ≠ 0) (v : AsymptoticVector3) : screen (c • v) = screen v := by
  rw [screen, screen, smul_dotProduct, dotProduct_smul,
    Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
  rw [smul_smul c c, smul_smul c c, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero hc hc), mul_one]

variable [p : Params]

-- As in the rest of this directory, grouping lemmas at common levels
-- of wiring prerequisites for simplicity (not minimizing dependencies).

variable {i : Station} {x y : AsymptoticVector3} {t : 𝓡}
wvariable Framed

lemma regionEq (i) : (Canvas.chart i).U = lot i := Framed.region _

lemma on (hx : x ∈ lot i) : x ∈ (Canvas.chart i).U := (regionEq i).symm ▸ hx
lemma lotOf (hx : x ∈ (Canvas.chart i).U) : x ∈ lot i := regionEq i ▸ hx

lemma launchEq (i) : (Canvas.chart i).launch = t2.start t2.m := Framed.launch _

wvariable HarmonicTransfer.FarApart GridOK Calendar Routes
  HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma lead (i) : (Canvas.chart i).launch + margin ≤ onset := by
  have small : margin ≤ 0.01 := (col_lt (by norm_num) (by norm_num; tfast)).le
  rw [launchEq]
  refine le_trans (add_le_add (Atlas.start_neck le_rfl).le small) ?_
  exact (sub_add_cancel _ _).trans_le (GridOK.timed₁.laws.launch_lt B_le).le

omit [Calendar] [Depth₁] [Depth₂] in
lemma tape (i) : wide ⊆ (Canvas.chart i).tape :=
  Icc_subset_Icc_left (((le_add_of_nonneg_right (cpowN_pos _).le).trans (lead i)).trans wake.le)

wvariable Plots YardLaws VorticityClearance.Across
  Atlas.Premium VorticityClearance.Motif WindingPlacement.ArcOK
  FinalInsertion.CollarLaw FinalInsertion.StationLaw Atlas.ScreenOK

abbrev short := ShearAmplifier.Sharp.Screen.short

omit [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Canvas] [FinalInsertion.Collars]
  [Framed] [HarmonicTransfer.FarApart] [Calendar] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [Depth₂] [Plots] [YardLaws] [ReferenceMotion.Plate] [Atlas.Charts] [Atlas.Premium]
  [VorticityClearance.Motif] [WindingPlacement.ArcOK] [FinalInsertion.CollarLaw] in
lemma lights {q : Event} (ht : q.1 ∈ high) (hx : q.2 ∈ lot i) :
    short q = rough q := by
  have rear : q.1 ∈ VorticityClearance.rear := high_J ht
  have lane : q.2 ∈ VorticityClearance.front := ⟨ward_field hx.1, Or.inl (litOf hx).2⟩
  change ShearAmplifier.Sharp.Screen.short _ = VorticityClearance.Rough.y q
  rw [Atlas.ScreenOK.short, VorticityClearance.Across.active ⟨high_season ht, lane⟩]
  unfold Atlas.shortPose VorticityClearance.Cleared.vanguard VorticityClearance.Cleared.Y
  rw [ite_eq_left rear, ite_eq_left rear]

omit [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Canvas] [FinalInsertion.Collars]
  [Framed] [Calendar] [Depth₁] [Depth₂] [Plots] [YardLaws] [ReferenceMotion.Plate] [Atlas.Charts]
  [Atlas.Premium] [VorticityClearance.Motif] [WindingPlacement.ArcOK] [FinalInsertion.CollarLaw] in
lemma litAt (ht : t ∈ wide) (hx : x ∈ lot i) :
    short =ᶠ[nhds (t, x)] rough :=
  Filter.mem_of_superset
    ((high_rep.isOpen.prod (openLot i).isOpen).mem_nhds ⟨wide_high ht, hx⟩)
    (fun _ h => lights h.1 h.2)

omit [FinalInsertion.InsertionBounds] [ShearAmplifier.Sharp.Screen] [Canvas]
  [FinalInsertion.Collars] [Framed] [Calendar] [Routes] [Depth₁] [Depth₂]
  [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Across]
  [VorticityClearance.Motif] [FinalInsertion.CollarLaw] [Atlas.ScreenOK] in
lemma forward (ht : t ∈ wide) (hx : x ∈ lot i) :
    (t, push x) ∈ site.b.dom :=
  ⟨wide_high ht, (here hx).1⟩

omit [FinalInsertion.InsertionBounds] [ShearAmplifier.Sharp.Screen] [Canvas] [FinalInsertion.Collars] [Framed]
  [HarmonicTransfer.FarApart] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [Depth₂] [Plots] [YardLaws] [VorticityPreparation.LaunchDepth.Cabinet]
  [Repinning.Base] [VorticityClearance.Across] [VorticityClearance.Motif] [WindingPlacement.ArcOK]
  [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw] [Atlas.ScreenOK] in
lemma undo (t) (hx : x ∈ ward) : shift pull (t, push x) = (t, x) :=
  Prod.ext rfl (inverse.left (ward_field hx))

variable (day : ClearDay site clear)
include day

omit [Calendar] [Depth₁] [Depth₂] [FinalInsertion.CollarLaw] in
lemma strainEq (ht : t ∈ wide) (hx : x ∈ lot i) :
    (Canvas.chart i).A (t, x) = (shadow.L (t, push x)).Av := by
  have h := forward ht hx
  rw [Framed.strain _ _ (on hx) _ (tape i ht), MovingDomain.strainY_congr (litAt ht hx)]
  have b : (shadow (t, push x)).B = 0 := latch (high_pad h) (here hx).2
  have spot : (shadow (t, push x)).OK := day.vie.spot _ h
  rw [Vie.L, spot.vacuum, b, zero_mul, add_zero]
  change _ = MovingDomain.strainY shade _
  rw [Shade.strain (high_pad h), undo t hx.1]

abbrev arrow (i) := shadow.L.direction (steer i)

omit [FinalInsertion.InsertionBounds] [ShearAmplifier.Sharp.Screen] [Canvas] [Framed]
  [Calendar] [Depth₁] [Depth₂] [FinalInsertion.CollarLaw] [Atlas.ScreenOK] in
lemma ray (ht : t ∈ wide) (hx : x ∈ lot i) :
    arrow i (t, push x) = MovingDomain.frame rough (t, x) *ᵥ PressureLaw.fixed i := by
  have h := forward ht hx
  have eq : jac pull (push x) * jac push x = 1 :=
    push_change.inverse_rule inverse.left (ward_field hx.1)
  refine ((day.vie.spot _ h).horiz _ (day.horizontal i _ h.2)).trans ?_
  change MovingDomain.frame shade (t, push x) *ᵥ jac push (pull (push x)) *ᵥ _ = _
  rw [reframe (high_pad h), undo t hx.1, inverse.left (ward_field hx.1),
    Matrix.mulVec_mulVec, mul_assoc, eq, mul_one]

omit [Calendar] [Depth₁] [Depth₂] [FinalInsertion.CollarLaw] in
lemma directionEq (ht : t ∈ wide) (hx : x ∈ lot i) :
    ((Canvas.chart i).axes (t, x)).d = factor i • arrow i (t, push x) := by
  rw [ray day ht hx, Framed.axes _ _ (on hx) _ (tape i ht)]
  change MovingDomain.frame short (t, x) *ᵥ (GramTriple.mount (station i).e _).d = _
  rw [MovingDomain.frame_congr (litAt ht hx), pole, Matrix.mulVec_smul]

omit day

/-! ### Filing -/

wvariable Program
open Program

variable {j : Switch.ι} {M : Switch.ι → FieldOn AsymptoticMatrix3}
variable (ok : panel.OK site clear)

section

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂]
  [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Across]
  [VorticityClearance.Motif] [FinalInsertion.CollarLaw] [Atlas.ScreenOK] [Switch] [Program] in
/-- Station studio in hats maps to the pressure slab. -/
lemma enters {q : Event} (h : q ∈ (Canvas.chart i).studio) :
    (q.1, push q.2) ∈ site.b.slab wide := ⟨h.1, (here (lotOf h.2)).1⟩

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Act]
  [Encore] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
  [FinalInsertion.InsertionBounds] [ShearAmplifier.Sharp.Screen] [Canvas] [FinalInsertion.Collars] [Framed]
  [HarmonicTransfer.FarApart] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [Depth₂] [Plots] [YardLaws] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
  [VorticityClearance.Cleared] [VorticityClearance.Rough] [VorticityClearance.Across]
  [ReferenceMotion.Plate] [Atlas.Premium] [VorticityClearance.Motif] [WindingPlacement.ArcOK]
  [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw] [Atlas.ScreenOK] in
lemma carried {q : Event} (h : payload i M j q ≠ 0) : M j (q.1, push q.2) ≠ 0 := by
  unfold payload at h
  split at h
  · exact h
  · exact (h rfl).elim

include day ok

omit [Calendar] [Depth₁] [Depth₂] [FinalInsertion.CollarLaw] in
lemma sentProgram (h : panel.Program site clear M) (i) :
    KernelSynthesis.Source.Program (Canvas.chart i) (payload i M) := by
  constructor
  · refine ⟨high, high_rep.isOpen, ord_high, wide_high, ?_⟩
    rw [regionEq]
    have b := (requestLift i).full h.bill
    exact ((ok.station_var.map (· = i)).bill_ite b (Bill.zero.mono b.nonneg)).mono (by tfast)
  intro j q hq
  rw [payload]
  split
  · subst i
    obtain ⟨tf, r⟩ := h.plane j _ (enters hq)
    refine ⟨tf, ?_⟩
    rw [directionEq day hq.1 (lotOf hq.2), Matrix.mulVec_smul]
    exact smul_eq_zero_of_right _ r
  · simp [STF]

omit [Calendar] [Depth₁] [Depth₂] in
lemma sourceOK (i) : (source i).OK (Canvas.chart i) panel.focus where
  sensor := sentProgram day ok ok.sensor i
  actor := sentProgram day ok ok.actor i
  pin := by
    rw [regionEq]
    exact ((requestLift i).spatial ok.bill_pin).mono (by tfast)
  weight := Bill.const (((priced i).restrict (.jet (subset_univ _) requestSub)).mono (by tfast))
  aperture j x _ h := by
    rw [Framed.collar]
    exact (shade_lt (left_ne_zero_of_mul h)).le
  left j q hq h := ok.sensor_guard j (q.1, push q.2) (enters hq) (carried h)
  right j q hq h := ok.actor_guard j (q.1, push q.2) (enters hq) (carried h)

omit [Calendar] [Depth₁] [Depth₂] in
lemma ready :
    letI := album
    Filed :=
  letI := album
  ⟨fun i => patch (regionEq i) (Framed.collar i),
    fun _ => ⟨ok.size, ok.focus_var, ok.timing⟩,
    sourceOK day ok⟩

end

/-!
## Speaker and microphone matching

On `wide`, on each station lot:

* Extending profiles is invariant under positive constant rescaling
  of the axis.
* Thus each roll target speaker (resp microphone) is exactly its
  pressure counterpart in recharted labels at the addressed station,
  and zero if not addressed.
* Also, within the ward each pressure speaker lives entirely on
  its addressed lot (after recharting). Indeed it needs both the
  mask to fire and a label in the block. On this support we have
  taken the trim factor identically one.

These are exact identities for the unmarked kernels, not stability
estimates.
-/

section

variable {a : 𝓡}

include day in
omit [Calendar] [Depth₁] [Depth₂] [FinalInsertion.CollarLaw] in
lemma reprise (h : panel.Program site clear M) (e : panel.station j = i)
    (ha : a ∈ wide) (ht : t ∈ wide) (hx : x ∈ lot i) :
    (Canvas.chart i).extend a (payload i M j) (t, x) =
      shadow.L.extend a (panel.dir clear j) (M j) (t, push x) := by
  -- Same trace extension, since scaling an axis doesn't change its
  -- screen and we only use the lengths through their ratios in time.
  have sub := ordConnected_Icc.uIcc_subset ha ht
  let F q := contract (shadow.L q).Av (M j q) / clen (arrow i q)
  have r : RegularOn F site.b.dom := by
    simp only [F, div_eq_mul_inv]
    exact (reg_contract day.vie.regAv (h.bill.tab j).reg).mul
      (day.scene i).reg.snd.snd.snd
  have n := r.ni.comp (NearlyInternalOn.id.prod (.const (push x))) (fun _ hs => forward (sub hs) hx)
  have pos := factor_pos i
  have k : EqOn (fun s => contract ((Canvas.chart i).A (s, x)) (M j (s, push x)) /
      clen ((Canvas.chart i).axes (s, x)).d)
      (fun s => (factor i)⁻¹ • F (s, push x)) (uIcc a t) := by
    intro s hs
    dsimp only
    rw [strainEq day (sub hs) hx, directionEq day (sub hs) hx, clen_smul, abs_of_pos pos,
      div_mul_eq_div_div_swap, div_eq_inv_mul]
    rfl
  rw [payload, ite_eq_left e, Panel.dir, e]
  simp only [KernelSynthesis.Chart.extend, planeExtend, Lantern.extend, integrate, interval]
  rw [intervalIntegral_congr k, intervalIntegral_smul n, directionEq day ht hx, screen_smul pos.ne',
    clen_smul, abs_of_pos pos, smul_eq_mul, mul_mul_mul_comm, mul_inv_cancel₀ pos.ne', one_mul]
  rfl

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Act]
  [Encore] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
  [FinalInsertion.InsertionBounds] [ShearAmplifier.Sharp.Screen] [FinalInsertion.Collars] [Framed]
  [HarmonicTransfer.FarApart] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [Depth₂] [Plots] [YardLaws] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
  [VorticityClearance.Cleared] [VorticityClearance.Rough] [VorticityClearance.Across]
  [ReferenceMotion.Plate] [Atlas.Premium] [VorticityClearance.Motif] [WindingPlacement.ArcOK]
  [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw] [Atlas.ScreenOK] in
lemma offStation (e : panel.station j ≠ i) (M : Switch.ι → FieldOn AsymptoticMatrix3) :
    (Canvas.chart i).extend a (payload i M j) (t, x) = 0 := by
  simp [payload, e, KernelSynthesis.Chart.extend, planeExtend,
    integrate, interval, contract, intervalIntegral_const]

abbrev speaks (j) := panel.speaker clear j
abbrev hears (j) := panel.microphone clear j

omit [FinalInsertion.InsertionBounds] [ShearAmplifier.Sharp.Screen] [Canvas] [Framed] [HarmonicTransfer.FarApart]
  [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] [Plots]
  [YardLaws] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Across]
  [WindingPlacement.ArcOK] [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw] [Atlas.ScreenOK] in
lemma speaksEq (hx : x ∈ ward) (j t) : speaks j (t, push x) =
    mask (panel.station j) x •
      shadow.L.extend start (panel.dir clear j) (panel.actor j) (t, push x) :=
  congrArg (· • _) (masked hx _)

include day ok

omit [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [ShearAmplifier.Sharp.Screen]
  [Canvas] [Framed] [GridOK] [Calendar] [Routes] [Depth₁] [Depth₂] [YardLaws]
  [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Cleared]
  [VorticityClearance.Across] [ReferenceMotion.Plate] [Atlas.Premium] [WindingPlacement.ArcOK]
  [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw] [Atlas.ScreenOK] in
lemma speaksBlock (ht : t ∈ wide) (hx : x ∈ ward) (h : speaks j (t, x) ≠ 0) :
    x ∈ site.Q := by
  have n := Performs.extend.natural day.venue.board (wide_high start_wide)
    (day.scene (panel.station j)).reg
  exact n.holds (ok.actor.support j) t (wide_high ht) x hx
    (fun e => h ((congrArg (_ • ·) e).trans (smul_zero _)))

omit [FinalInsertion.InsertionBounds] [ShearAmplifier.Sharp.Screen] [Canvas] [Framed] [GridOK]
  [Calendar] [Routes] [Depth₁] [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet]
  [Repinning.Base] [VorticityClearance.Across] [WindingPlacement.ArcOK] [Atlas.ScreenOK] in
lemma speaksHere (ht : t ∈ wide) (hx : x ∈ ward) (h : speaks j (t, push x) ≠ 0) :
    x ∈ lot (panel.station j) ∧ trim (panel.station j) x = 1 := by
  have b := Plots.block_range.covers (speaksBlock day ok ht (push_ward hx) h)
  refine locates (inverse.left (ward_field hx) ▸
    yard_mono (by norm_num) (pull_yard (by norm_num) b)) fun e => ?_
  exact h (by rw [speaksEq hx, e, zero_smul])

omit [Calendar] [Depth₁] [Depth₂] [FinalInsertion.CollarLaw] in
lemma hearsMatch (ht : t ∈ wide) (hx : x ∈ lot i) (e : panel.station j = i) :
    (source i).microphone (Canvas.chart i) j (t, x) = hears j (t, push x) :=
  reprise day ok.sensor e finish_wide ht hx

omit [Calendar] [Depth₁] [Depth₂] in
lemma speaksMatch (ht : t ∈ wide) (hx : x ∈ lot i) (j) :
    (source i).speaker (Canvas.chart i) j (t, x) = speaks j (t, push x) := by
  change (trim i x * mask i x) • (Canvas.chart i).extend start (payload i panel.actor j) (t, x) = _
  by_cases e : panel.station j = i
  · subst i
    rw [reprise day ok.actor rfl start_wide ht hx, mul_smul, ← speaksEq hx.1]
    by_cases z : speaks j (t, push x) = 0
    · rw [z, smul_zero]
    rw [(speaksHere day ok ht hx.1 z).2, one_smul]
  rw [offStation e, smul_zero]
  exact (not_ne_iff.mp fun h => e
    (FinalInsertion.Station.port_unique (speaksHere day ok ht hx.1 h).1 hx)).symm

end

/-!
## Booking

After aperture programming on KH lots. Each lot now realizes a book
over branch (not target column) indices. Roll sync identifies the
unmarked kernels and gives exact low-beat cancellation there.

We use the *same* branch type for the film; across lots
these branch indices and marks are common. After tapering
and extending, at any label there is at most one lot concerned
in the sum (none away from lots). So we can carry Roll sync
identities to the film by termwise equality on each side.
-/

wvariable Running Planned AlbumData
open Program Releases

abbrev release := film poster

omit [WindingPlacement.Interlude] [ShearAmplifier.Sharp.Screen] [Framed] [HarmonicTransfer.FarApart]
  [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] [Plots]
  [YardLaws] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Cleared]
  [VorticityClearance.Rough] [VorticityClearance.Across] [ReferenceMotion.Plate] [Atlas.Charts]
  [Atlas.Premium] [VorticityClearance.Motif] [WindingPlacement.ArcOK] [FinalInsertion.CollarLaw]
  [FinalInsertion.StationLaw] [Atlas.ScreenOK] [Program] [Album] [Planned] [AlbumData] in
lemma seats : Ready poster := ⟨Running.marked, Running.booth⟩

omit [Plots] [YardLaws] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
  [VorticityClearance.Cleared] [VorticityClearance.Rough] [VorticityClearance.Across]
  [ReferenceMotion.Plate] [Atlas.Premium] [VorticityClearance.Motif] [WindingPlacement.ArcOK]
  [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw] [Atlas.ScreenOK] [Depth₁] [Depth₂] in
lemma run (hx : x ∈ lot i) :
    KernelSynthesis.Sync (Canvas.chart i) x play (source i) (book i) (castAt i x) := by
  rw [← AlbumData.requested]
  exact Planned.programs i x (on hx) play ⟨⟨lead i, wake.le⟩, rfl, rfl⟩ _
    (Running.testimony i x (on hx))

omit [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
  [FinalInsertion.InsertionBounds] [ShearAmplifier.Sharp.Screen] [Canvas] [FinalInsertion.Collars] [Framed]
  [Calendar] [Depth₁] [Depth₂] [Plots] [YardLaws] [VorticityPreparation.LaunchDepth.Cabinet]
  [Repinning.Base] [VorticityClearance.Cleared] [VorticityClearance.Rough] [VorticityClearance.Across]
  [ReferenceMotion.Plate] [Atlas.Charts] [Atlas.Premium] [VorticityClearance.Motif]
  [WindingPlacement.ArcOK] [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw]
  [Atlas.ScreenOK] [Switch] [Program] [KernelSynthesis.Kit] [Releases] [Stripe]
  [ShearAmplifier.Terminal] [ShearAmplifier.Apt.Sponsor] [Running] [Album] [Planned] [AlbumData] in
lemma spanYear : span ⊆ season :=
  span_wide.trans (wide_high.trans high_season)

omit [VorticityClearance.Motif] [Atlas.ScreenOK] [Depth₁] [Depth₂] in
lemma playOK : release.OK final := by
  refine seats.ok fun M m y _ t ht => ?_
  by_cases b : ∃ i, pull y ∈ lot i
  · obtain ⟨i, hx⟩ := b
    refine Eq.trans ?_ ((run hx).kill _ m.beat m.trace m.left m.right _ ht)
    exact congrArg total (funext fun j => seats.interchange (spanYear ht) hx j
      (fun a s _ => intervalIntegral onset tailI (fun u => contract (s u) (M u)) • a)
      (fun _ _ => smul_zero _))
  simp only [away _ b, smul_zero, total_zero]

include day ok

omit [Album] [Planned] [AlbumData] [Calendar] [Depth₁] [Depth₂] in
/-- Lift a kernel comparison observable (including pin comparisons).
Single sensor sample suffices here, as opposed to the full sensor history
in low-beat cancellation. -/
lemma paired (hy : y ∈ ward) (ht : t ∈ span) {s} (hs : s ∈ span)
    (F : AsymptoticMatrix3 → AsymptoticMatrix3 → (Switch.σ → 𝓡) → AsymptoticMatrix3)
    (z : ∀ b r, F 0 b r = 0)
    (matchup : ∀ i, ∀ x ∈ lot i,
      (total fun j => F ((castAt i x).actor j t)
        ((castAt i x).sensor j s) (fun k => (book i).pin j k x)) =
      total fun j => F ((source i).speaker (Canvas.chart i) j (t, x))
        ((source i).microphone (Canvas.chart i) j (s, x)) (fun k => (source i).pin j k x)) :
    (total fun j => F (release.actor j (t, y))
      (release.sensor j (s, y)) (fun k => release.pin j k y)) =
    total fun j => F (speaks j (t, y)) (hears j (s, y)) (fun k => panel.pin j k y) := by
  -- Write the pressure RHS in terms of x := pull y.
  conv_rhs => rw [← inverse.right (ward_field hy)]
  by_cases b : ∃ i, pull y ∈ lot i
  · obtain ⟨i, hx⟩ := b
    refine Eq.trans ?_ ((matchup i _ hx).trans ?_)
    · exact congrArg total (funext fun j => seats.interchange (spanYear ht) hx j
        (fun a m => F a (m s)) (fun _ => z _))
    refine congrArg total (funext fun j => ?_)
    rw [speaksMatch day ok (span_wide ht) hx]
    by_cases e : speaks j (t, push (pull y)) = 0
    · rw [e, z, z]
    have lot := (speaksHere day ok (span_wide ht) (pull_ward hy) e).1
    rw [hearsMatch day ok (span_wide hs) hx (FinalInsertion.Station.port_unique lot hx)]
    rfl
  have quiet j : speaks j (t, push (pull y)) = 0 :=
    not_ne_iff.mp fun e => b ⟨_, (speaksHere day ok (span_wide ht) (pull_ward hy) e).1⟩
  simp [release, away _ b, quiet, z, total_zero]

omit [Depth₁] [Depth₂] in
lemma sync : release.Sync final panel clear where
  kernel _ hy _ ht _ hs Z :=
    paired day ok hy ht hs (fun a m _ => contract a Z • m)
      (fun _ _ => by simp [contract]) (fun _ _ hx => (run hx).kernel _ ht _ hs Z)
  signal _ hy _ ht k :=
    paired day ok hy ht ht (fun a _ r => r k • a)
      (fun _ _ => smul_zero _) (fun _ _ hx => (run hx).signal _ ht k)

end Booking

open Booking

theorem filed :
    WStep (YardLaws VorticityClearance.Across Atlas.Premium WindingPlacement.ArcOK Depth₁ Depth₂
        Designation FinalInsertion.CollarLaw FinalInsertion.StationLaw LocalProgram.Compare
        Program.OK Atlas.ScreenOK Framed)
      (Album AlbumData : Filed) := by
  filter_upwards
  intros
  obtain ⟨rfl, rfl, rfl⟩ := (inferInstance : Designation)
  let := clock
  let := floor
  let := office
  let := album
  exact ⟨album, ⟨fun _ => rfl⟩, Booking.ready Compare.matchup.clear Program.OK.qualifies⟩

theorem booking :
    WStep (YardLaws VorticityClearance.Across Atlas.Premium WindingPlacement.ArcOK Depth₁ Depth₂
        Designation FinalInsertion.CollarLaw FinalInsertion.StationLaw LocalProgram.Compare
        Program.OK Atlas.ScreenOK Framed AlbumData Atlas.Poster Relay.Helm.Fitted
        ShearAmplifier.Apt.Sponsored Running Planned) (: Booked) := by
  filter_upwards
  intros
  obtain ⟨rfl, rfl, rfl⟩ := (inferInstance : Designation)
  let := clock
  let := floor
  let := office
  constructor
  rw [Stages.front_eq]
  refine ⟨CueNo, inferInstance, release, playOK,
    sync Compare.matchup.clear Program.OK.qualifies, ?_⟩
  rw [ShearAmplifier.Apt.Sponsored.native]
  intro β M S
  rw [Running.native]
  exact seats.law

end PressureFeedback.PressureColumns

end

end OAI.MathematicalPhysics.NavierStokes
