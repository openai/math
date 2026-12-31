module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Spill.Day.Junction
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Site
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Spill.MomentumPicardStep
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Light
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.Analysis.AsymptoticField.InducedField
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.VorticityClearance.Spill

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set Repinning
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Day

-- Arguments are in a common setting.

variable [Scale] [p : Params]
wvariable HarmonicTransfer.FarApart GridOK Depth₁
  ReferenceMotion.Days Accepted Hotel Booking Playbill.Theatre
open BufferedCylinder (Signal)

/-! ## Taper and Picard solution -/

namespace Picard

/-! ### Weight -/

variable {t : 𝓡} {σ : Pitch} {Z : ℝ}

abbrev w (t) := (depthProfile t ^ 2)⁻¹

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page]
  [ReferenceMotion.Days] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Signal] [Base] [Return.Baseline] [Accepted] [Hotel] [Playbill.Theatre] in
lemma weight : Weight lodge w where
  nonneg _ _ := inv_nonneg.mpr (sq_nonneg _)
  unit t _ := inv_le_one_of_one_le₀ (one_le_pow₀ (one t))

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [ReferenceMotion.Days]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Booking] [Playbill.Theatre] in
lemma via_volume {p q} (hp : p ∈ lodge.S) (hq : q ∈ lodge.S) :
    ‖rel (Y σ) p q‖ ≤ ‖rel (Y σ) q p‖ ^ 2 :=
  norm_ratio_bound ((move σ).vol _ hp) ((move σ).vol _ hq) le_rfl

omit [Depth₁] [Playbill.Theatre] in
lemma path {P} (h : sharp ≤ P) (σ) : ∀ x ∈ lodge.W, Paths lodge (Y σ) w start x P := by
  intro x hx
  refine ⟨?_, fun t ht u hu => ((legacy σ).relative t ht x hx u hu).mono
    (le_trans (by tfast) h)⟩
  have forward (s) (hs : s ∈ J) (t) (ht : t ∈ J) (le : s ≤ t) :
      ‖rel (Y σ) (s, x) (t, x)‖ ≤ rate 355 * depthProfile s / depthProfile t :=
    (legacy σ).prop s hs t ht le x hx
  intro t ht s hs
  have hs' := ready.ord.uIcc_subset start_mem ht hs
  rcases mem_uIcc.mp hs with a | a
  · have vol := via_volume (σ := σ) (q := (s, x)) (show (t, x) ∈ lodge.S from ⟨ht, hx⟩) ⟨hs', hx⟩
    trop [one s, one t, forward s hs' t ht a.2, vol, h]
  · -- pre-launch: depths agree
    have le : depthProfile t ≤ depthProfile s := (Booking.top t).trans
      (Booking.mount.ge.trans (Booking.anti a.2))
    trop [one s, one t, forward t ht s hs' a.1, h, le]

/-! ### Feedback taper

The transition fits inside the collar. This taper is one
until the junction gate. Don't taper the momentum itself:
this way its time derivative invoices no cutoff cost, and
it is just the feedback that must be restored on the dock.
-/

abbrev length := cpowN (-p.B 300)

def taper (t) := 1 - cramp gate length t

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [ReferenceMotion.Days]
  [Material.Farm] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
  [Base] [Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [RP.BannerID] [Accepted] [Hotel] [Booking] [Playbill.Theatre] in
lemma taper_gate (h : t ≤ gate) : taper t = 1 := by
  rw [taper, cramp.left (cpowN_pos _) h, sub_zero]

omit [JoinedLayer.Page] [ReferenceMotion.Days] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Signal] [Base] [Return.Baseline] [Accepted] [Hotel] [Playbill.Theatre] in
lemma taper_depth (h : taper t ≠ 0) : rate 357 ≤ depthProfile t := by
  have ht : t ≤ gate + length := le_of_not_gt fun hv =>
    h (by rw [taper, cramp.right (cpowN_pos _) hv.le, sub_self])
  have deep : gate + length ∈ (LaunchDepth.Track.toGate t1) nodeJ :=
    ⟨gate, self_mem_Iic, by rw [add_sub_cancel_left]; tfast⟩
  exact GridOK.j.lo.trans
    ((Depth₁.line.toGate (Nat.zero_le _) node deep).trans (Booking.anti ht))

omit [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [ReferenceMotion.Days]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Booking] [Playbill.Theatre] in
lemma taper_lineExtensionBound : MovingDomain.LineExtensionBound lodge.clock taper 1 := by
  have v : MovingDomain.LineExtensionBound lodge.clock (cramp gate length) 1 :=
    Ink.loan ok (fun _ ht => (ready.dial.span_small ht.1).trans_le (by tfast))
      (cramp.reg gate length) (fun _ => cramp.jetNorm le_rfl)
  exact ((LineExtensionBound.const _ 1).mono (by simp)).sub_same v

abbrev vortex : Film :=
  fun σ p => taper p.1 • curl σ p

omit [JoinedLayer.Page] [ReferenceMotion.Days] [Playbill.Theatre] in
lemma cheap_vortex (σ) : Hourly (vortex σ) (fun _ => small) := by
  intro t ht x hx u hu
  by_cases h : rate 357 ≤ depthProfile t
  · exact ((taper_lineExtensionBound.fare (ok.sheet.ray ht hu)).smul
      ((legacy σ).curl t ht x hx u hu)).mono (by trop [one t, h])
  · refine LineExtensionBound.of_zero (by tfast) (fun s hs => ?_)
    have e : taper (t + s * u) = 0 :=
      by_contra fun ne => h ((taper_depth ne).trans_eq (Booking.same ht (ok.same_slit ht hu hs)))
    rw [vortex, e, zero_smul]

omit [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [ReferenceMotion.Days]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Booking] [Playbill.Theatre] in
lemma vortex_cargo (hz : slim ≤ Z) : Cargo lodge Z vortex := by
  have h := Hotel.ready hz
  have q := h.record.book.base (taper_lineExtensionBound.filed.from_clock h.record.ledger)
  refine ⟨?_, fun σ _ hp ne => h.vortex σ hp fun e => ne ?_⟩
  · unfold vortex
    have k : Cargo lodge Z curl := cargo_curl h
    spool [q, k.fresh]
  · rw [vortex, curl, e, smul_zero]

abbrev toll := rate 466

omit [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [ReferenceMotion.Days] [Hotel] [Booking] in
lemma strain (σ) : MovingDomain.Timely (book Z) (MovingDomain.strainY (Y σ)) toll := by
  have hh : H ≤ RP.rough := by tfast
  -- Passing through a common description of the domain and widths
  -- so the kernel need not compare the spatial caps.
  have same : Hourly (MovingDomain.strainY (Y σ)) (fun _ => toll) :=
    fun t ht x hx =>
      timely_of_lineExtensionBound_roll Accepted.jacobian.loan (turn hh) σ (t, x) ⟨ht, hx⟩
  exact fun _ hp => same _ hp.1 _ hp.2

lemma feedback (hz : slim ≤ Z) :
    Feedback lodge Y Signal.shutter Z w start vortex toll where
  ready := Hotel.ready hz
  weight := weight
  mem := start_mem
  one := by tfast
  preserves := preserves_of_keeps Hotel.keeps (Hotel.ready hz) weight
  paths := path (by tfast)
  strain := strain
  vortex := vortex_cargo hz
  cheap := fun σ _ hp => cheap_vortex σ _ hp.1 _ hp.2
  active := fun σ x hx => .inl (path le_rfl σ x hx)

/-! ### Remaining force -/

abbrev cost := toll ^ 3 * drip
abbrev lamp := lodge.lamp Y

def due (n : Film) : Film :=
  fun σ p => lamp n σ p ⨯₃ (curl σ p - vortex σ p)

variable {n : Film}

lemma due_docked (hz : slim ≤ Z) (hn : Load lodge Z w n cost) :
    Docked Z (due n) balance := by
  have h := feedback hz
  have g : Cargo lodge Z (due n) :=
    cargo_echo h.ready hn.toCargo ((cargo_curl h.ready).sub h.vortex)
  have paid : Priced (book Z) (due n) balance := by
    refine ⟨g.fresh.tag, g.fresh.improve h.ready.record.turn (by tfast) ?_⟩
    rintro σ ⟨t, x⟩ ⟨ht, hx⟩ u hu
    exact ((h.preserves hn σ t ht x hx u hu).cross
      (((legacy σ).curl t ht x hx u hu).sub (cheap_vortex σ t ht x hx u hu))).mono
        (by trop [one t])
  exact {
    price := paid.cut
    inside := g.inside
    quiet σ p _ ht := by rw [due, vortex, taper_gate ht, one_smul, sub_self, map_zero]
  }

variable [NearlyInternal.ColKernelTheory]

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [ReferenceMotion.Days]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Booking] [Playbill.Theatre] in
lemma motion {f m}
    (ha : Arrival lodge Y Z start m (f + echo lodge Y vortex n) n) (σ) :
    Generates lodge.S lodge.K (Y σ) (lamp n σ) 0 ((f - due n) σ) (n σ) := by
  have a := ha.law σ
  have zero := Current.zero (move σ) ready.inlage.slice
  refine Dynamics.generate (move σ) ready.inlage ready.outside a.reg (ha.inside σ)
    ?_ (by rw [add_zero]; exact fun _ _ => rfl)
    ⟨zero.reg, fun _ => zero.div_incident, fun _ => zero.curl_incident⟩
  intro p hp
  rw [a.law hp]
  change f σ p + lamp n σ p ⨯₃ vortex σ p =
    f σ p - due n σ p + lamp n σ p ⨯₃ curl σ p
  rw [due, map_sub]
  abel

wvariable Exposures

lemma solve {f m q} (tap : Tap Z f m q) :
    ∃ v g, Piece Z v 0 (f - g) (fun σ x => (F σ (start, x))ᵀ *ᵥ m σ x) ∧
      Docked Z g balance ∧ Cash RP.D (bill v) 1 := by
  -- Picard solve
  have h := feedback tap.tall
  have hm : Initial lodge Z m := ⟨tap.good, tap.inset⟩
  have pos : 0 < drip := by tfast
  have hf : Load lodge Z w f drip := by
    refine ⟨⟨tap.force, tap.inside⟩, pos.le, fun σ => ?_⟩
    simpa only [div_eq_mul_inv] using! tap.price σ
  obtain ⟨n, ha, hn, pay⟩ := h.solve hm hf (by simpa only [div_eq_mul_inv] using tap.size)
  have gen := motion ha

  refine ⟨lamp n, due n, ?_, due_docked tap.tall hn, ?_⟩
  · exact {
      fresh := h.ready.project hn.fresh hn.inside
      price σ := (h.preserves hn σ).mono (fun t _ => by trop [one t])
      delta σ := (gen σ).delta
      begins σ := ((gen σ).start start).congr (fun _ _ => rfl) (fun _ _ => rfl) (fun x hx => by
        unfold MovingDomain.freeze MovingDomain.oneForm
        rw [ha.value σ x hx.2])
    }
  · -- Pay for this velocity via its emission as compact momentum
    rw [bill, (gen 0).fade]
    exact (pay 0).mono (by tfast)

end Picard


section High

section

open Vertical
open PolarPhase (KP)

/-! ### On the dock -/

abbrev G : Reel KP AsymptoticMatrix3 :=
  fun σ p => (F σ p)ᵀ * F σ p

abbrev B : Reel KP AsymptoticMatrix3 :=
  fun σ p => (F σ p)ᵀ * F' σ p - (F' σ p)ᵀ * F σ p

def wind : Wind KP where
  c := air
  anchor := gate
  W := lodge.W
  core := lodge.core
  pause := Iic gate
  gate u := ⋃ i, RP.banner.gate i u
  phase := RP.banner.theta
  G := roll RP.banner G
  B := roll RP.banner B

/-! ### Prices

One and the same sheet of tests after rolling. This is the
`Day.part` sheet. -/

abbrev capTurn (z) := Ledger.turn (part (Real.exp z)) RP.banner.da
abbrev ledger := wind.ledger

wvariable RP.Ink

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page]
  [ReferenceMotion.Days] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
  [Base] [Return.Baseline] [Accepted] [Hotel] [Booking] [Playbill.Theatre] in
lemma sheet (z) : (ledger z).sheet = (capTurn z).sheet := by
  have e : (ledger z).cap = (capTurn z).cap := by
    funext t v
    apply Prod.ext
    · funext i
      change cpowN (if i = 2 then z else Wind.hLog) * v.1 i = StressInverse.cap _ _ _ _
      by_cases h : i = 2 <;> simp [StressInverse.cap, h, H, rate, Wind.hLog, Geo.rod]
    · change _ = RP.banner.da * v.2
      rw [RP.Ink.surface.uses.da]
      rfl
  unfold Ledger.sheet
  congr 1
  · ext p
    change (_ ∧ _ ∧ p.2.2 ∈ univ) ↔ _ ∧ _
    simp only [mem_univ, and_true]; rfl
  · rw [e]; rfl

/-! ### Setup and key regularity -/

section

wvariable YardLaws

omit [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Base] [Accepted] [Booking] [Playbill.Theatre] in
lemma rigged : wind.Rigged RP.banner where
  surface := RP.Ink.surface
  stable := RP.Ink.stable
  gates _ := rfl
  phase := rfl
  space := RP.Ink.W.symm
  outside := ready.open_side
  thick := by
    intro x hx y hy
    have h : ‖y - x‖ ≤ Real.exp (-p.B 281) := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy).le.trans (by tfast)
    exact ⟨YardLaws.stable hx.1 h, fun e => hx.2
      (YardLaws.stable e (by rwa [norm_sub_rev]))⟩
  clock := air_ok
  ord := ord
  anchor := anchor
  pause := fun _ ht => ordConnected_Iic.uIcc_subset self_mem_Iic ht.2
  short := fun _ ht => ready.duration _ _ (sub ht) (sub anchor)
  span := fun _ ht => span (sub ht)

end

lemma readyWind : wind.Ready RP.banner := by
  have f := (cheap_F le_rfl).fresh
  have f' := (cheap_F' le_rfl).fresh
  have g : Fresh RP.banner (part cheap) G := by unfold G; spool [f]
  have b : Fresh RP.banner (part cheap) B := by unfold B; spool [f, f']
  refine ⟨g.tag, b.tag, ?_, ?_⟩ <;> rw [sheet]
  · exact g.filed
  · exact b.filed

/-! ### Matching leading stack

Use the Final show after projecting to P. The RP leading
quote matches frames and rates on nodeStar, in depth-normalized
units. Go to our actual day via synchronization. Undo the
normalization; the cost fits because of shallow depth here.
-/

section

open ReferenceMotion (Days common)
open Playbill.FinalID (f)

omit [FarApart] [Depth₁] [JoinedLayer.Page] [Days] [Material.Farm]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal] [Base]
  [Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [RP.BannerID] [Accepted] [Hotel] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma star : nodeStar ≤ t1.m := GridOK.star.lt.le

omit [FarApart] [Depth₁] [Material.Farm] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Signal] [Base] [Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [RP.BannerID] [Accepted] [Hotel] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma nest : dock ⊆ common nodeStar :=
  Days.nest (GridOK.star_n.trans GridOK.nj).le node

wvariable Playbill.Premiered

omit [FarApart] [Depth₁] [RP.BannerID] [Accepted] [Hotel] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma sync (σ) : EqOn (f.yP σ nodeStar) (Y σ) (dock ×ˢ lodge.W) :=
  fun _ h => ((Playbill.Premiered.finale.journey _).sync _ _
    (Nat.zero_le _) GridOK.star_n.le ⟨nest h.1, h.2⟩).symm

abbrev pose : Geo.Final.FrameField :=
  fun p => (roll RP.banner F p, roll RP.banner F' p)

wvariable Playbill.Semiplay

omit [Depth₁] [Accepted] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma pose_eq {t x} (ht : t ∈ dock) (hx : x ∈ lodge.W) (θ) :
    Geo.taken Geo.Final.pose (f.YP nodeStar) (t, x, θ) = pose (t, x, θ) := by
  have h := (sync (θ - RP.banner.theta x)).eventuallyEq_of_mem
    ((air_ok.openRep.prod ready.open_W).isOpen.mem_nhds (x := (t, x)) ⟨ht, hx⟩)
  rw [Geo.taken, f.sample_YP, Geo.Final.pose, ← Playbill.Semiplay.theta]
  exact Prod.ext (MovingDomain.frame_congr h)
    (MovingDomain.frame_congr (h.eventuallyEq_nhds.mono fun _ => MovingDomain.dot_congr))

def arc (p : Pt KP) (v z : 𝓡) : Pt KP := (p.1 + z * v, p.2)

omit [Accepted] [Playbill.Theatre] [RP.Ink] in
lemma leading {L} (h : Geo.Final.Check (f.YP nodeStar) L) {p v}
    (hp : p ∈ wind.sky) (hv : v ∈ air.width p.1) :
    Fare (fun z => pose (arc p v z) - L (arc p v z)) (rate 463)⁻¹ := by
  have bar : Fare (fun z => Geo.bar₂ (depthProfile p.1)
    (pose (arc p v z) - L (arc p v z))) (rate 464)⁻¹ := by
    have ht := nest hp.1
    refine (h p.1 ((Days.card star).common_subset ht) v hv _ hp.2.1 p.2.2).congr
      (fun z hz => ?_)
    have e : d₁ Geo.Final.station p.1 = depthProfile p.1 :=
      (Depth₁.line.same (Nat.zero_le _) star ht.2).symm
    have inside := air_ok.mem hp.1 (air_ok.same_slit hp.1 hv hz)
    beta_reduce
    rw [e, Pi.sub_apply, pose_eq inside hp.2.1]; rfl
  have k := Geo.inv_sq_le (Geo.det_scale _) (Geo.norm_scale_le (one p.1))
  have undo : Fare (fun _ => (Geo.scale (depthProfile p.1))⁻¹) ((depthProfile p.1) ^ 2) :=
    (LineExtensionBound.const _ _).mono k
  have c := undo.mono (pow_le_pow_left₀ (pos p.1).le (depth hp.1) 2)
  refine (((bar.fst.matMul c).prod (bar.snd.matMul c)).mono
    (by rw [max_self]; tfast)).congr (fun _ _ => ?_)
  exact Prod.ext (Geo.bar_unscale ..).symm (Geo.bar_unscale ..).symm

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK]
  [Depth₁] [JoinedLayer.Page] [Days] [Material.Farm] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [Signal] [Base] [Return.Baseline] [Playbill.FinalID]
  [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking]
  [Playbill.Theatre] [RP.Ink] [Playbill.GhostID] [Playbill.Premiered] [Playbill.Semiplay] in
lemma product_gap {u u' v v' : 𝓡 → AsymptoticMatrix3} (hu : Fare u (rate 365))
    (hv : Fare v (rate 365)) (du : Fare (u - u') (rate 463)⁻¹)
    (dv : Fare (v - v') (rate 463)⁻¹) :
    Fare (fun z => (u z)ᵀ * v z - (u' z)ᵀ * v' z) (rate 363)⁻¹ := by
  have hu' : Fare u' (rate 365) :=
    (hu.sub_same (du.mono (by tfast))).congr (fun _ _ => (sub_sub_cancel ..).symm)
  refine (((du.transpose.matMul hv).mono (by tfast)).add_same
    ((hu'.transpose.matMul dv).mono (by tfast))).congr (fun _ _ => ?_)
  simp only [Pi.sub_apply, Matrix.transpose_sub, sub_mul, mul_sub]
  abel

omit [RP.Ink] in
lemma leadingMatch {l : Ladder} (h : Geo.Final.Check (f.YP nodeStar) (l 6)) :
    wind.Matches l := by
  intro p hp v hv
  have gap := leading h hp hv
  have dom : p ∈ (Ledger.turn (part cheap) RP.banner.da).dom := ⟨hp.1, hp.2.1⟩
  have u := (cheap_F le_rfl).loan.timely (part_ok H_cheap) p dom v hv
  have v' := (cheap_F' le_rfl).loan.timely (part_ok H_cheap) p dom v hv
  have a : Fare ((fun z => (pose (arc p v z)).1) - (fun z => (l 6 (arc p v z)).1)) _ := gap.fst
  have b : Fare ((fun z => (pose (arc p v z)).2) - (fun z => (l 6 (arc p v z)).2)) _ := gap.snd
  refine ⟨product_gap u u a a, ((product_gap u v' a b).sub_same
    (product_gap v' u b a)).congr (fun _ _ => ?_)⟩
  exact sub_sub_sub_comm ..

wvariable YardLaws RP.Ruling

lemma splits [SplitTheory] : wind.Splits := by
  obtain ⟨l, mount, grade, _, h⟩ := RP.Ruling.governing
  exact SplitTheory.splits rigged readyWind mount grade (leadingMatch h)

end

/-! ### Interpreting the input and output

When we get a field paid for on the dock, take its
sections and prolong to all times (by zero outside).
-/

abbrev DockField := Pt KP → AsymptoticVector3

variable {z A : ℝ}

omit p [FarApart] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [ReferenceMotion.Days]
  [Material.Farm] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
  [Base] [Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [RP.BannerID] [Accepted] [Hotel] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma shift_angle (t : 𝓡) (x : AsymptoticVector3) (θ u : Pitch) :
    (t, x, θ) + (0, 0, u) = (t, x, θ + u) := by simp

omit [FarApart] [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
  [Base] [Return.Baseline] [Accepted] [Hotel] [Booking] [Playbill.Theatre] in
lemma Docked.pays {f} (hf : Docked (Real.exp z) f A) :
    wind.Pays z A (roll RP.banner f) where
  filed := by rw [sheet]; exact hf.price.loan
  cycle := by
    rintro i ⟨t, x, θ⟩ hp
    rw [shift_angle]
    exact hf.price.tag.loops _ _ ⟨hp.1, hp.2.1⟩ ..
  allow := by
    rintro ⟨t, x, θ⟩ hp u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    rw [shift_angle]
    exact hf.price.tag.gate _ _ ⟨hp.1, hp.2.1⟩ θ i u hi
  core p hp hx := by
    unfold roll
    exact by_contra fun ne => hx (hf.inside _ (show (p.1, p.2.1) ∈ lodge.S
      from ⟨sub hp.1, hp.2.1⟩) ne).2
  quiet p hp := hf.quiet _ (p.1, p.2.1) ⟨sub hp.1, hp.2.1⟩

open Classical in
def prolong (f : DockField) : Film :=
  fun σ p => if p.1 ∈ dock then wind.sect σ f p.1 p.2 else 0

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page]
  [ReferenceMotion.Days] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
  [Base] [Return.Baseline] [Accepted] [Hotel] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma sky {t x θ} (ht : t ∈ dock) (hx : x ∈ lodge.W) : (t, x, θ) ∈ wind.sky :=
  ⟨ht, hx, trivial⟩

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page]
  [ReferenceMotion.Days] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
  [Base] [Return.Baseline] [Accepted] [Hotel] [Booking] [Playbill.Theatre] in
lemma prolong_docked {f} (h : wind.Pays z A f) : Docked (Real.exp z) (prolong f) A where
  inside σ p hp ne := ⟨hp.1, by_contra fun e => ne (by
    unfold prolong
    split
    · exact h.core _ (sky ‹_› hp.2) e
    · rfl)⟩
  quiet σ p hp ht := by
    unfold prolong
    split
    · exact h.quiet _ (sky ‹_› hp.2) ht
    · rfl
  price := by
    have e : EqOn (roll RP.banner (prolong f)) f (capTurn z).dom := by
      rintro ⟨t, x, θ⟩ hp
      simp [roll, prolong, show t ∈ dock from hp.1, Wind.sect, wind]
    have tag : RP.banner.Tag (RP.space dock) f :=
      ⟨fun t x hp θ i => by
        rw [← shift_angle]
        exact h.cycle i _ (sky hp.1 hp.2),
       fun t x hp θ i u hu => by
        rw [← shift_angle]
        exact h.allow _ (sky hp.1 hp.2) _ (mem_iUnion.mpr ⟨i, hu⟩)⟩
    have pay := h.filed
    rw [sheet] at pay
    exact ⟨tag.congr e, pay.congr e⟩

/-! ### Whole-day law -/

abbrev prim (f : Vec) : Vec :=
  fun p => intervalIntegral gate p.1 (fun t => f (t, p.2))

def Law (σ : Pitch) (q a b : Vec) (p : StressInverse.ST) :=
  G σ p *ᵥ a p + b p + B σ p *ᵥ prim a p = prim q p

structure Balance (σ : Pitch) (q a b : Vec) : Prop where
  law : ∀ p ∈ lodge.S, Law σ q a b p
  div : ∀ p ∈ lodge.S, cdiv univ (MovingDomain.freeze a p.1) p.2 = 0
  curl : ∀ p ∈ lodge.S, MovingDomain.labelCurl b p = 0

def Paused (f : Vec) := ∀ p ∈ lodge.S, p.1 ≤ gate → f p = 0

variable {σ : Pitch}

omit [FarApart] [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Base] [Accepted] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma Paused.prim {f} (h : Paused f) : Paused (prim f) := by
  intro p hp ht
  have h' : EqOn (fun t => f (t, p.2)) (fun _ => 0) (uIcc gate p.1) :=
    fun _ hs => h _ ⟨ready.ord.uIcc_subset (sub anchor) hp.1 hs, hp.2⟩
      ((uIcc_of_ge ht).subset hs).2
  rw [Day.prim, intervalIntegral_congr h', intervalIntegral_const, smul_zero]

omit [FarApart] [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Base] [Accepted] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma law_paused {q a b} (hq : Paused q) (ha : Paused a) (hb : Paused b)
    {p} (hp : p ∈ lodge.S) (ht : p.1 ≤ gate) :
    Law σ q a b p := by
  rw [Law, ha _ hp ht, hb _ hp ht, ha.prim _ hp ht, hq.prim _ hp ht]
  simp

abbrev point (σ : Pitch) (p : StressInverse.ST) : Pt KP := (p.1, p.2, RP.banner.theta p.2 + σ)

omit p [FarApart] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK]
  [Depth₁] [JoinedLayer.Page] [ReferenceMotion.Days] [Material.Farm] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [Signal] [Base] [Return.Baseline] [Playbill.FinalID]
  [CoupledStages.StageGeometry] [Accepted] [Hotel] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma roll_point {E : Type} (f : Reel KP E) (p) :
    roll RP.banner f (point σ p) = f σ p := congrFun (sect_roll ..) p

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page]
  [ReferenceMotion.Days] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
  [Base] [Return.Baseline] [Accepted] [Hotel] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma prolong_on (f) {p : StressInverse.ST} (ht : p.1 ∈ dock) :
    prolong f σ p = f (point σ p) := by rw [prolong, ite_eq_left ht]; rfl

omit [FarApart] [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
  [Base] [Return.Baseline] [Accepted] [Hotel] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma prim_on {f : Vec} {g : DockField} (e : ∀ p, p.1 ∈ dock → f p = g (point σ p))
    {p : StressInverse.ST} (ht : p.1 ∈ dock) :
    prim f p = wind.lift g (point σ p) :=
  intervalIntegral_congr fun s hs => e (s, p.2) (ord.uIcc_subset anchor ht hs)

section

variable {f : Film} {l a b : DockField} (h : wind.Carries z A (roll RP.banner f) l a b)
include h

omit [FarApart] [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
  [Base] [Return.Baseline] [Accepted] [Hotel] [Booking] [Playbill.Theatre] [RP.Ink] in
lemma law_on {p : StressInverse.ST} (ht : p.1 ∈ dock) (hx : p.2 ∈ lodge.W) :
    Law σ (f σ - prolong l σ) (prolong a σ) (prolong b σ) p := by
  have e p (hp : p.1 ∈ dock) : (f σ - prolong l σ) p = (roll RP.banner f - l) (point σ p) := by
    rw [Pi.sub_apply, Pi.sub_apply, prolong_on _ hp, roll_point]
  rw [Law, prolong_on _ ht, prolong_on _ ht, prim_on (fun _ => prolong_on a) ht, prim_on e ht,
    ← roll_point G p, ← roll_point B p]
  exact h.law (point σ p) (sky ht hx)

omit [FarApart] [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Base] [Accepted] [Booking] [Playbill.Theatre] in
lemma prolong_balance (hf : Paused (f σ)) :
    Balance σ (f σ - prolong l σ) (prolong a σ) (prolong b σ) where
  law p hp := by
    by_cases ht : p.1 ∈ dock
    · exact law_on h ht hp.2
    exact law_paused
      (fun _ hx hs => sub_eq_zero.mpr
        ((hf _ hx hs).trans ((prolong_docked h.low).quiet σ _ hx hs).symm))
      ((prolong_docked h.velocity).quiet σ)
      ((prolong_docked h.closed).quiet σ) hp (early_of hp.1 ht).le
  div p hp := by
    unfold MovingDomain.freeze prolong
    by_cases ht : p.1 ∈ dock <;> simp only [ht, ↓reduceIte]
    · exact h.div σ _ ht _ hp.2
    · exact cdiv_const ..
  curl p hp := by
    unfold MovingDomain.labelCurl MovingDomain.freeze prolong
    by_cases ht : p.1 ∈ dock <;> simp only [ht, ↓reduceIte]
    · exact h.curl σ _ ht _ hp.2
    · exact ccurl_const ..

end

variable [SplitTheory]
wvariable YardLaws Playbill.Premiered Playbill.Semiplay RP.Ruling

lemma split_day {Z} (hz : RP.low ≤ Z) {f} (hf : Docked Z f A) :
    ∃ l a b, Docked RP.low l (rate 364 * A) ∧ Docked Z a (rate 364 * A) ∧
      Docked Z b (rate 364 * A) ∧ ∀ σ, Balance σ (f σ - l σ) (a σ) (b σ) := by
  obtain ⟨z, rfl⟩ : ∃ z, Real.exp z = Z :=
    ⟨_, Real.exp_log ((Real.exp_pos _).trans_le hz)⟩
  obtain ⟨l, a, b, h⟩ := splits (Real.exp_le_exp.mp hz) hf.pays
  exact ⟨_, _, _, prolong_docked h.low, prolong_docked h.velocity,
    prolong_docked h.closed, fun σ => prolong_balance h (hf.quiet σ)⟩

end

/-! ### To physical velocity

The B term bills for feedback generated by the nominal
vorticity. Two expressions for B acting on vectors:

* swirl × (in labels), static for Euler
* negative one-form of the swirl drive from the velocity

Differentiate using the former, giving the impulse equation
for `G a + b` with the correct swirl drive (thanks to `B a`).
Hence the flow solves.
-/

open Filter

variable {σ : Pitch} {f q a b : Vec} {x : StressInverse.ST}

abbrev spin (σ) := MovingDomain.swirl (Y σ) (MovingDomain.dot (Y σ))

abbrev flow (σ : Pitch) (a : Vec) : Vec :=
  fun x => F σ x *ᵥ a x

section

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [ReferenceMotion.Days] [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Booking] [Playbill.Theatre]

lemma cross (hx : x ∈ lodge.S) (w : AsymptoticVector3) :
    spin σ x ⨯₃ w = B σ x *ᵥ w := by
  have h := (move σ).regAt hx
  rw [spin, MovingDomain.swirl_matrix h (h.cd _), cross_axial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

lemma drive (hx : x ∈ lodge.S) :
    B σ x *ᵥ a x = - MovingDomain.oneForm (Y σ) (MovingDomain.swirlDrive (Y σ) (flow σ a)) x := by
  have e : F' σ x = MovingDomain.strainY (Y σ) x * F σ x :=
    (MovingDomain.dot_frame ((move σ).regAt hx)).symm.trans ((move σ).dot_frame hx)
  rw [B, e, Matrix.transpose_mul, MovingDomain.oneForm, MovingDomain.swirlDrive_eq,
    Matrix.mulVec_sub, neg_sub, Matrix.sub_mulVec]
  simp only [flow, F, ← Matrix.mulVec_mulVec]

lemma reg_flow (ha : RegularOn a lodge.S) : RegularOn (flow σ a) lodge.S :=
  (move σ).reg_frame.mulVec ha

end

/-! #### Differentiate -/

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page]
  [ReferenceMotion.Days] [Booking] [Playbill.Theatre] in
lemma static (σ) (hx : x ∈ lodge.S) : HasRegularDerivAlongAt x (1, 0) (spin σ) 0 := by
  have g := move σ
  refine ⟨(g.reg_swirl g.reg_dot).regAt (g.nhds hx),
    ((Accepted.owner.run σ).euler.dot_swirl hx).trans ?_⟩
  exact (g.swirl_zero_iff (RegularAt.const 0) hx).mpr (MovingDomain.curlY_const _)

omit [FarApart] [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Base] [Accepted] [Booking] [Playbill.Theatre] in
lemma vary_prim (hf : RegularOn f lodge.S) (hx : x ∈ lodge.S) :
    HasRegularDerivAlongAt x (1, 0) (prim f) (f x) := by
  have ho := (move 0).isOpen
  have t : MovingDomain.TimeStar lodge.S gate := .prod ready.ord (sub anchor) _
  exact ⟨(hf.timePrimitive ho t).regAt (ho.mem_nhds hx), MovingDomain.dot_primitive ho t hf hx⟩

omit [FarApart] [Depth₁] [Booking] [Playbill.Theatre] in
lemma recoil_curl (h : Balance σ q a b) (ha : RegularOn a lodge.S) (hb : RegularOn b lodge.S)
    (hf : RegularOn f lodge.S)
      (he : EqOn q (MovingDomain.oneForm (Y σ) f) lodge.S) (hx : x ∈ lodge.S) :
    MovingDomain.curlY (Y σ) (MovingDomain.recoil (Y σ) (flow σ a)) x =
      MovingDomain.curlY (Y σ) f x := by
  have g := move σ
  let v := flow σ a
  have hv : RegularOn v lodge.S := reg_flow ha
  have hq := (g.reg_oneForm hf).congr he
  let m := MovingDomain.oneForm (Y σ) v
  have r := g.reg_oneForm hv
  -- Label momentum m + b. Same curl as m.
  have curl : EqOn (MovingDomain.swirl (Y σ) v)
    (MovingDomain.labelCurl (fun y => m y + b y)) lodge.S := by
    intro y hy
    rw [MovingDomain.labelCurl_add (r.regAt (g.nhds hy))
      (hb.regAt (g.nhds hy)), h.curl y hy, add_zero]
    rfl
  apply (g.dot_swirl_drive_iff hv (hf.regAt (g.nhds hx)) hx).mp
  rw [MovingDomain.dot, MovingDomain.dirDerivWithin_congr (curl.eventuallyEq_of_mem (g.nhds hx)),
    MovingDomain.dirDerivWithin_labelCurl ((r.add hb).regAt (g.nhds hx))]
  apply MovingDomain.labelCurl_congr
  -- Thus reduced to the evolution of m + b. Differentiate Balance.
  filter_upwards [g.nhds hx] with y hy
  have eq : (fun z => m z + b z) =ᶠ[nhds y] (fun z => prim q z - spin σ z ⨯₃ prim a z) := by
    filter_upwards [g.nhds hy] with z hz
    rw [show m z = G σ z *ᵥ a z from Matrix.mulVec_mulVec .., cross hz]
    exact eq_sub_of_add_eq (h.law _ hz)
  rw [MovingDomain.dirDerivWithin_congr eq,
    ((vary_prim hq hy).sub ((static σ hy).cross (vary_prim ha hy))).eqn,
    map_zero, LinearMap.zero_apply, zero_add, cross hy, drive hy, sub_neg_eq_add, he hy,
    add_comm]
  exact (Matrix.mulVec_add ..).symm

/-! #### Piola and compact velocity -/

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [ReferenceMotion.Days]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Booking] [Playbill.Theatre] in
lemma zero_div (h : Balance σ q a b) (ha : RegularOn a lodge.S)
    {t y} (hy : y ∈ MovingDomain.fibre lodge.S t) :
    MovingDomain.divAt (MovingDomain.freeze (Y σ) t) (MovingDomain.freeze (flow σ a) t) y = 0 := by
  have g := (move σ).place t
  rw [← g.div_pull (((reg_flow ha).freeze _).regAt (g.nhds hy)) hy]
  refine (cdiv_congr ?_).trans (h.div (t, y) hy)
  filter_upwards [g.nhds hy] with z hz
  change (F σ (t, z))⁻¹ *ᵥ F σ (t, z) *ᵥ a (t, z) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((move σ).det (t, z) hz).isUnit,
    Matrix.one_mulVec]

variable [NearlyInternal.ColKernelTheory] [HarmFrame]

omit [Depth₁] [Booking] [Playbill.Theatre] in
lemma physical (h : Balance σ q a b) (ha : RegularOn a lodge.S) (hb : RegularOn b lodge.S)
    (hi : MovingDomain.Inside lodge.S lodge.K (flow σ a))
    (hf : RegularOn f lodge.S) (he : EqOn q (MovingDomain.oneForm (Y σ) f) lodge.S) :
    MovingDomain.Delta lodge.S lodge.K (Y σ)
      (flow σ a) 0 f ∧ Repinning.emit (RP.fade (Y σ) (flow σ a)) = 0 := by
  have g := move σ
  have hv := reg_flow (σ := σ) ha
  have slice (t) := (g.place t).compact (ready.inlage.slice t) (ready.inlage.slice t)
    (hv.freeze t) (hi.slice t) (by
      rw [← MovingDomain.freeze_curlY]; exact (hi.curlY ready.outside).slice t)
    (fun _ => zero_div h ha)
  refine ⟨⟨.of_velocity g.op g.reg hv (fun t => (slice t).1), hf,
    fun _ => recoil_curl h ha hb hf he⟩,
    (Repinning.emit_congr ?_).trans Repinning.emit_zero⟩
  intro t _ y hy
  suffices MovingDomain.glow lodge.S (Y σ) (flow σ a) (t, y) = 0 by rw [RP.fade, this, smul_zero]; rfl
  change MovingDomain.freeze _ t y = 0
  rw [MovingDomain.freeze_glow, (slice t).2]
  apply MovingDomain.put_off
  rintro ⟨x, hx, rfl⟩
  exact (ready.safe σ (t, x) hx).not_watch hy

/-! ### High part -/

variable {Z : ℝ}

omit [Depth₁] [Booking] [NearlyInternal.ColKernelTheory] [HarmFrame] in
lemma Docked.reg {v : Film} {A} (h : Docked Z v A) (hz : H ≤ Z) (σ) :
    RegularOn (v σ) lodge.S :=
  ((Hotel.ready (le_max_left slim Z)).record.book.rules
    (raise (h.fresh hz) hz (le_max_right _ _))).reg σ

omit [FarApart] [Depth₁] [JoinedLayer.Page] [ReferenceMotion.Days]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Booking]
  [Playbill.Theatre] [NearlyInternal.ColKernelTheory] [HarmFrame] in
lemma Docked.begins {v : Film} {A} (h : Docked Z v A) (σ) :
    MovingDomain.Starts lodge.S (Y σ) (v σ) start 0 :=
  (Launch.zero ((move σ).place start)).congr (fun _ _ => rfl)
    (fun x hx => h.quiet _ (start, x) hx early.le) (fun _ _ => rfl)

abbrev push (a : Film) : Film := fun σ => flow σ (a σ)
abbrev label (g : Film) : Film := fun σ => MovingDomain.oneForm (Y σ) (g σ)
abbrev force (l : Film) : Film := fun σ => MovingDomain.worldForm (Y σ) (l σ)

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page]
  [ReferenceMotion.Days] [LaunchLabels.Address] [ReferenceMotion.Plate] [Base]
  [Accepted] [Booking] [Playbill.Theatre] [NearlyInternal.ColKernelTheory] [HarmFrame] in
lemma translate (g l : Film) (σ) :
    EqOn (label g σ - l σ) (MovingDomain.oneForm (Y σ) (g σ - force l σ)) lodge.S := by
  intro x hx
  rw [MovingDomain.oneForm, Pi.sub_apply, Pi.sub_apply, Matrix.mulVec_sub]
  exact congrArg (_ - ·) ((move σ).oneForm_worldForm hx (l σ)).symm

variable [Vertical.SplitTheory]
wvariable YardLaws RP.Ink Playbill.Premiered Playbill.Semiplay RP.Ruling

/-- Return the high component, and leave a low force. -/
theorem high (hz : slim ≤ Z) {g} (hg : Docked Z g balance) :
    ∃ v l, Piece Z v 0 (g - l) 0 ∧ Docked RP.low l lowCost ∧ bill v = 0 := by
  have lo := low_le.trans hz
  have h := H_low.trans lo
  have e := cheap_F (cheap_low.trans lo)
  obtain ⟨l, a, b, hl, ha, hb, solve⟩ := split_day lo (show Docked Z (label g) _
    from hg.mat e.transpose)

  -- Back to physical vectors. All fields still cheap.
  have low : Docked RP.low (force l) lowCost :=
    (hl.mat (cheap_inv cheap_low).transpose).mono (by tfast)
  have v : Docked Z (push a) 1 :=
    (ha.mat e).mono (by tfast)

  have sol (σ) := physical (solve σ) (ha.reg h σ) (hb.reg h σ) (v.inside σ)
    ((hg.reg h σ).sub (low.reg H_low σ)) (translate g l σ)
  refine ⟨push a, force l, ?_, low, (sol 0).2⟩
  exact {
    fresh := v.fresh h
    price := v.hourly h _
      (fun t _ => div_nonneg (Real.exp_pos _).le (pos t).le)
      (fun t ht => (one_le_div (pos t)).mpr ((depth ht).trans (by tfast)))
    delta σ := (sol σ).1
    begins := v.begins
  }

end High

/-! ## Combining pieces -/

variable [NearlyInternal.ColKernelTheory] [HarmFrame]

variable {Z : ℝ}

namespace Piece

variable {v v' h h' f f' : Film} {l l' : Bud}

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page]
  [ReferenceMotion.Days] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal] [Base]
  [Return.Baseline] [Accepted] [Hotel] [Booking] [Playbill.Theatre] [HarmFrame] in
/-- Superpose any pieces. -/
lemma add (a : Piece Z v h f l) (b : Piece Z v' h' f' l') :
    Piece Z (v + v') (h + h') (f + f') (l + l') where
  fresh := a.fresh.add b.fresh
  price σ t ht x hx w hw := (a.price σ t ht x hx w hw).add_same (b.price σ t ht x hx w hw)
  delta σ := (a.delta σ).add (b.delta σ)
  begins σ := (a.begins σ).add (b.begins σ)

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page]
  [ReferenceMotion.Days] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Base] [Accepted] [Hotel] [Booking] [Playbill.Theatre] in
lemma bill_add (a : Piece Z v h f l) (b : Piece Z v' h' f' l') :
    bill (v + v') = bill v + bill v' :=
  VorticityClearance.bill_add (a.delta 0).toCurrent (b.delta 0).toCurrent

end Piece

/-! ## Assemble -/

variable [Vertical.SplitTheory]
wvariable YardLaws ReferenceMotion.Plate.OnScreen Playbill.Semiplay Bought
wvariable RP.Ink Playbill.Premiered RP.Ruling

wvariable Exposures

omit [ReferenceMotion.Plate.OnScreen] in
lemma solve {f m q} (tap : Tap Z f m q) :
    ∃ v π x, Poured Z f m q v π x := by
  obtain ⟨u, g, hu, hg, pay⟩ := Picard.solve tap
  obtain ⟨v, l, hv, hl, free⟩ := high tap.tall hg
  let request : Pack := (q.r, bill u + q.bill)
  have fee : Fee RP.D request Tier.P.repin 1 1 :=
    ⟨tap.fee.r, by simpa using pay.add tap.fee.bill ready.dial⟩
  obtain ⟨w, π, x, hw, note, pin, fee', redeem⟩ := Bought.low tap.tall hl fee
  have uv := hu.add hv
  have total := uv.add hw
  rw [add_zero, add_zero, zero_add, add_assoc (f - g), sub_add_cancel, sub_add_cancel] at total
  refine ⟨_, π, x, ⟨total.fresh, total.price, note, ?_, pin, fee', ?_⟩⟩
  · exact fun σ => ⟨total.delta σ, total.begins σ⟩
  · change Redeems _ _ (bill (u + v + w) + q.bill)
    rw [uv.bill_add hw, hu.bill_add hv, free, add_zero, add_comm (bill u), add_assoc]
    exact redeem

end Day

public theorem spigot
    [NearlyInternal.ColKernelTheory] [HarmFrame] [Vertical.SplitTheory] :
    WStep (HarmonicTransfer.FarApart YardLaws GridOK Depth₁ ReferenceMotion.Days
      ReferenceMotion.Plate.OnScreen
      Playbill.Theatre Playbill.Premiered Playbill.Semiplay RP.Ink RP.Ruling Day.Bought
      Exposures Accepted Hotel Booking)
      (: Spigot) := by
  filter_upwards
  intros
  exact ⟨Day.solve⟩

end PressureFeedback.VorticityClearance.Spill

end

end OAI.MathematicalPhysics.NavierStokes
