module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Round
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SimultaneousObservation.Proof
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedback.Clamped


open OAI.Analysis.AsymptoticField.Entropy OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ClampProbe

open Analysis.AsymptoticField RegularStages Budget
open scoped FastCol DelayedFeedback.FastGL

/-! ## Signing and solved probe agreements -/

section
wvariable Width

private theorem closed_live_right (y : Rack.X) :
    IsClosed {x | Live x y} := by
  have hset : {x | Live x y} =
      {x : Rack.X | x.1 = y.1} ∩
        ({x | x.2.1 = y.2.1} ∩
          ({x | x.2.2.1 = y.2.2.1} ∩ {x | x.2.2.2.1 = y.2.2.2.1})) := by
    ext x
    exact ⟨fun h => ⟨h.k, h.j, h.bank, h.mic⟩,
      fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  rw [hset]
  refine (isClosed_eq continuous_fst continuous_const).inter
    ((isClosed_eq continuous_snd.fst continuous_const).inter
      ((isClosed_eq continuous_snd.snd.fst continuous_const).inter ?_))
  exact isClosed_eq continuous_snd.snd.snd.fst continuous_const

wvariable PaletteLaw

/-- Exact matching for solved probes. In the `s` trace use the invariant:
at each site we agree in live components with the `t` trace at that
site. A bounded initial sequence satisfying this invariant is the
`t` trace itself. -/
private theorem live (a : Shot space) (s t : ca.Sign)
    (cs : DelayedFeedback.Clamp glp (signed s).plant)
    (ct : DelayedFeedback.Clamp glp (signed t).plant) :
    Live ((signed s).strike a).2 ((signed t).strike a).2 := by
  have tr := ct.trace a.seqBd
  let z := (signed t).plant.resp a.v
  refine cs.invariant_at (cs.trace a.seqBd) (fun i => {x | Live x (z i)})
    (fun i => closed_live_right _) z tr.bd (fun _ => ⟨rfl, rfl, rfl, rfl⟩) ?_ a.i
  intro i l r hl hr
  change Live _ ((signed t).plant.resp a.v i)
  rw [tr.fix i]
  have L := (PaletteLaw.couple s t
    (r := (a.v (i - 1), l)) (r' := (_, z (i - 1))) rfl hl).live
  have R := (PaletteLaw.couple s t
    (r := (a.v (i + 1), r)) (r' := (_, z (i + 1))) rfl hr).live
  exact ⟨L.k, R.j, L.bank, L.mic⟩

end

/-- Access and live agreement on all signed references. -/
public theorem signed_shots :
    WStep (Running PanelLaw ProbeLaw PaletteLaw AssayBounds.Resilient) (: SignedShots) := by
  filter_upwards
  intros
  have platforms (s) : Platform (signed s) := by
    have h := PaletteLaw.painted s
    exact platform_of_ready h.good h.packet (AssayBounds.Resilient.here h.good h.green)
  exact ⟨platforms, fun s t a =>
    live a s t (platforms s).opened.clamp.some (platforms t).opened.clamp.some⟩

/-! ### Observation challenge -/

/-- The CA challenge: choose a signing that will work for the later trial. -/
public theorem choose_sign :
    WStep (RefLaw DeleteLaw SignedShots) (SignChoice : Won) := by
  filter_upwards
  intros
  have low : LowBits ca.d refSet := fitsBits_ca.low_pairs
    (SignedShots.platform _).opened.clamp.some (SignedShots.platform _).opened.clamp.some
  obtain ⟨s, h⟩ := SimultaneousObservation.observe RefLaw.regular low DeleteLaw.low
  let e : SignChoice := ⟨s⟩
  exact ⟨e, ⟨h⟩⟩

/-! ## Preliminaries on changing the setting -/

public theorem switch_small [Scale] [Params] [HarmonicTransfer.FarApart] :
    ‖(cpowN (-vp 936), ControllerOperation.fullStatic)‖ ≤ Real.exp (-0.5 * vp 936) := by
  rw [Prod.norm_def, norm_cpowN, norm_cpowN]
  trop []

section
wvariable Running
variable {q : Fixture} {f : Film}

/-- Producing a valid transcript suffices for the whole fixture;
moreover if the head is right, this *is* the tape. -/
public theorem taped (hf : Valid q.mode f) (r : RowVS.X)
    (hh : f.head = (q.head, chart (injectRow r))) :
    q.Good ∧ q.tape r = f := by
  have hq : q.Good := ⟨f, hf, congrArg Dot.val hh⟩
  exact ⟨hq, (hq.eq_tape hf hh).symm⟩

wvariable PanelLaw Width.Poly

/-- Refreshing coefficients without changing plant or panel. -/
public theorem retape {p : Fixture} (hp : p.Good)
    (update : Film → Film)
    (panel : q.panel = p.panel)
    (head : ∀ g, (update g).head = g.head)
    (give : ∀ g, (update g).give = g.give)
    (valid : ∀ r, Valid q.mode (update (p.tape r))) :
    q.Good ∧ (∀ r, q.tape r = update (p.tape r)) ∧
    (∀ a, q.frame a = update (p.frame a)) ∧ q.plant = p.plant ∧
    (supply q.mode).out q.panel = (supply p.mode).out p.panel := by
  have eq (r) : (update (p.tape r)).head = (q.head, chart (injectRow r)) := by
    rw [head, hp.head, Fixture.head, Fixture.head, panel]
  have hq := (taped (valid 0) 0 (eq 0)).1
  have replay (r) := (taped (valid r) r (eq r)).2
  have ep := hq.plant_eq hp fun r => by rw [replay, give]
  refine ⟨hq, replay, fun a => ?_, ep, ?_⟩
  · rw [Fixture.frame, Fixture.frame, replay, Fixture.strike, Fixture.strike, ep]
  · rw [hq.tape_out 0, hp.tape_out 0, replay, give]

end

/-! ### Vertical comparisons -/

section
wvariable PanelLaw Width.Poly HarmonicTransfer.FarApart
variable {p q : Fixture}

/-- Changing the panel only. Lipschitz derivative gives operator comparison. -/
private theorem dyn_near (hp : p.Good)
    (e : p.mode = q.mode)
    (d : ‖q.panel - p.panel‖ ≤ Real.exp (-0.5 * vp 936)) :
    ‖q.plant.dyn - p.plant.dyn‖ ≤ panelFee ^ 2 * Real.exp (-0.5 * vp 936) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r => ?_
  change ‖(supply q.mode).d _ (injectRow r) - (supply p.mode).d _ (injectRow r)‖ ≤ _
  rw [← e]
  have h := ((PanelLaw.regulated p.mode).slope_lip hp (d.trans (by trop []))).trans
    (mul_le_mul_of_nonneg_left d (sq_nonneg _))
  have hh := ContinuousLinearMap.le_of_opNorm_le _ h (injectRow r)
  rw [norm_injectRow] at hh
  exact hh

public theorem dyn_close (hp : p.Good)
    (e : p.mode = q.mode)
    (d : ‖q.panel - p.panel‖ ≤ Real.exp (-0.5 * vp 936)) :
    ‖q.plant.dyn - p.plant.dyn‖ ≤ (fee 933)⁻¹ :=
  (dyn_near hp e d).trans (by trop [])

wvariable Running

/-- With the square-root panel displacement, even solved rows compare.
Hence comparison of corresponding transcripts at every exposed tap. -/
private theorem glimpses (hp : p.Good) (hq : q.Good)
    (cp : DelayedFeedback.Clamp glp p.plant) (cq : DelayedFeedback.Clamp glp q.plant)
    (e : p.mode = q.mode)
    (d : ‖q.panel - p.panel‖ ≤ Real.exp (-0.5 * vp 936))
    (a : Shot space) :
    Glimpse q.mode (q.frame a) (p.frame a) := by
  have dd := d.trans (show _ ≤ panelFee⁻¹ by trop [])
  have n : ‖p.strike a‖ ≤ Real.exp glp.B := a.spur_norm cp
  have err : ‖q.strike a - p.strike a‖ ≤
      Real.exp (10 * glp.B) * (panelFee ^ 2 * Real.exp (-0.5 * vp 936)) :=
    (a.spur_sub cq cp).trans (mul_le_mul_of_nonneg_left (dyn_near hp e d) (Real.exp_pos _).le)
  intro A t ht
  have ht' : Offered p.mode A t := by rwa [e]
  rw [Fixture.frame, Fixture.frame, Fixture.tape, Fixture.tape,
    ← (hq.hit ht _).run, ← (hp.hit ht' _).run, ← e]
  refine ((PanelLaw.tap ht').run_lip hp dd).trans ?_
  rw [← map_sub, norm_injectRow, norm_injectRow]
  trop [d, err, n]

end

/-! ## Turning on visibility

### Residual contraction -/

section

variable [Scale] {A B : VS} {f : A ⇝ B} {L : ℝ} (hf : f.Reg L)
include hf

private theorem two_point {p x y} (hp : f.Ok p)
    {R : ℝ} (hR : R ≤ L⁻¹)
    (hx : ‖x - p‖ ≤ R) (hy : ‖y - p‖ ≤ R) :
    ‖f.out x - f.out y - f.d p (x - y)‖ ≤ L ^ 2 * R * ‖x - y‖ := by
  have d := um_trans' hx hy
  have h := hy.trans hR
  refine um_via (f.d y (x - y)) ?_ ?_
  · exact (hf.taylor_d (hf.safe hp h) (d.trans hR)).trans (by trop [d, hf.one])
  exact ContinuousLinearMap.le_of_opNorm_le _
    ((hf.slope_lip hp h).trans (by trop [hy, hf.one])) _

/-- A regular supply map `f`, Lipschitz parametrization `g` of trials,
and starting residual ≤ `τ` against a baseline target `b`.
Return a trial with actual residual (after the linear correction)
equal to the parameter. -/
private theorem residual {K τ : ℝ}
    (k : 1 ≤ K) (small : L ^ 3 * K ^ 2 * τ < 1)
    {p b} (hp : f.Ok p) (err : ‖f.out p - b‖ ≤ τ)
    (g : B.X → A.X) (init : ‖g 0 - p‖ ≤ τ)
    (lip : ∀ r s, ‖g r - g s‖ ≤ K * ‖r - s‖) :
    ∃ r, ‖r‖ ≤ L * τ ∧ f.Ok (g r) ∧
      (f.out (g r) - b) - f.d p (g r - g 0) = r := by
  let F (r) := (f.out (g r) - b) - f.d p (g r - g 0)
  have pos := (norm_nonneg _).trans err
  -- `R`: radius covering the relevant trials.
  let R := K * (L * τ)
  have t : τ ≤ R := by trop [k, hf.one, pos]
  have m : R ≤ L⁻¹ := by trop [small, k, hf.one, pos]
  have near {r} (hr : ‖r‖ ≤ L * τ) : ‖g r - p‖ ≤ R := by
    have h := lip r 0
    rw [sub_zero] at h
    exact um_trans (h.trans (by trop [hr, k])) (init.trans t)
  have hz : ‖F 0‖ ≤ L * τ := by
    unfold F
    rw [sub_self, map_zero, sub_zero]
    exact um_trans ((hf.lip hp (init.trans (t.trans m))).trans (by trop [init, hf.one]))
      (err.trans (by trop [hf.one, pos]))
  let s := {r : B.X | ‖r‖ ≤ L * τ}
  have hm : IsComplete s := (isClosed_le continuous_norm continuous_const).isComplete
  have h0 : 0 ∈ s := (norm_zero.trans_le (norm_nonneg _)).trans hz
  have ct : ∀ r ∈ s, ∀ t ∈ s, ‖F r - F t‖ ≤ L ^ 3 * K ^ 2 * τ * ‖r - t‖ := by
    intro r hr t ht
    unfold F
    rw [sub_sub_sub_comm, sub_sub_sub_cancel_right, ← map_sub, sub_sub_sub_cancel_right]
    refine (two_point hf hp m (near hr) (near ht)).trans ?_
    trop [lip r t, pos, k, hf.one]
  have maps : Set.MapsTo F s s := by
    intro r hr
    have d := ct r hr 0 h0
    rw [sub_zero] at d
    exact um_pass (d.trans ((mul_le_of_le_one_left (norm_nonneg _) small.le).trans hr)) hz
  obtain ⟨r, hr, h, -⟩ := exists_fix_norm hm h0 maps small ct
  exact ⟨r, hr, hf.safe hp ((near hr).trans m), h⟩

end

/-! ### Free-control correction -/

section
wvariable Width

private abbrev pulse : 𝓡 := cpowN (-vp 936)

/-- Panel with visibility on, zero static power, zero clamp,
control `u` and ports `z`. -/
private def free (u : Act.X) (z : Rack.X) : Panel.X :=
  ((pulse, 0), (0, u), z)

private theorem free_sub (u u' : Act.X) (z z' : Rack.X) :
    free u z - free u' z' = injectRow ((0, u - u'), z - z') :=
  Prod.ext (sub_self _) (Prod.ext (Prod.ext (sub_self _) rfl) rfl)

/-- Budget for both the displacement in ports and the new control. -/
private abbrev correctionRadius := Real.exp (10 * glp.B) * (panelFee * Real.exp (-vp 936))

wvariable PanelLaw Width.Poly Palette District Epoch Target

/-- Correct using the stationary linear right inverse. A parameter
`r` specifies a control and displacement in ports. By linear design
the displacement is the predicted answer plus `r`. Thus for the
parameter found by `residual` the answer is exact. -/
private theorem correct {p : Fixture} {s} (hp : Painted s p)
    (c : DelayedFeedback.Clamp glp p.plant) :
    ∃ u z, max ‖u‖ ‖z - p.panel.2.2‖ ≤ correctionRadius ∧
      (supply p.mode).Ok (free u z) ∧
      (supply p.mode).out (free u z) = z ∧ pull z = 0 := by
  let b := p.panel.2.2
  obtain ⟨A, size, ha⟩ := c.stationary
  let g (r : Rack.X) := free (A r).1 (b + (show Rack.X from (A r).2))
  have g0 : g 0 = free 0 b := by
    simp only [g, map_zero, Prod.fst_zero, Prod.snd_zero, add_zero]
  have init : ‖g 0 - p.panel‖ ≤ Real.exp (-vp 936) := by
    rw [g0, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hp.switch, sub_zero]
    have h : (free 0 b).2 = p.panel.2 := Prod.ext hp.levers.symm rfl
    rw [h, sub_self, norm_zero]
    have z := (Real.exp_pos (-vp 936)).le
    exact max_le (max_le (norm_cpowN _).le (norm_zero.trans_le z)) z
  have lip (x y) : ‖g x - g y‖ ≤ Real.exp (10 * glp.B) * ‖x - y‖ := by
    refine le_trans ?_ (A.le_of_opNorm_le size (x - y))
    unfold g
    rw [free_sub, add_sub_add_left_eq_sub, norm_injectRow, Prod.norm_def, Prod.norm_def,
      norm_zero, max_eq_right (norm_nonneg _), map_sub]
    exact le_rfl
  obtain ⟨r, hr, ok, e⟩ := residual (PanelLaw.regulated p.mode)
    (by trop []) (by trop []) hp.good hp.residual g init lip
  refine ⟨(A r).1, b + (show Rack.X from (A r).2), ?_, ok, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (A.le_of_opNorm_le size _).trans
      (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le)
  · -- Identify the predicted supply with the linear term in `e`.
    rw [g0] at e
    unfold g at e
    rw [free_sub, sub_zero, add_sub_cancel_left] at e
    exact sub_eq_iff_eq_add'.mp (sub_left_inj.mp (e.trans (ha r).2.symm))
  · have hb : pull b = 0 := by
      change Tests.extract (p.panel.2.2.1 0) = _
      rw [hp.k, Pi.zero_apply, map_zero]
    rw [map_add, hb, zero_add]
    exact (ha r).1

end

/-! ### Trade and freeze -/

section

wvariable Running Palette District Epoch Target
variable {p : Fixture} {s} (hp : Painted s p)
include hp
wvariable ControllerOperation.Moves

/-- Trading for static power. With ports unchanged, supply still holds;
small displacement against the painted point; now an exact station. -/
private theorem light [PanelLaw] (c : DelayedFeedback.Clamp glp p.plant) :
    ∃ (q : Fixture) (w : ControllerOperation.Ticket), q.mode = w.set p.mode ∧
      w.tone = (Palette.inks s).tone ∧ w.ink = (Palette.inks s).ink ∧
      ‖q.panel - p.panel‖ ≤ Real.exp (-0.5 * vp 936) ∧ Stationary q := by
  obtain ⟨u, z, h, ok, supply_out, pull_zero⟩ := correct hp c
  obtain ⟨hu, hz⟩ := max_le_iff.mp h
  let freeSlot : Fixture := ⟨p.mode, free u z⟩
  have good : freeSlot.Good := ok
  let f := freeSlot.tape 0
  have hh : f.head = Dot.rest freeSlot.head := by
    unfold f
    rw [good.head, map_zero, map_zero]
    rfl
  have hf : Valid p.mode f := good.valid 0
  obtain ⟨w, tone, ink, play⟩ := ControllerOperation.Moves.trade hf hp.knobs
    (by rw [hh]; rfl)
    (by rw [Film.power, hh]; rfl)
    (by rw [Film.u, hh, norm_cpowN]; exact hu.trans_lt (by trop []))
  let q : Fixture := ⟨w.set p.mode, (pulse, ControllerOperation.fullStatic), 0, z⟩
  have head : (w.bargain f).head = (q.head, chart (injectRow 0)) := by
    change ⦗⦗f.head.l.l, Dot.rest ControllerOperation.fullStatic⦘, ⦗f.head.r.l.l, 0⦘, f.head.r.r⦘ = _
    rw [hh, map_zero, map_zero]
    rfl
  obtain ⟨qgood, tape⟩ := taped play 0 head
  have small := hz.trans (show correctionRadius ≤ Real.exp (-0.5 * vp 936) by trop [])
  refine ⟨q, w, rfl, tone, ink, ?_, qgood, rfl, rfl, pull_zero, ?_, ?_⟩
  · change max ‖_ - p.panel.1‖ (max ‖0 - p.panel.2.1‖ ‖z - _‖) ≤ _
    rw [hp.switch, hp.levers, sub_zero, sub_zero, norm_zero]
    exact max_le switch_small (max_le (Real.exp_pos _).le small)
  · rw [qgood.tape_out 0, tape]
    exact (good.tape_out 0).symm.trans supply_out
  · change max ‖z.1 - p.panel.2.2.1‖ (max ‖z.2.1 - p.panel.2.2.2.1‖ _) ≤ _ at small
    rw [hp.k, hp.j, sub_zero, sub_zero] at small
    exact (max_le_max le_rfl (le_max_left ..)).trans small

end

/-- From the signed slot kick to the visible station. -/
public theorem perturb :
    WStep (Running PanelLaw ProbeLaw AssayBounds.Resilient PaletteLaw SignedShots SignChoice
      ControllerOperation.Moves) (Visible : VisibleLaw) := by
  filter_upwards
  intros
  have hp := PaletteLaw.painted chosenSign
  let signedClamp := (SignedShots.platform chosenSign).opened.clamp.some
  obtain ⟨q, w, mode, tone, ink, d, station⟩ := light hp signedClamp

  -- Return the new trim ticket to the painted point.
  let p : Fixture := ⟨w.set chosenRef.mode, chosenRef.panel⟩
  have valid (r) : Valid p.mode (w.refresh (chosenRef.tape r)) := by
    apply ControllerOperation.Moves.freeze (hp.good.valid r) hp.knobs tone ink
    rw [Film.power, hp.good.head, Fixture.head, chart_apply, hp.switch]
    rfl
  obtain ⟨pgood, _, frame, eq, _⟩ :=
    retape (q := p) hp.good w.refresh rfl (fun _ => rfl) (fun _ => rfl) valid

  -- Vertical comparison from this frozen fixture to the visible one.
  have ready : Ball.Ready AssayBounds.purse q.plant := by
    refine AssayBounds.Resilient.near hp.good hp.green station.good ?_
    rw [← eq]
    exact dyn_close pgood mode.symm d
  have pf := platform_of_ready station.good station.packetTie ready

  let v : Visible := ⟨q, w⟩
  refine ⟨v, station, pf, mode, fun a => ?_⟩
  change Glimpse q.mode (q.frame a) (w.refresh _)
  rw [← frame]
  let cp : DelayedFeedback.Clamp glp p.plant := by rw [eq]; exact signedClamp
  intro A t ht
  exact glimpses pgood station.good cp pf.opened.clamp.some mode.symm d a ht

end StableCascade.ClampProbe

end

end OAI.MathematicalPhysics.NavierStokes
