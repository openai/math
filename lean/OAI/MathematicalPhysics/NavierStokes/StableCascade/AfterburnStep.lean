module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Afterburn
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Realizes
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.R.Tape
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientVelocitySpaces
import OAI.Analysis.PotentialTheory.BiotSavart.Periodic
import OAI.Analysis.Fourier.RectangularTorus.Integral
import OAI.Analysis.VectorCalculus.Dipole
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates

/-!
# Resuming after writing

Deploy the activation machine over whole sequences. We supply
its Recovery inputs:

* permission for the **actual** wake/cavity pair at the level
  of represented quantities (by stability of the qualified model run),
* the clearance-eligible mist, accounting for literal drives,
* the slip to erase the handoff interface, down to literal charge.
  For this use both halves of the writing guarantee: that
  the actual writing whirl ends extremely close to a mesh
  restart, and that it is also protected in the tail.

Leads to a deployed chamber solution on each session together
with comparison at the proxy output. Paper IV,
§§GM, GV, GP.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Afterburn

open Analysis.AsymptoticField Set Mesh PhysicalCascade Main Activation Cage
open ClimateLine (env sky)
open scoped FastVector FastCol ContDiff

open AmbientField Climate

private lemma atPeriod {f : Flow} {L A : ℝ} {k : ℕ} (hL : 0 < L)
    (hf : SpatiallyPeriodic ∞ L f) (ha : bcNorm k f ≤ A) :
    JetBoundOn k 1 1 f univ A :=
  ((hf.of_le (by per_order)).bc hL).bound.weaken ha

section
variable [Scale] [p : Params] [Separated p]
variable [SlotSession] [ClimateLine] [Almanac] [Valve] [Calendar] [Command]
  [Width] [Overture] [AmbientField.Climate] [Downbeat] [Intake] [PoseLine]

private lemma clearance {i : ℕ} [Tropical.Funded i] (v : Valve.Good i)
    (k : Contract i) (w : Weather i) (s : Session i) :
    R.Mist i (high 954.5 i • mist s) := by
  let m := high 954.5 i • e s
  refine ⟨⟨m.cxr.mono (subset_univ _), fun t _ => funext (m t).div⟩,
    fun t _ => (m t).jetOn.weaken ((m.norm_apply_le t).trans ?_), ?_⟩
  · rw [norm_smul]
    bank [w.mist s]
  · intro t ht y hy hd
    rw [Pi.smul_apply, curl_op.const_smul_pi, Pi.smul_apply, norm_smul]
    have near := hy.trans_lt (show _ < AmbientField.P i / 2 by bank [])
    have eq : curl (mist s t) y = curl (Valve.main s t) y :=
      curl_op.congr ((continuousAt_id.norm.eventually_lt continuousAt_const near).mono
        (fun _ hx => k.mist_core s t hx))
    rw [eq]
    bank [v.core s ht.1 (le_trans (by norm_num) hd)]

variable [Screens] [Lilt.Pilot] [Midpoint] [Cloud]

variable [KernelTheory] [Valve.Paid] [Forecast] [Licensed]
  [Burner.Charged] [Lilt.Guarded] [Lilt.Latent]

private lemma resumes : Ev i, ∀ s : Session i, |(env s).2.1 - 1| ≤ 0.5 →
    Restarted s := by
  filter_upwards [eventually_funded, holds_le_scalePower
    (p.S_pos 67) bsPerC, Valve.Paid.good, Forecast.good,
    Licensed.covers, Burner.Charged.good, Lilt.Guarded.garrison, Lilt.Latent.quiet] with
    i _ hk v w k b guard quiet
  intro s he
  have prior := guard (sky s) ((w.sky_norm s).trans (by bank []))
    (by rwa [k.sky, ← k.viscosity]) (by rwa [k.sky, ← k.viscosity]) _ (b.call s)
  have stop : 0.18 ∈ Lilt.times := ⟨by norm_num [Lilt.start], le_rfl⟩

  -- Jump by the periodized control charge. It is tiny even in the high norm.
  let c := Valve.charge s
  have pos : 0 < AmbientField.P i := scalePower_pos ..
  have rad : 1.42 * dRad i < AmbientField.P i / 2 := by bank []
  let field := Pkt.boundField pos rad c
  have spot : EqOn (jump s) c (R.region i) := by
    have gap : AmbientField.P i / 2 < AmbientField.P i - 1.42 * dRad i := by linarith only [rad]
    exact fun _ hx => periodize_of_coord pos c.support_subset fun j => (hx j).trans_lt gap
  have j : JetBoundOn m 1 1 (jump s) univ (Real.exp (-cash 166 i)) :=
    field.jetOn.weaken ((Pkt.bound_norm pos rad c).trans
      ((v.charge_le s).trans (Real.exp_le_exp.mpr (neg_le_neg (by bank [])))))

  refine ⟨⟨?_, ?_⟩, clearance v k w s, prior, ?_, spot⟩
  · -- Global restart: realize even this jump by a tiny carrier.
    let g := bsPer (AmbientField.P i) (jump s)
    have zero : perAvg (AmbientField.P i) (jump s) = 0 := by
      have hc := Pkt.compact_packet c
      rw [perAvg, jump, integral_perBox_periodize pos
        (c.contDiff.continuous.integrable_of_hasCompactSupport hc),
        integral_eq_zero_of_coordDivergence
          (c.contDiff.of_le (by decide)) hc c.divg_eq_zero, smul_zero]
    have reg : SpatiallyPeriodic ∞ (AmbientField.P i) g :=
      ⟨contDiff_bsPer pos field.smooth, bsPer_isPer field.per pos⟩
    have curl_g : curl g = jump s :=
      curl_bsPer_solenoidal pos (field.smooth.of_le (by decide)) field.per (funext field.div) zero
    have cheap := (jetNorm_bsPer pos j field.per).order (show memoryOrder ≤ m by decide)
    let M := Burner.wake s
    obtain ⟨r, hr, hreg, hcost⟩ := (b.call s).restart
    refine ⟨r + g, hreg.add reg,
      ((atPeriod pos hreg hcost).add cheap).weaken (by bank [bsPerC_pos, hk]), ?_⟩
    -- Carrier identity: mesh contributions cancel leaving the desired slip.
    have dr := hreg.smooth.differentiable (by simp)
    have dg := reg.smooth.differentiable (by simp)
    unfold slip
    change Burner.whirl s 0.18 = _ at hr
    rw [hr, ← curl_g]
    have first : curl (⇑M + r) = curl M + curl r :=
      funext fun x => curl_op.add (M.differentiable x) (dr x)
    change _ = curl (⇑M + r) + curl g - curl M
    rw [first, add_assoc, add_sub_cancel_left]
    exact funext fun x => curl_op.add (dr x) (dg x)
  · -- Much sharper than restart on the tail.
    intro x hx hd
    have hd' := hd.trans (show (0.41 : ℝ) ≤ 0.42 by norm_num)
    have hz : c x = 0 := by
      by_contra hn
      exact (show ¬(0.55 : ℝ) ≤ 0.41 by norm_num) ((v.spot s hn).trans hd)
    rw [slip, Pi.sub_apply, Pi.add_apply, spot hx, hz, quiet _ x hx hd', add_zero, sub_zero]
    exact (prior _ stop x hx hd').trans (by bank [])
  · -- High-order restart from actual whirl, not mesh.
    rw [handoff]
    have z := atPeriod pos ((b.call s).reg.slice _ stop) ((b.call s).pace _ stop)
    exact ((z.add j).sup_le univ_nonempty).trans (by bank [])

end

open Budget

wvariable HarmonicTransfer.FarApart ControllerOperation.Rider Vouched Mesh.Funded ClimateLine.Fare
  Pace Passport Charter Recovery Valve.Paid
  Forecast Licensed
  Lighthouse.Fuel Lilt.Paid Burner.Charged Lilt.Guarded Lilt.Latent

@[implicit_reducible] def beam : Lighthouse where
  proxy s := Burner.proxy s + R.tape _ (Afterburn.fire s)

/-- Deployed path and proxy bill. The comparison pays at the schedule rate
despite two errors: the actual pair is not the model input at that port,
and we have to compare tapes for the literal execution with slip and mist. -/
theorem comparison [KernelTheory] (s : Test) :
    (Ev i, Path (s i)) ∧ Approximates CapsuleExposure.Fax (pay .main s * fee 930)
      (fun i => beam.proxy (s i)) (model s).film.main.val := by
  let u := pay .main s
  have lo : (fee 954)⁻¹ ≤ u := Mesh.Funded.lower ..
  have hi : u ≤ (fee 951.6)⁻¹ := Mesh.Funded.upper ..
  let target : FeedIn.X := ((model s).mainOut.2, (model s).film.air.r.val)
  have modelOk := (ControllerOperation.Rider.response (Vouched.small s)).valid

  -- permission at actual inlet
  obtain ⟨b, brep, bill⟩ := (Burner.commit s).2
  obtain ⟨a, arep, charge⟩ := ClimateLine.Fare.env s
  let x : FeedIn.X := (b.2, a)
  have rep : Represents (fun i => inlet (s i)) x := brep.snd.prod arep
  have close : ‖x - target‖ ≤ u * fee 929.6 :=
    max_le ((norm_snd_le _).trans bill) (charge.trans (by trop [lo]))
  have safe := close.trans (show _ ≤ (fee 929.3)⁻¹ by trop [lo, hi])
  have ok := Pace.reg.safe modelOk.burn.ok safe
  have lip : ‖Engine.run.out x - Engine.run.out target‖ ≤ fee 929.3 * ‖x - target‖ :=
    Pace.reg.lip modelOk.burn.ok safe
  obtain ⟨_, _, pass⟩ := (Passport.gate x).mp ok
  have visc : Ev i, ‖(env (s i)).2.1 - 1‖ < vpow (-0.001) i :=
    (arep.snd.fst.sub Represents.one).eventually_lt (pass.climate.viscosity.trans_lt (by trop []))

  -- charged resumption
  have viscosity : Ev i, |(env (s i)).2.1 - 1| ≤ 0.5 := by
    filter_upwards [eventually_funded, visc] with i _ hv
    exact hv.le.trans (by bank [])
  have resume := (viscosity.and resumes).mono fun i h => h.2 (s i) h.1
  obtain ⟨plays, y, yrep, cost⟩ := Recovery.works ok rep
    (resume.mono fun _ h => h.slip_ok) (resume.mono fun _ h => h.mist_ok)
  constructor
  · filter_upwards [resume, plays, Charter.book pass rep] with i r h c
    exact ⟨r, h.1, h.2, c⟩

  -- outputting the total proxy: add the bill for writing
  refine ⟨b.1 + y, brep.fst.add yrep, ?_⟩
  have target_eq : (model s).mainOut.1 + Engine.run.out target = (model s).film.main.val :=
    (congrArg (_ + ·) modelOk.burn.val).trans modelOk.main.val
  rw [← target_eq, add_sub_add_comm]
  rw [← sub_add_sub_cancel y (Engine.run.out x) _]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    (((norm_fst_le _).trans bill).trans (by trop [lo])) ?_)
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (cost.trans (by trop [lo]))
    (lip.trans (by trop [lo, close])))

end StableCascade.Afterburn

/-!
## Chamber playback receipts

Repackage the deployed solution as a paid body segment,
preserving proxy and knot disclosures. Use PDE
uniqueness: paths match along a common past, even when
authorized separately. For the jump at
activation, track maturity at the repeated time.

See Paper IV §§GM, GV.
-/

namespace StableCascade
open Analysis.AsymptoticField Mesh PhysicalCascade Main Activation Set PressureFeedback
open ChamberPackets Cage
open scoped FastVector ContDiff

namespace Afterburn
open ClimateLine (env)

section

variable [Scale] [p : Params] {i : ℕ}

variable [SlotSession] [AmbientField.Climate] [ClimateLine] [Downbeat] [Cloud]

private lemma speed (s : Session i) : (weather s).σ = R.speed (env s) :=
  add_zero _

private lemma visc (s : Session i) t :
    (weather s).ν t = vpow (-2) i * (R.speed (env s) t * (env s).2.1) :=
  add_zero _

private lemma ambient (s : Session i) : EqOn (weather s).H
    (AmbientField.Climate.fire s) (R.window i) := by
  intro t ht
  change (if t < lastTime i then R.read _ t else _) + _ = _
  rw [ite_eq_left ht.2]
  rfl

variable [Valve] [Width] [Screens] [Lilt.Pilot] [Midpoint]

private abbrev flight : Afterburn where
  span {i} s := ⟨(weather s).ν, (weather s).σ, (weather s).H, fire s,
    Chamber.vel (AmbientField.P i) (weather s) (fire s)⟩

variable [Calendar] [Command] [Almanac] [Tests.Cuts] [Castle]

open Calendar

private lemma agreement [Overture] [PoseLine] [Chamber.SpeedTheory] {s u : Session i} {a j}
    (v : Valve.Good i) (w : AmbientField.Climate.Weather i) (b : Burner.Given i)
    (f : Path s) (g : Path u) (p : Past s u a j) (m : Mature i a j) :
    EqOn (fire s) (fire u) (Icc 0.18 (time i a j)) := by
  intro t ht
  have early := ht.1.trans ht.2
  have late : time i a j < lastTime i := time_lt_last ..
  have viscosity := (w.past p (le_trans (by norm_num) early)).2
  let I := Ico (0.18 : ℝ) (time i a j)
  have rate : EqOn (R.speed (env s)) (R.speed (env u)) I := by
    intro τ hτ
    unfold R.speed R.rate
    rw [(w.early p τ hτ.2).2.2.2.1]
  have speed' : EqOn (weather s).σ (weather u).σ I := by rwa [speed, speed]
  have vis : EqOn (weather s).ν (weather u).ν I := by
    intro τ hτ
    rw [visc, visc, rate hτ, viscosity]
  have air : EqOn (weather s).H (weather u).H I := by
    intro τ hτ
    have r : τ ∈ R.window i := ⟨hτ.1, hτ.2.trans late⟩
    obtain ⟨_, _, wall, _, mist⟩ := w.early p τ hτ.2
    rw [ambient s r, ambient u r, AmbientField.Climate.fire, AmbientField.Climate.fire, mist]
    congr 1
    simp only [wallAt, Prod.mk.injEq] at wall
    rw [AmbientField.atWall, AmbientField.atWall, wall.1, wall.2]
  have hI : Icc 0.18 (time i a j) ⊆ R.life i := Icc_subset_Icc le_rfl late.le
  have fs := f.sustained.sol.mono hI
  have gs := g.sustained.sol.mono hI
  refine fs.unique ⟨fs.pos, fs.reg, fs.visc, gs.cx,
    gs.eqn.congr_Ico vis (inducedSpeed_congr _ speed' air (eqOn_refl ..))
      (eqOn_refl ..) (eqOn_refl ..)⟩ early ?_ ht
  rw [handoff, handoff, jump, jump, v.charge_past p m,
    b.past p _ ⟨by norm_num [Lilt.start], le_rfl⟩ early]

variable [ReelClock] [KernelTheory]

/-- Close out page and rest onto one paid post-writing segment, absorbing
the handoff costs. Its span rates, ambient law and proxy are charged
according to the session. -/
private theorem receipt [Separated p] [Tropical.Funded i]
    {s : Session i} (h : Path s) (w : AmbientField.Climate.Weather i)
    (k : R.Fits i) (sync : ReelClock.a = Downbeat.stop) :
    letI := beam
    letI := flight
    Ticket s := by
  let := beam
  let := flight
  have charge : R.cap i ≤ high 947.6 i := by bank []
  have inside x (hx : ‖x‖ ≤ CavityDisplay.cut i) : x ∈ R.region i :=
    fun j => (PiLp.norm_apply_le x j).trans (hx.trans (by bank []))
  have tape : proxy s = R.tape i (fire s) := add_sub_cancel_left _ _
  have S := h.sustained.sol
  have F := h.sustained.fee
  have lit : (span s).Lit i (R.life i) := {
    visc := S.reg.nu.cont
    visc_mem := by
      have eq : scalePower Expo.visc i ^ (-3 : ℝ) = vpow (-3) i :=
        (Real.rpow_mul (Scale.pos i).le _ _).symm
      rw [eq]
      exact F.visc
    rate := S.reg.speed.cont
    rate_le := by
      intro t ht
      obtain ⟨lo, hi⟩ := F.speed _ ht
      exact abs_le.mpr ⟨le_trans (by norm_num) lo, hi⟩
    drift := S.reg.ambient
    drift_le := by
      intro t ht x
      exact (((S.reg.ambient.slice _ ht).of_le (by decide)).norm_le S.pos x).trans
        ((F.ambient _ ht).trans (by bank []))
    wind _ _ := rfl
    whirl := S.cx
    cheap _ ht x := (F.sup _ ht x).trans (by bank [])
    sol := h.sustained.div
    pde := S.eqn
  }
  exact {
    fee := by
      rw [tape]
      exact ⟨⟨lit, h.cost, fun _ ht => (h.sustained.bill _ ht).trans charge⟩,
        fun _ => k.tape_on S.cx, fun _ => k.tape_off S.cx⟩
    climate := ambient s
    speed := speed s
    visc := by
      rw [show (span s).σ = _ from speed s]
      exact visc s
    dawn := by
      intro b t ht
      have zero : mist s t = 0 := by rw [mist, (w.hot s b).2.2]; rfl
      change bcNorm _ ((R.load _).H t + mist s t) ≤ _
      rw [zero, add_zero]
      exact (h.dawn _ ht).trans charge
    charge := by
      intro x hx
      change fire s 0.18 x - _ = _
      rw [handoff, Pi.add_apply, add_sub_cancel_left, h.spot (inside x hx)]
    prior_tail t ht x hx hd :=
      (h.prior t ht x hx (hd.trans (by norm_num))).trans (by bank [])
    tail t ht x hx hd :=
      (h.sustained.tail t ht x hx (hd.trans (by norm_num))).trans (by bank [])
    early := by
      rw [sync]
      exact fun t ht x => (F.page t ht x).trans (by bank [])
    late := by
      rw [sync]
      exact fun t ht x hx => (h.sustained.flying t ht x (inside x hx)).trans (by bank [])
  }

end

section
variable [Scale] [Params] {i : ℕ}
open Calendar

private lemma mature [Calendar] {a j} (h : 0.18 < time i a j) : Mature i a j := by
  cases a with
  | succ _ => exact .inl (Nat.zero_lt_succ _)
  | zero =>
    rw [← time_assign i] at h
    exact .inr ((time_mono i 0).reflect_lt h)

variable [SlotSession] [Calendar] [Command] [Width] [Screens] [Lilt.Pilot] [Overture]
  [ClimateLine] [Midpoint] [Downbeat] [Valve] [AmbientField.Climate] [Almanac] [Castle]
  [ReelClock] [Lighthouse] [Afterburn]

private lemma signals (g : Given i) (b : Burner.Given i) : Lighthouse.Given i := by
  constructor
  intro s u a j p t _ ht
  rw [tape s, tape u, SmTime.add_apply, SmTime.add_apply, b.prefix_proxy p t ht.le]
  congr 1
  have fs := (g.ticket s).fee
  have fu := (g.ticket u).fee
  by_cases w : t ∈ R.window i
  · apply DFunLike.coe_injective
    have eq := g.past p (mature (w.1.trans_lt ht)) (show t ∈ _ from ⟨w.1, ht.le⟩)
    rw [fs.on t w, fu.on t w, CavityDisplay.Span.proxy, CavityDisplay.Span.proxy, eq]
  · rw [fs.off t w, fu.off t w]

end
end Afterburn

open Afterburn

public theorem afterburn [KernelTheory] [Chamber.SpeedTheory] :
    WStep (HarmonicTransfer.FarApart ControllerOperation.Rider Vouched Mesh.Funded ClimateLine.Fare
      Pace Passport Charter Recovery Valve.Paid
      AmbientField.Climate.Forecast AmbientField.Climate.Licensed
      Lighthouse.Fuel Lilt.Paid Burner.Charged Lilt.Guarded Lilt.Latent
      ReelClock.Fixed Downbeat.Prepares Downbeat.Ready)
      (Lighthouse Afterburn Lighthouse.Charged Lighthouse.Fare Ignition : Afterburn.Glowing) := by
  filter_upwards with p
  intros
  have sync := ReelClock.Fixed.entrance.trans Downbeat.Prepares.stop_eq.symm
  have path : Ev i, ∀ s : Session i, Path s :=
    holds_all_dep.mpr fun s => (comparison s).1
  let := beam
  let := flight
  have good : Ev i, Given i := by
    filter_upwards [eventually_funded, path, Downbeat.Ready.times, Burner.Charged.good,
      AmbientField.Climate.Forecast.good, Valve.Paid.good, R.fits] with i _ f t b w v k
    exact ⟨by rw [sync]; exact t.1, fun s => receipt (f s) w k sync,
      agreement v w b (f _) (f _)⟩
  exact ⟨beam, flight, ⟨good.mp (Burner.Charged.good.mono (fun _ b g => signals g b))⟩,
    ⟨fun s => (comparison s).2⟩, ⟨path, fun _ => rfl, fun _ => rfl⟩, ⟨good⟩⟩

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
