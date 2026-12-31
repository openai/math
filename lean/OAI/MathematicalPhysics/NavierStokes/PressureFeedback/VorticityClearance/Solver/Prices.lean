module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.Workshop

/-!
# Velocity prices in the clearance solve

RX.g2 stage estimates. Charge the density that feeds the kernel
estimate. Charge also its time derivative for the echo bill,
and do so for both pieces of the modulation identity.

The gain comes from:
* angular averaging in the form of a covector correction with the
  vertical primitive (price 1/κ);
* the plain script paying only the rough vertical rate for one derivative,
  whatever the vertical rate of the solve;
* the residual leakCurl being horizontal.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VorticityClearance.Solver

open Aero

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

-- Standing hypotheses of Aero.

wvariable Booking HarmonicTransfer.FarApart
variable {l : Stock}

/-! ## Density prices -/

variable {k : Hour} {A : ℝ}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Charge both the field and its time derivative. -/
abbrev Dated (l : Stock) (k : Hour) :=
  Paid (E := E) l k .time

variable {f : ST → E}

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

omit [SeparatedParameters.Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Material.Farm] [RP.BannerID] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [Booking] [FarApart] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] in
lemma dot_static {a : AsymptoticVector3 → E} {p : ST} (h : RegularAt (fun q => a q.2) p) :
    MovingDomain.dot (fun q => a q.2) p = 0 :=
  (h.dirDerivWithin_left _).symm.trans (dirDerivWithin_const (a p.2) _)

omit [FarApart] in
lemma dated_static {a : AsymptoticVector3 → E}
    (h : MovingDomain.LineExtensionBound (l.day k) (fun q : ST => a q.2) A) :
    Dated l k (fun q => a q.2) A :=
  Paid.of_dot h (((LineExtensionBound.zero _).mono h.nonneg).congr
    fun _ hp => dot_static (dayAt h hp))

omit [FarApart] in
lemma dated_dirDerivWithin {B u} (h : MovingDomain.LineExtensionBound (l.day k) f B)
    (s : MovingDomain.LineExtensionBound (l.day k) (dirDerivWithin univ u f) A)
    (t : MovingDomain.LineExtensionBound (l.day k) (dirDerivWithin univ u (MovingDomain.dot f)) A) :
    Dated l k (dirDerivWithin univ u f) A :=
  Paid.of_dot s (t.congr fun _ hp => (dayAt h hp).dirDerivWithin_comm ..)

abbrev partials (i : Fin 3) : (ST → E) → ST → E := dirDerivWithin univ (0, asymptoticUnitVec i)

omit [FarApart] in
lemma Dated.cdH (hf : Dated l k f A) (i) (hi : i ≠ 2) :
    Dated l k (partials i f) (A * waxX) :=
  dated_dirDerivWithin hf.loan (l.folio.cdH hf.loan hi) (l.folio.cdH hf.time hi)

end

variable {a : ST → 𝓡}

omit [FarApart] in
lemma Dated.beta (hf : Dated l k a A) : Dated l k (β a) (A * waxX) := by
  have v := hf.cdH 1 (by decide)
  refine Duty.congr (f := fun p => ![partials 1 a p, -partials 0 a p, 0]) ?_
    (fun _ hp => beta_eq (dayAt hf.loan hp))
  refine Duty.pi v.nonneg fun i => ?_
  fin_cases i
  · exact v
  · exact (hf.cdH 0 (by decide)).neg
  · exact (Duty.const 0).mono (by simpa using v.nonneg)

wvariable Hotel Accepted GridOK Motif ReferenceMotion.Plate.OnScreen YardLaws
variable [Geo.SectorTheory] [Geo.CollarTheory]

namespace Playing

variable {x : Pose} {σ : Pitch} (h : Playing l x)
include h

omit [Encore] [Act] [GridOK] [Motif] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [YardLaws] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma pull (hf : Dated l k a A) : Dated l k (a ∘ x.M σ) A := by
  have g := h.across
  refine Paid.of_dot ((g.nudge.carries k σ).pull hf.loan) ?_
  exact (g.dirDerivWithin_price hf.loan hf.time (h.fee.dotM.day k σ).full).mono (by trop [hf.nonneg])

variable (k) (σ : Pitch)

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma script_price (i) : Dated l k (script x i σ) waxCash :=
  h.pull (dated_static (h.μ_day i k σ))

omit [Geo.SectorTheory] [Geo.CollarTheory] in
/-- M only shifts horizontally: one stage height derivative can be
paid without the full vertical rate of this solve. -/
lemma z_script :
    Dated l k (partials 2 (script x false σ)) (rate 492 * rough) := by
  let f := launch x false σ
  have a : Dated l k f waxCash := dated_static (h.μ_day false k σ)
  have z : Dated l k (partials 2 f) (rate 491) := by
    refine dated_dirDerivWithin a.loan (h.μ_vertical k σ) ?_
    have e : MovingDomain.dot f = fun _ => 0 :=
      funext fun _ => dot_static ((h.launch_regular false σ).regAt Filter.univ_mem)
    rw [e]
    exact ((LineExtensionBound.zero _).mono
      (by positivity)).congr fun _ _ => dirDerivWithin_const ..
  have m := h.fee.m.day k σ
  have zm := dated_dirDerivWithin m.full m.shift (h.fee.dotM.day k σ).shift
  have j (i) (hi : i ≠ 2) := (zm.apply i).mul (h.pull (σ := σ) (a.cdH i hi))
  refine (((h.pull (σ := σ) z).add ((j 0 (by decide)).add (j 1 (by decide)))).mono
    (by tfast)).congr ?_
  exact h.across.dirDerivWithin_turn a.loan _

open Geo (fb rod)

omit [Encore] [Act] [GridOK] [Motif] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [YardLaws] [Geo.SectorTheory] [Geo.CollarTheory] in
/-- The frame maps horizontal β cheaply, earning a depth factor. -/
lemma curlDensity_price (hf : Dated l k a A) :
    Dated l k (curlDensity (x.G σ) (axialForm a))
      (rate 364 * ((depthProfile k.t)⁻¹ * (A * waxX))) := by
  have c := (Duty.const (ok := l.daySheet k) (ways := {fun _ => (1, 0)})
    (rod (depthProfile k.t))⁻¹).mono
      (show _ ≤ (depthProfile k.t)⁻¹ by rw [norm_inv, Geo.norm_rod (depth_pos _)])
  refine ((h.fb_paid σ k).mulVec (c.smul hf.beta)).congr fun p hp => ?_
  have hor := beta_hor (dayAt hf.loan hp)
  have e : (rod (depthProfile k.t))⁻¹ • β a p = (Geo.scale (depthProfile k.t))⁻¹ *ᵥ β a p := by
    ext i
    rw [Geo.scale_inverse, Matrix.mulVec_diagonal]
    fin_cases i
    · rfl
    · rfl
    · simp [hor]
  dsimp only
  rw [e, Matrix.mulVec_mulVec, fb, Geo.bar_unscale]
  rfl

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma density_price (i) : Dated l k (density x i σ) (rate 500 / depthProfile k.t) :=
  (h.curlDensity_price k σ (h.script_price k σ i)).mono (by trop [])

end Playing

abbrev residue := carat (-0.055)

/-- The correction and leakage densities gain about κ⁻⁰·⁰⁶ in price. -/
abbrev correction (x : Pose) (σ : Pitch) :=
  counter (x.G σ) (script x false σ) primitive

abbrev leakage (x : Pose) (σ : Pitch) :=
  leak (x.G σ) (script x false σ) primitive

omit [BufferedCylinder.Signal] [Return.Baseline] [Hotel]
  [ReferenceMotion.Plate] [Repinning.Base] [Accepted] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [YardLaws] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma primitive_price (l : Stock) (k : Hour) :
    Dated l k primitive (rate 800)⁻¹ :=
  dated_static (linger_price l k)

namespace Playing

variable {x : Pose} (h : Playing l x) (k) (σ : Pitch)
include h

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma leakage_price : Dated l k (leakage x σ) (residue / depthProfile k.t) :=
  (((primitive_price l k).smul (h.curlDensity_price k σ (h.z_script k σ))).mono
    (by trop [])).congr fun p _ => Matrix.mulVec_smul ..

omit [Geo.SectorTheory] [Geo.CollarTheory] in
/-- `counterForm` pays 1/κ from the primitive; for transport we can
afford even an O(d) loss (ordinary factors suppressed). -/
lemma correction_price : Dated l k (correction x σ) (residue / depthProfile k.t) := by
  have axis : Dated l k (axialForm primitive) (rate 800)⁻¹ :=
    ((primitive_price l k).smul (Duty.const (asymptoticUnitVec 2))).mono
      (by simp [norm_asymptoticUnitVec])
  have back := (h.script_price k σ false).beta.cross axis
  have scale : Dated l k (fun _ => Geo.scale (depthProfile k.t)) (depthProfile k.t) :=
    (Duty.const _).mono (Geo.norm_scale_le (Booking.one _))
  have law := (scale.matMul (h.fb_paid σ k).adjugate).transpose.mulVec back
  refine (law.mono (by trop [])).congr fun p hp => ?_
  let F := MovingDomain.frame (x.G σ) p
  have nz : F.det ≠ 0 := (h.uprightG.pos σ hp.1).ne'
  have e : (Geo.bar (depthProfile k.t) F).adjugate = F.det • (Geo.bar (depthProfile k.t) F)⁻¹ := by
    simp [Matrix.inv_def, smul_smul, nz]
  dsimp only
  rw [Geo.fb, e, Matrix.mul_smul, Geo.scale_inv_bar, Matrix.transpose_smul, Matrix.smul_mulVec]
  rfl

lemma correction_source : Repinning.Source lodge.S lodge.K (correction x σ) :=
  (h.modulation σ).counter_source (h.change σ).stage

lemma leakage_source : Repinning.Source lodge.S lodge.K (leakage x σ) :=
  (h.modulation σ).leak_source (h.change σ).stage

end Playing

/-! ## Velocity and echo prices -/

open Repinning

variable [NearlyInternal.ColKernelTheory]
variable {x : Pose}

namespace Playing

variable (h : Playing l x)
include h

lemma difference {t} (ht : t ∈ J) (σ y) :
    MovingDomain.emitOp NearlyInternal.cBs lodge.S (x.G σ) (density x true σ) (t, y) -
      MovingDomain.emitOp NearlyInternal.cBs lodge.S (x.G σ) (density x false σ) (t, y) =
    MovingDomain.emitOp NearlyInternal.cLeray lodge.S (x.G σ) (correction x σ) (t, y) -
      MovingDomain.emitOp NearlyInternal.cBs lodge.S (x.G σ) (leakage x σ) (t, y) :=
  (h.modulation σ).equation (h.change σ).stage ht

section Echo

open BufferedCylinder (Signal)

abbrev feeScale := Repinning.tariff Room.spotCost * rate 300

omit [Encore] [Act] [GridOK] [Motif] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [YardLaws] [NearlyInternal.ColKernelTheory] in
lemma spot : Spot lodge.clock lodge.S lodge.K (x.G 0) Room.spotCost :=
  Booking.spot (h.travelG 0)
    (ofDay fun k => (h.speedG 0 k).mono (by tfast))

variable [Exposures]

omit [Encore] [Act] [GridOK] [Motif] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [YardLaws] [NearlyInternal.ColKernelTheory] in
lemma direct_cost {n} (s : Source lodge.S lodge.K n)
    {A : ℝ} (a : 0 ≤ A) (price : ∀ k, Dated l k n (A / depthProfile k.t)) (L : Lens) :
    Exposed RP.D (expose L lodge.S (x.G 0) n Signal.shutter) (feeScale * A) := by
  have issue {f : Vec} (r : RegularOn f lodge.S)
    (p : ∀ k, MovingDomain.LineExtensionBound (l.day k) f (A / depthProfile k.t)) :
      MovingDomain.LineExtensionBound (screen lodge.clock lodge.S) f A := by
    have q : Hourly f (fun _ => A) := ofDay fun k => (p k).mono (by trop [a])
    exact Loan.of_screen h.spot.clock (fun _ h => h.1) a r.ni fun _ _ ht => q _ ht.1 _ ht.2
  have ready := Hotel.ready le_rfl
  exact (Exposures.rates ready.dial h.spot (fun _ => h.safeG 0) L ready.shutter).direct s
    (issue s.reg fun k => (price k).loan)
    (issue (s.reg.cds_univ space_open [_]) fun k => (price k).time)

omit [NearlyInternal.ColKernelTheory] in
lemma basic_charge (i) :
    Exposed RP.D (expose .bs lodge.S (x.G 0) (density x i 0) Signal.shutter)
      (feeScale * rate 500) :=
  h.direct_cost (h.source i 0) (by positivity) (fun k => h.density_price k 0 i) _

omit [NearlyInternal.ColKernelTheory] in
lemma echo_price : Cash RP.D (echo x false) normal := by
  rw [h.echo_eq]
  exact (h.basic_charge false).cash.mono (by tfast)

lemma echo_gain [HarmFrame] : Cash RP.D (echo x true - echo x false) gain := by
  have c₁ := h.direct_cost (h.correction_source 0) (by positivity)
    (fun k => h.correction_price k 0) .leray
  have c₂ := h.direct_cost (h.leakage_source 0) (by positivity)
    (fun k => h.leakage_price k 0) .bs
  rw [h.echo_eq, h.echo_eq,
    ← emit_sub (h.basic_charge true).visible (h.basic_charge false).visible]
  have ready := Hotel.ready le_rfl
  have cost := (c₁.cash.sub c₂.cash ready.dial).mono (show _ ≤ gain by tfast)
  rw [← emit_sub c₁.visible c₂.visible] at cost
  refine (emit_congr ?_).symm ▸ cost
  intro t ht y _
  simp only [Pi.sub_apply, expose, Pi.smul_apply, ← smul_sub]
  by_cases z : Signal.shutter t = 0
  · simp [z]
  · exact congrArg _ (h.difference (ready.shutter.active t ht z) 0 y)

end Echo

lemma speed_fresh (i) : l.folio.Fresh (speed x i) :=
  (h.develop MovingDomain.door_cBs.cargo).pull (h.density_fresh i)
    fun σ => (h.source i σ).inside

omit [NearlyInternal.ColKernelTheory] in
lemma density_day {m} {T : (AsymptoticVector3 → AsymptoticVector3) →
    AsymptoticVector3 → AsymptoticVector3} (t : MovingDomain.CargoOp m T) (k i σ) :
    MovingDomain.LineExtensionBound (l.day k)
      (MovingDomain.pullOp T lodge.S (x.G σ) (density x i σ)) (rate 500 / depthProfile k.t) :=
  develop_price (h.develop t) (h.density_fresh i) (fun σ => (h.source i σ).inside)
    (h.density_price k σ i).loan

lemma velocity_day (k i σ) :
    MovingDomain.LineExtensionBound (l.day k) (speed x i σ) (rate 500 / depthProfile k.t) :=
  h.density_day MovingDomain.door_cBs.cargo k i σ

lemma gradient (k i σ) :
    MovingDomain.LineExtensionBound (l.day k)
      (MovingDomain.jacY (x.G σ) (speed x i σ)) (rate 500 / depthProfile k.t) := by
  have ldg (j) := h.density_day (MovingDomain.door_dirDerivWithin_cBs j).cargo k i σ
  let c := (h.change σ).stage
  have r := c.wind_reg (h.script_curlSource i σ)
  refine LineExtensionBound.of_entry
    (ldg 0).nonneg fun k' j => ((ldg j).apply k').congr ?_
  rintro ⟨t, y⟩ hy
  have m := (((Hotel.ready le_rfl).open_time.isOpen).prod isOpen_univ).mem_nhds
    (x := MovingDomain.along (x.G σ) (t, y)) ⟨hy.1.1, trivial⟩
  have e := MovingDomain.jacY_along (p := (t, y)) (c.slice _) hy.1 (r.regAt m).freeze
  exact congrArg (fun x : AsymptoticMatrix3 => x k' j) e

lemma div (i σ) :
    EqOn (MovingDomain.divY (x.G σ) (speed x i σ)) 0 lodge.S :=
  fun _ hp => ((h.change σ).stage.field (h.script_curlSource i σ) hp).1

/-- Apply kernel estimates on temporal slits to both pieces of the
difference. To upgrade these to day estimates, use freshness of
the actual difference (no need to file the primitive trick in symbols). -/
lemma discount (k σ) :
    MovingDomain.LineExtensionBound (l.day k)
      (speed x true σ - speed x false σ) (residue / depthProfile k.t) := by
  have a := develop_timely (h.develop MovingDomain.door_cLeray.cargo) σ (h.correction_source σ)
    (h.correction_price k σ).loan
  have b := develop_timely (h.develop MovingDomain.door_cBs.cargo) σ (h.leakage_source σ)
    (h.leakage_price k σ).loan
  refine l.folio.improve ((h.speed_fresh true).sub (h.speed_fresh false)) σ (by trop []) ?_
  intro p hp w hw
  refine ((a p hp w hw).sub_same (b p hp w hw)).congr fun s hs => ?_
  have ht := hp.1.1
  have time : p.1 + s * w ∈ J := l.ok.clock.mem ht (l.ok.clock.same_slit ht hw hs)
  exact h.difference time σ _

wvariable Breeze

omit [NearlyInternal.ColKernelTheory] [Breeze] in
lemma mood_eq (i σ) :
    mood x i σ = speed x i σ + sample x.G (total x).ambient σ - x.oval σ := by
  rw [mood, Pi.sub_apply, h.aero_eq]
  rfl

omit [NearlyInternal.ColKernelTheory] [Breeze] in
lemma delta : mood x true - mood x false = speed x true - speed x false := by
  funext σ
  rw [Pi.sub_apply, h.mood_eq, h.mood_eq, sub_sub_sub_cancel_right,
    add_sub_add_right_eq_sub, Pi.sub_apply]

omit [Encore] [Act] [GridOK] [Motif] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [YardLaws] [Geo.SectorTheory] [Geo.CollarTheory] [NearlyInternal.ColKernelTheory] [Breeze] in
lemma oval_fresh : l.folio.Fresh x.oval := h.up.pull album_quotes.vel

lemma mood_fresh (i) : l.folio.Fresh (mood x i) :=
  (((h.speed_fresh i).add (Breeze.fresh h)).sub h.oval_fresh).congr
    fun σ p _ => congrFun (h.mood_eq i σ) p

section Incumbent

variable [Purses]

/-- The incumbent self-field at its own locations. -/
abbrev royalty := velocity old - sample old incumbent.x.ambient

omit h in
lemma royalty_day (k σ) :
    MovingDomain.LineExtensionBound (albumLeaf.day k) (royalty σ) (rate 500 / depthProfile k.t) := by
  have f : albumLeaf.Fresh royalty := album_quotes.vel.sub Breeze.album
  -- Get the price on the solver day by the zero pose;
  -- on the album day it follows by the same widths.
  have z : Playing low initialPose := initial_play _
  have price : MovingDomain.LineExtensionBound (low.day k)
    (royalty σ) (rate 500 / depthProfile k.t) := by
    refine (z.velocity_day k false σ).congr fun p hp => sub_eq_iff_eq_add.mpr ?_
    rw [← initial_aero σ hp.1, z.aero_eq, initial_total]
    -- Rewrite only the ambient evaluation, not the placement inside speed.
    dsimp only
    rw [initial_G]
  have time : ∀ p ∈ k.room, ∀ w ∈ lodge.clock.width p.1,
      Fare (fun a => royalty σ (p.1 + a * w, p.2)) (rate 500 / depthProfile k.t) :=
    price.timely (low.dayOK k)
  exact albumLeaf.improve f σ price.nonneg time

lemma day [HarmCol] (k i σ) :
    MovingDomain.LineExtensionBound (l.day k) (mood x i σ) (signal / depthProfile k.t) := by
  have oldself := ((h.up.carries k σ).pull (royalty_day k σ))
  refine ((((h.velocity_day k i σ).sub_same oldself).add (Breeze.cheap h k σ)).mono
    (by trop [])).congr fun p _ => ?_
  rw [h.mood_eq]
  simp only [total, Pack.ambient_add, Pi.add_apply, Pi.sub_apply, sample, royalty]
  change _ + (_ + _) - x.oval σ p = _ - (x.oval σ p - incumbent.x.ambient p.1 (x.G σ p)) + _
  abel

end Incumbent

/-- Use physical gradient and frame prices rather than paying the
full vertical rate to differentiate the velocity on stage. -/
lemma vertical (k i σ) :
    MovingDomain.LineExtensionBound (l.day k) (zed (mood x i σ)) (signal * depthProfile k.t ^ 2) := by
  have rs := (l.folio.rules (h.speed_fresh i)).reg σ
  have ra := (l.folio.rules (Breeze.fresh h)).reg σ
  have rv := (l.folio.rules h.oval_fresh).reg σ
  have paid := ((h.gradient k i σ).add (Breeze.grad h k σ)).matMul
    (h.fb_paid σ k).loan
  have oval : MovingDomain.LineExtensionBound (l.day k)
    (Geo.fb (x.oval σ) (depthProfile k.t)) signal :=
    (h.oval_bar σ k).mono (by tfast)
  have bar : MovingDomain.LineExtensionBound (l.day k)
    (Geo.fb (mood x i σ) (depthProfile k.t)) signal := by
    refine ((paid.mono (by trop [])).sub_same oval).congr fun p hp => ?_
    have m := space_open.mem_nhds hp.1
    have right (v) : MovingDomain.jacY (x.G σ) v p *
      MovingDomain.frame (x.G σ) p = MovingDomain.frame v p :=
      MovingDomain.jacAt_right ((h.change σ).stage.det _ hp.1)
    rw [h.mood_eq, Geo.fb, Geo.bar, Pi.sub_def, Pi.add_def,
      MovingDomain.frame_sub ((rs.add ra).regAt m) (rv.regAt m)]
    dsimp only
    rw [sub_mul, ← MovingDomain.jacY_add (rs.regAt m)
      (ra.regAt m), Geo.fb, Geo.bar, ← mul_assoc, right]
    rfl
  have rm := (l.folio.rules (h.mood_fresh i)).reg σ
  exact ((bar_fee (depth_pos _)).mp bar 2).congr fun _ hp =>
    (MovingDomain.frame_col (rm.regAt (space_open.mem_nhds hp.1)) _).symm

omit [Encore] [Act] [GridOK] [Motif] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [YardLaws] [Geo.SectorTheory] [Geo.CollarTheory] [NearlyInternal.ColKernelTheory] [Breeze] in
lemma oval_div (σ) : EqOn (MovingDomain.divY (x.G σ) (x.oval σ)) 0 lodge.S := by
  intro p hp
  have old := h.atF σ hp
  have d : (MovingDomain.frame (x.seed σ) p).det ≠ 0 := by
    rw [h.jacB σ hp, ← h.detG σ hp]; exact (h.uprightG.pos σ hp).ne'
  exact (MovingDomain.divY_comp (h.at_seed σ hp) d old (old.cd _)).trans
    (((Hotel.ready l.tall).move σ).div_dot (h.up.maps σ hp))

variable [Profile]

omit [Breeze] in
lemma div_mood (i σ) : EqOn (MovingDomain.divY (x.G σ) (mood x i σ)) 0 lodge.S := by
  have a : Allowed lodge.S (x.G σ) (sample x.G (total x).ambient σ) :=
    h.ambient_fair.allowed (h.travelG σ) region_open
      fun _ hp => (h.safeG σ hp).in_region hp.1.1
  intro p hp
  have m := space_open.mem_nhds hp
  have s := ((l.folio.rules (h.speed_fresh i)).reg σ).regAt m
  have v := ((l.folio.rules h.oval_fresh).reg σ).regAt m
  rw [h.mood_eq, Pi.sub_def, Pi.add_def, MovingDomain.divY_sub (s.add (a.reg.regAt m)) v,
    MovingDomain.divY_add s (a.reg.regAt m), h.div i σ hp, a.div hp, h.oval_div σ hp]
  simp

lemma div_delta (σ) :
    EqOn (MovingDomain.divY (x.G σ) ((mood x true - mood x false) σ)) 0 lodge.S := by
  intro p hp
  have r (i) := ((l.folio.rules (h.mood_fresh i)).reg σ).regAt (space_open.mem_nhds hp)
  refine (MovingDomain.divY_sub (r true) (r false)).trans ?_
  rw [h.div_mood true σ hp, h.div_mood false σ hp, sub_self]
  rfl

lemma signal_change : SignalCost l x (mood x true - mood x false) gainSignal where
  div := h.div_delta
  fresh := (h.mood_fresh true).sub (h.mood_fresh false)
  day k σ := by rw [h.delta]; exact (h.discount k σ).mono (by trop [])
  vertical k σ := by
    refine ((h.vertical k true σ).sub_same (h.vertical k false σ)).congr fun p hp => ?_
    have r (i) := ((l.folio.rules (h.mood_fresh i)).reg σ).regAt (space_open.mem_nhds hp.1)
    exact (r true).cdr.dirDerivWithin_sub (r false).cdr _

wvariable Exposures
variable [HarmCol] [Purses] [HarmFrame]

lemma prices : AeroPrices l x where
  plain := ⟨h.mood_fresh false, h.div_mood false, fun k => h.day k false,
    fun k => h.vertical k false⟩
  change := h.signal_change
  echoCost := h.echo_price
  echoGain := h.echo_gain

end Playing

end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
