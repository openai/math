module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Burner
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Chops
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Wizard
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.AndVelocityEstimates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Crate
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Duty
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Readout
import OAI.Analysis.VectorCalculus.Dipole
import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lamp
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning

/-!
# Deploying through writing

Paper IV §GM. From a performed Main recipe we want actual, literal
usage: run to the end of writing from an exact cargo arrival in
one uncut evolution, and hand off

* the actual terminal vorticity;
* a coded wake from these inputs.

At a single scale we chain shadows and recover (also on
complex weather-cargo pencils). In particular the feedback of
the uncut evolution then matches the proxy sum up to rapid
error. In real deployment the terminal vorticity safely
rejoins the encoded wake: it equals the curl of (wake plus
a small residual).

This operation is downstream of the recipe. As elsewhere that
recipe itself can be used to identify the full program behavior
(even interior knobs etc.) without reference to recovery.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Pepper

open Chamber MemoryGeometry Packet Analysis.AsymptoticField Set
open scoped ContDiff FastVector FastNormed

/-! ## Prescription

We pin the behavior (the quantities are totalized). No candidate
game or firmware validity needed to define the script. The same
formulas work on complex pencils (through restart).
-/

section

open CapsuleExposure Activation WakeConstruction

variable [Scale] [Params] [Width] [Rental] [Roster] [Fleet]
  [Grimoire] [Screens] [Album] [Script] [Easel] [Overture]
  {i : ℕ}

abbrev mainCaps (i : ℕ) := Rental.caps .early i

abbrev Freight (i : ℕ) := Drums.Load (Width.table i) .early

abbrev parcel (g : Freight i) : LocalizedVorticity.VF :=
  (Cabin.Arch.inlet (Studio.current i)).weight (mainCaps i) g

abbrev deck (g : Lilt.Cargo i) := parcel (Drums.route g)

abbrev request (e : LocalizedVorticity.Env) (g : Freight i) : Wizard.Input (Width.table i) where
  e := e
  w := Drums.wand (Studio.current i) (Grimoire.desk i) e g
  z := Drums.cue (Studio.current i) (Grimoire.desk i) e g

@[implicit_reducible] def script : Lilt.Pilot where
  launch g y := reVec ℂ (deck g y)
  whirl {i} a g := Duty.whirl (mainCaps i) (Overture.main i) (Drums.air a) (deck g)
  wake {i} a g := Wizard.mesh i (request (Drums.air a) (Drums.route g))
  proxy {i} a g := Duty.report (mainCaps i) (Overture.main i) (Drums.air a) (deck g)

end

/-! ## Main at arrival

Inlet package, for any cargo, with no amplitude conditions.
The launch of the deployment script is periodic and zero mean,
and in the primary period is the compact vorticity of the arrived
cargo. We will use zero mean to hand off through vorticity with a
curl budget into the Main cavity. Identity at the corner itself
allows literal passage in the physical prescription.

On the Side into Minus there's also a change of slot scale;
here just think of Direct cargo already converted to intrinsic units
(see Travel).
-/

section

open Metric Filter Topology _root_.MeasureTheory


/-- A solenoidal field supported away from the boundary of its primary cell has zero mean.
Used in chamber coordinates. -/
theorem parcel_mean {L r : ℝ} (hr : r < L / 2) {f j : R3 → R3}
    (hf : ContDiff ℝ 1 f) (hd : coordDivergence f = 0)
    (hj : Function.support j ⊆ closedBall 0 r) (he : EqOn f j (perBox L)) :
    ∫ y in perBox L, f y = 0 := by
  have loc (y) : ContDiffAt ℝ 1 j y ∧ coordDivergence j y = 0 := by
    by_cases hy : y ∈ closedBall 0 r
    · have m := isOpen_ball.mem_nhds (closedBall_subset_ball hr hy)
      have e : j =ᶠ[𝓝 y] f :=
        mem_of_superset m fun _ hz => (he (ball_subset_perBox _ hz)).symm
      refine ⟨hf.contDiffAt.congr_of_eventuallyEq e, ?_⟩
      simpa only [coordDivergence, partialDeriv, e.fderiv_eq, Pi.zero_apply] using congrFun hd y
    · have e : j =ᶠ[𝓝 y] fun _ => 0 :=
        mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds hy)
          fun _ hz => by_contra fun ne => hz (hj ne)
      exact ⟨contDiffAt_const.congr_of_eventuallyEq
        e, by simp [coordDivergence, partialDeriv, e.fderiv_eq]⟩
  rw [setIntegral_congr_fun (measurableSet_perBox _) he,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hy => by_contra fun ne => hy
        (ball_subset_perBox L (closedBall_subset_ball hr (hj ne))))]
  exact integral_eq_zero_of_coordDivergence
    (contDiff_iff_contDiffAt.mpr (fun y => (loc y).1))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hj)
    (funext fun y => (loc y).2)

theorem active_mean [KernelTheory] [Chamber.ViscousTheory] {L r a b : ℝ}
    {ν : ℝ → ℝ} {H w : ℝ → R3 → R3} {j : R3 → R3}
    (hL : 0 < L) (hr : r < L / 2) (hab : a ≤ b)
    (hn : Visc ν (Icc a b)) (hh : CxRPer ∞ L H (Icc a b))
    (hw : CxPer ∞ L w (Icc a b)) (hd : coordDivergence (w a) = 0)
    (hp : VorticityEquation ν (induced L H w) 0 w (Icc a b))
    (hj : Function.support j ⊆ closedBall 0 r) (he : EqOn (w a) j (perBox L)) :
    ∀ t ∈ Icc a b, ∫ y in perBox L, w t y = 0 := by
  have reg := hh.induced_of_cxPer hw hL isCompact_Icc
  have inv := (preserve hL hab hn (reg.of_le (by decide)) .zero
    (hw.of_le (by decide)) hp hd (fun _ _ => coordDivergence_op.zero)).2
      (by intros; simp [perAvg])
  have zero := parcel_mean hr
    ((hw.slice a ⟨le_rfl, hab⟩).smooth.of_le (by decide)) hd hj he
  intro t ht
  have eq := inv t ht
  rw [perAvg, perAvg, zero, smul_zero, smul_eq_zero] at eq
  exact eq.resolve_left (by positivity)

/-! ### The arrived cargo -/

open CapsuleExposure Helm.Cargo

variable [Scale] [Params] [Width] [Roster] [Rental] [Fleet] {i : ℕ}

/-- Launch-quality certificate. No input fees. -/
structure Seed (g : Lilt.Cargo i) : Prop where
  display : CavityDisplay.display i (LocalizedVorticity.reVF (deck g)) = landed i g
  reality : LocalizedVorticity.RealVF (deck g)
  compact : Function.support (landed i g) ⊆ closedBall 0 1.5
  agrees : EqOn (LocalizedVorticity.reVF (deck g)) (landed i g) (perBox (mainCaps i).L)

abbrev dock (i : ℕ) := Cabin.Arch.inlet (Studio.current i)

variable [(Root.system i).Tuned]

theorem within (book : (Roster.manifest i).Booked (Root.system i)) :
    (dock i).Within (closedBall 0 1.5) := by
  intro j
  have h : ‖((dock i).port j).center‖ ≤ 1 := book.site .early j
  have r : (dock i).rad j * ((dock i).port j).h ≤ 0.5 := by
    change LocalizedVorticity.Bridge.entry (Root.system i).N *
      (Root.system i).h (Root.system i).Em ≤ _
    weave
  apply closedBall_subset_closedBall'
  rw [dist_zero_right]
  linarith

theorem holds (g : Lilt.Cargo i) :
    (dock i).Has (Drums.route g) := by
  intro j
  apply (Pkt.cell ((CascadeTransport.Boarding.ship .early .pass i).symm g j)).mono
  change (Root.system i).N ^ (0.27 : ℝ) ≤ (Root.system i).N ^ (0.35 : ℝ)
  weave

theorem seed [(mainCaps i).Funds] (book : (Roster.manifest i).Booked (Root.system i))
    (ok : (dock i).OK (mainCaps i)) (table : CavityDisplay.Table i) (g : Lilt.Cargo i) : Seed g := by
  have real : ∀ j, LocalizedVorticity.RealVF (Drums.route g j) :=
    fun j => LocalizedVorticity.real_complexify _
  have got := Board.Loose.receipt ok.loose (holds g) real (within book)
  have matchCargo : (Board.actual (dock i)) (Drums.route g) = landed i g :=
    Finset.sum_congr rfl (fun _ _ => congrArg (plant _ _ _) (LocalizedVorticity.reVF_complexify _))
  have hc : Function.support (landed i g) ⊆ closedBall 0 1.5 := matchCargo ▸ got.support
  have he : EqOn (LocalizedVorticity.reVF (deck g)) (landed i g) (perBox (mainCaps i).L) :=
    matchCargo ▸ fun y hy => (congrArg (reVec ℂ) (got.box y hy)).trans (reVec_ofRealVec _)
  refine ⟨?_, got.real, hc, he⟩
  exact table.exact_cargo ((reVec ℂ).continuous.comp (ok.loose.well (holds g) 1).cont)
    (fun _ hy => (mem_closedBall_zero_iff.mp (hc hy)).trans (by weave))
    (fun _ hy => he (ball_subset_perBox _ (mem_ball_zero_iff.mpr (hy.trans_lt (by weave)))))

variable {g : Lilt.Cargo i}

omit [(Root.system i).Tuned] in
theorem Seed.clean (h : Seed g) (y) (hy : y ∈ perBox (mainCaps i).L) (far : 2 ≤ ‖y‖) :
    LocalizedVorticity.reVF (deck g) y = 0 := by
  rw [h.agrees hy]
  by_contra ne
  have : 1.5 < ‖y‖ := lt_of_lt_of_le (by norm_num) far
  exact this.not_ge (mem_closedBall_zero_iff.mp (h.compact ne))

end

/-! ## Writing -/

open LocalizedVorticity.SDK CapsuleExposure Drums Activation WakeConstruction Chops
open scoped LocalizedVorticity.Finance RegularStages.Arrow.RawVS

/-! ### Recovery criterion -/

section
variable {c : LocalizedVorticity.Caps} [c.Funds]
  {S : LocalizedVorticity.MotionSchedule} {e : LocalizedVorticity.Env} {E : ℝ}
  {ι κ : Type} [Finite κ]
  {A : LocalizedVorticity.Board ι} {B : LocalizedVorticity.Board κ}
  {x : ι → LocalizedVorticity.VF} {y : κ → LocalizedVorticity.VF} {J : ℝ → LocalizedVorticity.VF}

theorem off_shadow [KernelTheory] (lib : c.Library)
    (grade : LocalizedVorticity.Grade c S) (ok : B.OK c) (apart : B.Apart)
    (has : A.Has x) (allows : c.Allows E) (mild : c.Mild E S.I e)
    (radiant : LocalizedVorticity.Radiant c E S e J)
    (shadow : LocalizedVorticity.Shadow c S A B e x y J (c.u 4000) (c.u 100000)) :
    let f := A.weight c x
    Duty.Fit c S e f ∧ ∀ t ∈ S.I,
      LocalizedVorticity.SupLe (Duty.traj c S e f t - J t) (c.u 4900)⁻¹ := by
  have recov := lib.recover shadow grade ok apart le_rfl radiant.left
    (mild.calm allows) has (t := c.Q⁻¹)
    (fun _ _ => by rw [sub_self, Pi.zero_apply, norm_zero]; finance)
    (mild.toRegular.self (by finance)) le_rfl (by finance)
  have price : 2 * c.u 4000 * c.Q⁻¹ ≤ (c.u 4900)⁻¹ := by finance
  exact ⟨Duty.fit recov.toRecovered grade allows mild radiant price,
    fun t ht => (recov.emits t ht).mono price⟩

omit [Finite κ] in
theorem prices :
    Cabin.price c * c.u 2000 * c.u 3200 ≤ c.u 4000 ∧
    Cabin.cost c * c.u 70000 * c.u 96000 ≤ c.u 100000 := by
  constructor <;> finance

end

/-! ### Entrance -/

open Slate in
theorem arch_call {d : Dim} {T : Studio d} [(T.caps .early).Funds] {D : Cabinet d}
    {e : LocalizedVorticity.Env} {x : Load d .early} (b : Licensed T D) (h : Spark T D e x) :
    let caps := T.caps .early
    let S := D.arch.score
    let J := first T D .early e x
    LocalizedVorticity.Radiant.Plain caps T.x.Eo S e J ∧
    LocalizedVorticity.Shadow caps S (Cabin.Arch.inlet T) (caps.cut T.x.Eo (T.ain .early))
      e x (inlet T D .early e x) J (Cabin.price caps) (Cabin.cost caps) := by
  intro caps S J
  have ag : LocalizedVorticity.Env.Agrees S.J e (Slate.clip T .early .entry e) :=
    agrees b.arch.paid.1 b.arch.paid.2.1
  have m := (h.suit.entry.mono (subset_univ S.I)).mild
  have r := (b.arch.event m h.busy).toPlain
  have k := b.arch.shadow m (h.ping.mono (subset_univ _)) h.has h.sup h.busy
    (fun _ ht => Feedback.emit_mem ht)
  exact ⟨r.congr ag.ν ag.w (eqOn_refl ..), k.transfer m.toRegular ag.symm⟩

section

variable [Scale] [Params] [Rental]

variable {i : ℕ}

local notation "x" => Root.system i
local notation "c" => mainCaps i
local notation "S" => Overture.main i
local notation "T" => Studio.current i
local notation "D" => Grimoire.desk i
local notation "W" => Wizard.now i
local notation "E" => Root.Eo x

/-! ### Global weather and pencils -/

section

variable (a u : Lilt.Sky i) (z : ℂ)

abbrev line := Hangar.mainLine c a u

open Hangar

theorem fee (h : MainFee c Slate.fuse E 1 a)
    (k : MainFee c Wizard.span E 1 a) :
    MainFee c stage E 1 a := by
  have both (t : ℝ) (ht : t ∈ stage) : t ∈ Slate.fuse ∨ t ∈ Wizard.span := by
    rcases ht with ⟨lo, hi⟩
    rcases lt_or_ge t 0.153 with ht | ht
    · left; refine ⟨?_, ht⟩; linarith
    · right; refine ⟨?_, hi⟩; linarith
  exact ⟨fun t ht => (both t ht).elim (h.wind t) (k.wind t),
    fun t ht => (both t ht).elim (h.visc t) (k.visc t)⟩

theorem nudged [(Root.system i).Tuned] {I : Set ℝ} {F : ℝ}
    (h : MainFee c I F 1 a)
    (hF : 1 ≤ F) (price : nib i ≤ Hangar.fee F / (c).V)
    (hu : ‖u‖ ≤ nib i) (hz : z ∈ disk) : MainSeal c I F (line a u z) := by
  refine Hangar.main_seal (by weave) (by weave) hF h ?_ hz
  simp only [Prod.norm_def, max_le_iff] at hu
  refine ⟨fun t _ => (u.1.norm_apply_le t).trans (hu.1.trans price), fun t _ => ?_⟩
  have p := (le_div_iff₀ (by weave)).mp price
  have r : nib i ≤ Hangar.fee F := le_trans (by weave) p
  rw [sub_zero, factor]
  split
  · exact hu.2.1.trans r
  · exact hu.2.2.trans r

end

section
omit [Rental]

variable [Width]

lemma route_linear : IsLinearMap ℝ (route (i := i)) := by
  unfold route
  exact ⟨fun _ _ => by rw [map_add, Fuse.showWire_linear.map_add],
    fun _ _ => by rw [map_smul, Fuse.showWire_linear.map_smul]⟩

abbrev vessel (g v : Lilt.Cargo i) (z : ℂ) := route g + z • route v

lemma land (g v : Lilt.Cargo i) (r : ℝ) : vessel g v r = route (g + r • v) := by
  rw [route_linear.map_add, route_linear.map_smul, vessel, Complex.coe_smul]

end

/-! ### Recovery and comparison -/

variable [Width] [Roster] [Fleet] [Grimoire] [Screens] [Album] [Script] [Easel] [Overture]

/-- Calibration, authorization and chamber times. -/
structure License : Prop where
  lit : Licensed T D
  mount : Mounted T (Album.writer i)
  pen : Wizard.Enabled i
  score : S = (Concert.house .early i).whole
  grade : LocalizedVorticity.Grade c S
  start : (S).a = Lilt.start
  stop : (S).b = Lilt.stop
  depth : Lilt.order + 2 ≤ (c).depth
  seed : ∀ g : Lilt.Cargo i, Seed g
  lib : (c).Library
  fb : Feedback.Kit c

variable (l : License (i := i)) {e : LocalizedVorticity.Env} {g : Freight i}

include l
theorem License.times : (S).I = Lilt.times := by
  rw [LocalizedVorticity.MotionSchedule.I, l.start, l.stop]

omit l

variable (e g)

abbrev swirl := Duty.traj c S e (parcel g)
abbrev report := Duty.report c S e (parcel g)
abbrev proxy :=
  FirstFax T D .early e g + SecondFax T D .early e g
    + (W).send (request e g)

/-- Authorization uncut. -/
structure Call : Prop where
  spark : Spark T D e g
  write : (W).Good (request e g)
  ambient : Hangar.Ambient c Lilt.times E e

/-- Physical duty matching the proxy and the wake of this performance. -/
structure Match : Prop where
  fit : Duty.Fit c S e (parcel g)
  fee : Duty.Fee x S e (parcel g) ((x).high 929)
  fax : ‖report e g - proxy e g‖ ≤ ((c).u 4800)⁻¹
  finish : LocalizedVorticity.SupLe (swirl e g (S).b - (W).J (request e g) (W).score.b) ((c).u 4900)⁻¹

variable {e g} [(Root.system i).Tuned] [(mainCaps i).Funds]

include l

theorem License.fare {k F}
    (hk : k ≤ Lilt.order + 2) (hF : 0 ≤ F)
    (has : (dock i).Has g) (fee : ∀ j, LocalizedVorticity.Jets k F (g j)) :
    LocalizedVorticity.Jets k ((x).high 2 * F) (parcel g) := by
  refine (l.lit.arch.inlet_ok.loose.weight_jets (hk.trans l.depth) has hF fee).weaken
    (mul_le_mul_of_nonneg_right ?_ hF)
  weave [tax_bound c (by weave) (hk.trans (by decide))]

theorem Call.fee (h : Call e g) :
    Duty.Fee x S e (parcel g) ((x).high 929) where
  one := by weave
  upper := by weave
  weather := l.times ▸ h.ambient.pace.weaken (by weave)
  launch := (l.fare (by decide) (by weave) h.spark.has h.spark.jets).weaken (by weave)

section
variable [KernelTheory]

theorem matched_of {y} {J : ℝ → LocalizedVorticity.VF}
    (h : Call e g) (radiant : LocalizedVorticity.Radiant c E S e J)
    (fax : Feedback.send c S J = proxy e g)
    (endpt : J (S).b = (W).J (request e g) (W).score.b)
    (shadow : LocalizedVorticity.Shadow c S (dock i) (gallery T) e g y J
      ((c).u 4000) ((c).u 100000)) :
    Match e g := by
  obtain ⟨fit, agree⟩ := off_shadow l.lib l.grade l.mount.ok l.mount.apart
    h.spark.has ⟨by weave, by weave⟩ (l.times ▸ h.ambient.mild) radiant shadow
  refine ⟨fit, h.fee l, ?_, ?_⟩
  · rw [← fax]
    exact l.fb.compatible fit.cadence (Feedback.cadence radiant.toTrajectory) agree
  · rw [← endpt]
    exact agree _ (right_mem_Icc.mpr radiant.span.le)

/-- Replay is through the whole performance. At both cuts, encoded
contents are identical by definition. -/
theorem Call.matched (h : Call e g) : Match e g := by
  obtain ⟨arch, p⟩ := arch_call l.lit h.spark
  obtain ⟨forge, q⟩ := ignite l.lit h.spark.toCommence (feeds_writing ..)
  have w := l.pen.issue h.write
  have r := w.flows.shadow w.agrees
  have mid := (l.lit.forge .early).paid
  have cut := l.lit.arch.paid.match_time mid
  have cut' := mid.match_time l.mount.solves.paid
  obtain ⟨ray, fax⟩ := play l.fb arch forge w.radiant w.flows.start cut cut'
  have shadow := ((p.seq q cut).seq r cut').mono prices.1 prices.2
  apply matched_of l h
  · rw [l.score]; exact ray
  · rw [l.score]; exact fax
  · rw [l.score]; exact mix_finish (P := (W).score) cut' w.radiant.span.le
  · rw [l.score]; exact shadow

end

/-! ### Real deployment: uncut whirl and restart -/

attribute [local instance] script

variable {a : Lilt.Sky i}

lemma License.handles : Burner.Handles i := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u v
    funext y
    change reVec ℂ ((dock i).load c 1 (route (u + v)) y) = _
    rw [route_linear.map_add, l.lit.arch.inlet_ok.loose.load_add (holds _) (holds _),
      Pi.add_apply, map_add]; rfl
  · intro r u
    funext y
    change reVec ℂ ((dock i).load c 1 (route (r • u)) y) = _
    rw [route_linear.map_smul, ← Complex.coe_smul, LocalizedVorticity.Board.load_const_smul,
      Complex.coe_smul, Pi.smul_apply, map_smul]; rfl
  · intro k F hk hF u fee
    exact LocalizedVorticity.jet_reVF (l.fare hk hF (holds u) (fun j => LocalizedVorticity.jet_complexify (fee j)))

/-- Real call. Recovery gives comparison to the emission. Duty
pays for the forward evolution. At the cut we still have to uncurl
with a small residual: use the compare and zero mean, with the
wizard's restart guarantee. -/
theorem Call.physical [KernelTheory] [Chamber.ViscousTheory]
    {g : Lilt.Cargo i} (h : Call (air a) (route g)) :
    Lilt.Call a g := by
  have seed := l.seed g
  have p := h.matched l
  have r : Duty.Receipt x c S (Lilt.breeze a.1) (Lilt.visc a) (deck g) ((x).high 929) :=
    Duty.receipt (le_trans (by decide) l.depth) l.lib.toHeater l.fb p.fit p.fee seed.reality
  let w := script.whirl a g
  have init : w (S).a = LocalizedVorticity.reVF (deck g) :=
    congrArg LocalizedVorticity.reVF (LocalizedVorticity.run_start ..)
  have ord := le_of_lt (sub_pos.mp l.grade.length.pos)
  have left := left_mem_Icc.mpr ord
  have right := right_mem_Icc.mpr ord
  have mean := active_mean (w := w) (by weave) (r := 1.5) (by weave) ord
    r.viscosity r.drift_reg r.reg (r.sol _ left) r.pde seed.compact
    (init.symm ▸ seed.agrees)
  have price : Duty.cost x ((x).high 929) ≤ (x).high 947 := by weave
  have pace (t) (ht : t ∈ (S).I) := (r.pace t ht).trans price
  refine {
    toHoused := l.start ▸ l.stop ▸ r.toHoused.weaken price
    runs := l.start ▸ init
    clean := seed.clean
    restart := ?_
    ink := l.start ▸ l.stop ▸ r.filled (guard := fun _ _ => True) (fun _ _ _ _ => trivial)
  }
  -- Comparison includes the endpoint (recovered emission on a
  -- closed interval).
  rw [← l.stop]
  change Lilt.Restart x (Wizard.mesh i (request (air a) (route g))) (w (S).b)
  rw [l.pen.pack h.write]
  apply (l.pen.issue h.write).restart
  refine {
    reg := r.reg.slice _ right
    sol := r.sol _ right
    mean := mean _ right
    pace := (pace _ right).trans (by change (x).high 947 ≤ (x).high 999; weave)
    matchesJ := ?_
  }
  have small : ((c).u 4900)⁻¹ ≤ Real.exp (-(x).e 290.7) := by
    rw [mainCaps, Rental.currency]
    weave
  intro y
  have cost := (norm_reVec_le _).trans ((p.finish y).trans small)
  rw [Pi.sub_apply, map_sub] at cost
  exact cost

theorem Match.pace (p : Match e g) (t) (ht : t ∈ Lilt.times) :
    bcNorm Lilt.order (swirl e g t) ≤ (x).high 929.8 :=
  ((Duty.trajPace (le_trans (by decide) l.depth) l.lib.toHeater p.fit p.fee t (l.times ▸ ht)).sup_le
    univ_nonempty).trans (by weave)

/-! ### Weather-cargo pencil

We don't need to recover the complex derivative via the proxy. Calls
on the disk are charged in their own right and supply actual
trajectories (solution theory also gives analytic dependence;
it suffices to match real chords after taking real parts).
-/

variable [KernelTheory] [ViscousTheory]

theorem wing {u : Lilt.Sky i} {g v : Lilt.Cargo i}
    (calls : ∀ z ∈ disk, Call (line a u z) (vessel g v z))
    (pencil : Pencil T D (air a) (route g) (line a u) (vessel g v)) :
    Lilt.Wing (fun r => a + r • u) (fun r => g + r • v) := by
  let req z := request (line a u z) (vessel g v z)
  let color z := (W).M (req z)
  let ink t z := swirl (line a u z) (vessel g v z) t

  -- License, recovery and tests on the pencil.
  have tested : Wizard.Tested .hol req :=
    ⟨Hangar.main_hol .., pencil.inscription, pencil.cues⟩
  have good z (hz : z ∈ disk) : (W).Good (req z) := (calls z hz).write
  have hits z (hz : z ∈ disk) := (calls z hz).matched l
  have stamp z (hz : z ∈ disk) := l.pen.issue (good z hz)
  have color_test := (l.pen.test tested good).color
  have launch_test : TestVF .hol (fun z => parcel (vessel g v z)) :=
    l.lit.arch.inlet_ok.loose.test_load
      (fun z hz => (calls z hz).spark.has) (fun _ => Test.one) (fun j =>
        TestVF.hol_iff.mpr (fun y =>
          show DifferentiableOn ℂ (fun z => route g j y + z • route v j y) disk by fun_prop))
  have test := (LocalizedVorticity.Scene.test (fun z hz => (hits z hz).fit.scene)
    (fun z hz t ht => ((hits z hz).fit.solo.through t ht).size)
    ((Hangar.main_hol ..).mono (subset_univ _)) launch_test).1

  -- Match the real chord.
  have air_eq (r : ℝ) : line a u r = air (a + r • u) := Hangar.mainLine_real ..
  have paint (r : ℝ) (hr : ↑r ∈ disk) :
      LocalizedVorticity.reVF (color r) = ⇑(script.wake (a + r • u) (g + r • v)) := by
    change LocalizedVorticity.reVF ((W).M (req r)) = ⇑(Wizard.mesh i (Pepper.request (air _) (route _)))
    rw [← air_eq, ← land]
    exact (l.pen.pack (good _ hr)).symm
  have wire (t) (r : ℝ) :
      LocalizedVorticity.reVF (ink t r) = script.whirl (a + r • u) (g + r • v) t := by
    unfold ink
    rw [air_eq, land]
    rfl
  constructor
  · intro r hr
    exact Call.physical l (by rw [← air_eq, ← land]; exact calls _ (by simpa [disk]))
  · intro t ht
    have ht' : t ∈ (S).I := l.times ▸ ht
    exact ⟨ink t,
      fun z hz => ((hits z hz).fit.solo.plays.reg.slice t ht').of_le (by per_order),
      fun z hz => (hits z hz).pace l t ht, TestVF.hol_iff.mp (test t ht'),
      fun r _ => congrFun (wire t r)⟩
  · exact ⟨color, fun z hz => (stamp z hz).wake_reg.of_le (by per_order),
      fun z hz => (stamp z hz).wake_pace,
      TestVF.hol_iff.mp color_test.val, fun r hr => congrFun (paint r hr)⟩
  · intro y
    rw [← l.stop]
    have ht : (S).b ∈ (S).I :=
      right_mem_Icc.mpr (sub_pos.mp l.grade.length.pos).le
    refine ⟨fun z => ink (S).b z y - curl (color z) y,
      (TestVF.hol_iff.mp (test _ ht) y).sub (TestVF.hol_iff.mp color_test.curl y),
      fun z hz => ?_, fun r hr => ?_⟩
    · exact ((hits z hz).finish.trans (stamp z hz).seam y).trans
        (by rw [mainCaps, Rental.currency]; weave)
    · rw [map_sub, ← wire, ← paint r hr, Wizard.curl_re (stamp _ hr).color.smooth]
      rfl

/-! ### On authorized recipe inputs -/

abbrev Permit (a : Lilt.Sky i) (g : Lilt.Cargo i) :=
  let r := request (air a) (route g)
  (W).Permit a r.w r.z

theorem deploy {g : Lilt.Cargo i}
    (h : Heard a g) (p : Permit a g) :
    Lilt.Receipt a g ∧
    ‖script.proxy a g - proxy (air a) (route g)‖ ≤ ((c).u 4800)⁻¹ := by
  have through := fee a h.fee p.toll.span
  have base : Call (air a) (route g) :=
    ⟨h.toSpark, p.good,
      (through.seal (by weave) (by weave) (by weave)).ambient Subset.rfl⟩
  refine ⟨⟨base.physical l, ?_⟩, (base.matched l).fax⟩
  intro u v hu hv
  have w := h.pencil u v hu hv
  refine wing l (fun z hz => ?_) w
  have rain := nudged a u z through (by weave) (by weave) hu hz
  have spectator : Hangar.MainFee c Wizard.specTime (x).Et 1 a := p.toll.spectator
  refine ⟨w.spark z hz, ?_, rain.ambient Subset.rfl⟩
  refine {
    fits := rain.fits.mono (Ico_subset_Ico (by norm_num) le_rfl)
    spectator := (nudged a u z spectator (by weave) (by weave) hu hz).fits
    wand := fun j => ?_
    cue := fun j => ?_
  }
  · exact ((norm_sub_le_norm_sub_add_norm_sub ..).trans
      (add_le_add (w.wand j z hz) (p.wand j))).trans (by weave)
  · have tiny : (T).x.V⁻¹ ≤ 1 := by weave
    rw [← sub_add_cancel ((Pepper.request (line a u z) (vessel g v z)).z j) (cue T D (air a) (route g) j)]
    exact ((norm_add_le ..).trans
      (add_le_add ((w.cue j z hz).trans tiny) (p.cue j))).trans (by norm_num)

end

open Concert

section
wvariable Grimoire.Sound Album.Paid Root.TunedTable Rental.Sound
  Wizard.Trusted Concert.Pinned Overture.Ready CavityDisplay.Deals
  Roster.Sound Crate Feedback.Granted

theorem licenses :
    Ev i, License (i := i) := by
  filter_upwards [Grimoire.Sound.sound, Album.Paid.mounts, Wizard.Trusted.enables,
    Root.TunedTable.tuned, Rental.Sound.funds, Rental.Sound.depth (Lilt.order + 2),
    Roster.Sound.booked, Overture.Ready.pos, CavityDisplay.Deals.good, Crate.library,
    Feedback.Granted.grants] with
    i lit mount pen tune funds depth book full table lib fb
  have pin : Overture.main i = (house .early i).whole := Pinned.motionSchedule_eq .early i
  have := funds .early
  have seeds := seed book lit.arch.inlet_ok table
  have paid : Covered (mainCaps i) Lilt.start Lilt.stop (Overture.main i) := by
    refine ⟨full.1.trans ?_, full.2.1.trans ?_, full.2.2⟩
    · change 0.130 = (0.13 : ℝ); norm_num
    · change 0.180 = (0.18 : ℝ); norm_num
  refine ⟨lit, mount, pen, pin, ?_, paid.1, paid.2.1, depth, seeds, lib .early, fb .early⟩
  apply LocalizedVorticity.MotionSchedule.Performs.grade paid.2.2
  rw [paid.1, paid.2.1]
  norm_num [Lilt.start, Lilt.stop]
  exact ⟨by weave, by weave⟩

end

public theorem paid [KernelTheory] [Chamber.ViscousTheory] :
    WStep (Grimoire.Sound Album.Paid Root.TunedTable Rental.Sound
      Wizard.Trusted Concert.Pinned Overture.Ready CavityDisplay.Deals
      Roster.Sound Crate Feedback.Granted Authority Wizard.Valid)
      (Lilt.Pilot Burner.Delivery : Lilt.Paid) := by
  filter_upwards
  intros
  let : Lilt.Pilot := script
  have delivery : Burner.Delivery := by
    refine ⟨?_, licenses.mono (fun _ l g => (l.seed g).display)⟩
    filter_upwards [licenses, Root.TunedTable.tuned, Rental.Sound.funds] with i l t f
    have := f .early
    exact l.handles
  refine ⟨script, delivery, ?_⟩
  constructor
  rintro s j _ a g ⟨w, fired, rfl⟩ sky cargo
  have beat := Authority.main fired sky cargo
  let req (i) := request (air (a i)) (route (g i))
  have ticket := Wizard.Valid.match_run (w := fun i => (req i).w) (z := fun i => (req i).z)
    fired.write.1 sky beat.wand beat.cue (beat.heard.mono fun _ h => ⟨h.wand, h.cue⟩)
  rw [fired.write.2] at ticket
  obtain ⟨permit, writer, wake⟩ := ticket
  let proxy (i) := proxy (air (a i)) (route (g i))
  have matches_run : Ev i,
      Lilt.Receipt (a i) (g i) ∧
      ‖script.proxy (a i) (g i) - proxy i‖ ≤ ‖(mainCaps i).high⁻¹‖ := by
    filter_upwards [beat.heard, permit, licenses, Root.TunedTable.tuned, Rental.Sound.funds] with
      i h p l tune funds
    have := funds .early
    obtain ⟨ok, price⟩ := deploy l h p
    exact ⟨ok, (price.trans (inv_anti₀ (Real.exp_pos _) ((mainCaps i).u_mono (by decide)))).trans
      (Real.le_norm_self _)⟩
  refine ⟨matches_run.mono (fun _ h => h.1), ?_, wake⟩
  have agree : Represents proxy w.serve.1 := (beat.first.add beat.second).add writer
  exact agree.congr_rapid ((Rental.high_rapid .early).mono (matches_run.mono (fun _ h => h.2)))

end StableCascade.Pepper

end

end OAI.MathematicalPhysics.NavierStokes
