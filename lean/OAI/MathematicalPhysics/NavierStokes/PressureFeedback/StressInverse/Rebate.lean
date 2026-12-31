module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Closing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.Calibrate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Reciprocity


open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.StressInverse
open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Repinning.Fast StressInverse.Fast FastMatrix Matrix Matrix.Norms.Elementwise

/-!
## Trigger

Activate cavity silence / cloak where needed: t ≥ 1 and phi-times;
confined within exposure so cavity geometry is available.
-/

section

open Moments Ports
variable [Scale] [p : Params]

abbrev fast := cpowN (p.B 300.5)
def trigger (t : 𝓡) := 2 + fast * (t - 1)

lemma trigger_one {t} (ht : 1 ≤ t) : 1 ≤ trigger t :=
  le_add_of_le_of_nonneg (by norm_num)
    (mul_nonneg (cpowN_pos _).le (sub_nonneg.mpr ht))

open Slot
variable [HarmonicTransfer.FarApart]

lemma trigger_phi {t} (ht : t ∈ hours) : 1 ≤ trigger (Slot.phi t) := by
  rcases ht.1 with ht | ht
  · exact trigger_one (le_add_of_nonneg_right (div_nonneg ht (sq_nonneg _)))
  · rw [trigger, Slot.phi, add_sub_cancel_left]
    have h : ‖fast * (t / HarmonicTransfer.Nscl ^ 2)‖ < 1 := by trop [norm_cpowN (p.B 300.5), ht]
    have h' := MovingDomain.abs_lt_of_slit (MovingDomain.slit_of_norm_lt h)
    linarith only [(abs_lt.mp h').1]

lemma trigger_guard {t} (ht : t ∈ hours) (hg : 0 < trigger t) :
    t ∈ exposure := by
  refine ⟨ht, or_iff_not_imp_left.mpr fun hs => ?_⟩
  have h : |fast * (t - 1)| ≤ 2 := by
    rw [trigger] at hg
    exact abs_le.mpr ⟨by linarith only [hg],
      (mul_nonpos_of_nonneg_of_nonpos (cpowN_pos _).le (sub_nonpos.mpr (le_of_not_ge hs))).trans
        (by norm_num)⟩
  trop [norm_le_of_abs_le h, norm_cpowN (p.B 300.5)]

namespace ProbeBudget.Dock

open PressureFeedback

variable [Return.Baseline] {d : ProbeBudget} (e : d.Dock)

include e in
private lemma trigger_pay {t} (ht : t ∈ d.days) :
    Paid True (steps (e.width t)) 1 trigger t d.tier.G := by
  have hu : (Moments.tick True (e.width t)).Unit :=
    tick_unit ((e.station.prices.width t ht).2.trans (by ratify d.tier []))
  have hi : Pay (Moments.tick True (e.width t)) (fun t => t) t 1 :=
    hu.centered.unshift le_rfl (e.world.timing.norm ht.1)
  apply tick_paid
  exact ((Charge.const _).add ((Charge.const _).mul (hi.sub (Charge.const _)))).mono
    (by ratify d.tier [norm_cpowN (p.B 300.5)])

omit [HarmonicTransfer.FarApart] in
lemma core_omega : e.core ⊆ d.omega := e.station.core_subset.trans e.world.body_omega

lemma ramp : Ramp d.tier.G d.days exposure e.width True e.inner e.center trigger where
  prices := e.station.prices
  subset := e.world.timing.exposed
  stage := e.station.stage
  reg_p := e.station.parcel
  reg_g := by unfold trigger; fun_prop
  paid_p := e.station.paid
  paid_g := fun _ => e.trigger_pay
  guard _ ht := trigger_guard (e.world.timing.hours ht.1)
  clear t ht := by
    have ht' := e.world.timing.exposed ht
    obtain ⟨x, hx, h⟩ := e.station.buffer _ ht'
      (Metric.mem_closedBall_self (by ratify d.tier []))
    rw [← h]
    exact e.world.look.clear _ ht _ (e.core_omega hx)

def cutoff (t : 𝓡) := gate (trigger t)

omit [Return.Baseline] [HarmonicTransfer.FarApart] in
lemma cutoff_on {t} (ht : 1 ≤ trigger t) : cutoff t = 1 :=
  gate_one ((by norm_num : (7 / 8 : 𝓡) ≤ 1).trans ht)

omit [Return.Baseline] in
lemma cutoff_phi {t} (ht : t ∈ hours) : cutoff (Slot.phi t) = 1 :=
  cutoff_on (trigger_phi ht)

include e

lemma guard : Guard d.days exposure trigger :=
  ⟨e.ramp.prices.open_time, e.ramp.reg_g, e.ramp.guard⟩

lemma cutoff_zero {t} (ht : t ∈ d.days) (hn : t ∉ exposure) : cutoff t = 0 :=
  gate_zero ((not_lt.mp (fun h => hn (e.guard.enters _ ht h))).trans (by norm_num))

private lemma pulse_cut : Moments.Pulse d.days e.width True cutoff (d.tier.G ^ 2) :=
  e.ramp.pulse

lemma cut_price {f : Profile} {A} (ha : 0 ≤ A)
    (hf : Priced d.tier.G exposure e.width True f A) :
    Priced d.tier.G d.days e.width True (fun x => cutoff x.1 • f x) (d.tier.G ^ 2 * A) := by
  -- Activation-collar argument like Hoist.priced in Moments.
  -- Work in a smaller fan than a Film: from the cloak interface
  -- we only get jets of value and two dots, not extra bounds with full-sized spatial derivatives.
  have g : Guard (d.days ×ˢ univ) (exposure ×ˢ univ) (fun p : ST => trigger p.1) :=
    ⟨e.guard.source.prod isOpen_univ, e.guard.reg.comp RegularOn.id.fst (fun _ hx => hx.1),
      fun _ hx hn => ⟨e.guard.enters _ hx.1 hn, trivial⟩⟩
  let S := Moments.resolution d.tier.G
  let W (p : ST) := {(Moments.dial True (e.width p.1) S) with slot := {(1, 0)}}
  have j := (e.pulse_cut.shrink e.ramp.subset).extend (s := S)
  have he (x) : (W x).slot ⊆ {v | v = 0 ∨ True ∧ v = (W x).e} :=
    fun _ hv => .inr ⟨trivial, hv⟩
  have k : Budget _ W (fun x => cutoff x.1 • f x) _ :=
    ⟨j.reg.smul hf.reg, fun x hx =>
      ((dial_paid (j.pay x hx)).to_fan (he x)).smul
        ((hf.paid _ hx.1 _).to_fan (he x))⟩
  have i := g.budget (mul_nonneg (sq_nonneg _) ha) k
    (fun _ _ hn => by rw [cutoff, gate_zero hn, zero_smul])
  exact ⟨i.reg, fun t ht x => (i.pay (t, x) ⟨ht, trivial⟩).paid (fun _ => rfl)⟩

lemma courier : Courier d.sundial 1 1 cutoff (d.tier.G ^ 2) :=
  let h := e.station.larger e.climate
  let pf _ ht := tick_paid (e.pulse_cut.pay _ ht)
  h.courier e.pulse_cut.reg pf

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] {f : 𝓡 → Y} {A : ℝ}

lemma cut_courier (hf : Courier d.lens 1 d.tier.flick f A) :
    Courier d.sundial 1 d.tier.flick (fun t => cutoff t • f t) (d.tier.G ^ 2 * A) := by
  have ok := e.world.day_clock
  have lens := e.world.lens_ok
  have sub := e.world.timing.exposed
  have k := e.courier
  have post := Post.of_pathExtensionBound ok (Hist.cloak (hf := k.post.hist) ok lens sub
    (fun _ ht ne => by_contra fun hn => ne (e.cutoff_zero ht hn)) hf.post.hist)
  have le : 1 ≤ d.tier.flick := by ratify d.tier []
  have sb : d.lens.sheet.Sub d.sundial := ⟨sub, fun _ => Subset.rfl⟩
  have h := ((k.rate le).restrict sb).smul hf lens.sheet.open_dom le

  -- Extend second derivative loan by zero.
  have ni := ((post.loan.reg ok.sheet).cds_univ ok.sheet.open_dom [1, 1]).ni
  refine ⟨post, post.one_dot, Loan.of_mute ok lens h.dot.dot ni ?_, fun ht => (post.germ ht).cd _⟩
  intro t ht hn
  refine cds_zero_near ((ok.same_nhds ht).mono fun s hs => ?_) [1, 1]
  exact smul_eq_zero_of_left (e.cutoff_zero (ok.mem ht hs)
    (fun g => hn (lens.mem g (ok.symm ht hs)))) _

end ProbeBudget.Dock

end

/-!
## Making late pulses from physical profiles
-/

section

open Ports Moments Linker
variable [Scale] [Params] [Return.Baseline]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

namespace ProbeBudget

/-- Print on labels at the given signal, and make global. -/
def strike (d : ProbeBudget) (F : E →ₗ[𝓡] Profile) (y : 𝓡 → E) : Vec :=
  d.yard.indicator (fun p => F (y p.1) (p.1, d.Y p))

def Sleeps (d : ProbeBudget) (y : 𝓡 → E) : Prop :=
  ∀ t ∈ d.days, t ∉ d.late → y t = 0

variable {d : ProbeBudget}
namespace Dock

/-- Profile on days, linear in input, kept in core.
Price as a function of physical point (not yet on labels),
including actual dots through second order. -/
structure Blueprint (e : d.Dock) (F : E →ₗ[𝓡] Profile) : Prop where
  cheap : ∀ y, ‖y‖ ≤ 1 → Courier (d.arena AsymptoticVector3) (1, 0) 1 (F y) (d.tier.rate 2)
  area : ∀ t ∈ d.days, ∀ y x, F y (t, x) ≠ 0 → x ∈ MovingDomain.freeze d.Y t '' e.core

variable {e : d.Dock} {F : E →ₗ[𝓡] Profile} {y : 𝓡 → E}

omit [Return.Baseline] in
lemma strike_zero {t} (h : t ∈ d.days → y t = 0) (x) : d.strike F y (t, x) = 0 := by
  rw [strike]
  apply indicator_apply_eq_zero.mpr
  intro hx
  dsimp only
  rw [h hx.1, map_zero]; rfl

omit [Return.Baseline] in
lemma strike_quiet (h : ∀ t ∈ d.days, t < 1 → y t = 0) : d.Quiet (d.strike F y) :=
  fun _ _ ht => strike_zero (fun hm => h _ hm ht) _

namespace Blueprint
variable (h : e.Blueprint F)
include h

lemma ink_direct {t} (ht : t ∈ d.days) (y : 𝓡 → E) :
    send d (fun p => F (y p.1) (p.1, d.Y p)) t = MovingDomain.freeze (F (y t)) t := by
  funext x
  by_cases hx : x ∈ MovingDomain.freeze d.Y t '' d.omega
  · obtain ⟨x, hx, rfl⟩ := hx
    change send _ _ _ (d.Y _) = _
    rw [send_apply e.climate ht hx]
  · rw [send_off hx]
    exact (by_contra fun ne => hx (image_mono e.core_omega (h.area _ ht _ _ ne))).symm

lemma ink {t} (ht : t ∈ d.days) (y) :
    send d (d.strike F y) t = MovingDomain.freeze (F (y t)) t :=
  (send_congr e.climate ht (fun _ hx => indicator_of_mem hx _)).trans (h.ink_direct ht y)

lemma inside (y : E) : MovingDomain.Inside d.yard (d.days ×ˢ e.core) (fun p => F y (p.1, d.Y p)) :=
  fun _ hp ne => ⟨hp.1, (e.climate.yard_place hp.1).inj.mem_of_mem_image e.core_omega hp.2
    (h.area _ hp.1 _ _ ne)⟩

lemma ping {t} (ht : t ∈ d.days) (y) :
    d.ping (d.strike F y) t = Repinning.ping t (MovingDomain.freeze (F (y t)) t) := by
  rw [← h.ink ht, ProbeBudget.ping, (e.world.layout.omega _ ht).1]
  rfl

variable [HarmonicTransfer.FarApart]

lemma courier {y} (hy : ‖y‖ ≤ 1) :
    Courier d.journal.sheet (1, 0) 1 (fun p => F y (p.1, d.Y p)) (d.tier.rate 3) :=
  let q := e.world.probe .journal
  let m := h.cheap y hy
  (q.pull_courier (e.climate.edition_ribbon .journal).accel m).mono (by ratify d.tier [])

lemma stock {y} (hy : ‖y‖ ≤ 1) : e.Stock 1 (fun p => F y (p.1, d.Y p)) (d.tier.rate 3) :=
  ⟨(h.courier hy).post, h.inside y⟩

lemma stamp {y} (hy : ‖y‖ ≤ 1)
    (mass : ∀ t ∈ d.days, spaceIntegral (MovingDomain.freeze (F y) t) 0 = 1) :
    ∃ u, d.Stamp e.core u := by
  let f : Vec := fun p => F y (p.1, d.Y p)
  have k := (h.courier hy).mono (B := d.tier.rate 10) (by ratify d.tier [])
  have a : Parcel d f := (h.stock hy).parcel
  refine ⟨fun p => f p 0, ?_, ?_, k.post.apply 0, ?_, ?_⟩
  · intro t ht
    have ink : send d f t = MovingDomain.freeze (F y) t := h.ink_direct ht (fun _ => y)
    rw [← (a.coord 0).total e.climate ht, send_coord, ← mass t ht, ← ink]
    exact spaceIntegral_clm (a.spaceable e.climate ht)
      (ContinuousLinearMap.proj 0)
  · exact fun p hp ne => h.inside y hp (fun hz => ne (congrFun hz 0))
  · have dk : Post d.journal (1, 0) 1 (MovingDomain.dot (fun p => f p 0)) _ :=
      (k.dot.apply 0).congr e.world.journal_ok.open_dom fun _ hp =>
        ((k.post.cdAt hp).apply 0).eqn
    exact dk.one_dot
  · have r := (h.cheap y hy).post.apply 0
    refine Post.pi k.post.nonneg fun i =>
      (((e.world.probe .journal).pull (r.site_dirDerivWithin e.world.day_clock d.tier.bill_pos
        (norm_asymptoticUnitVec i).le)).mono (by ratify d.tier [])).congr
        e.world.journal_ok.open_dom fun p hp => ?_
    have g := r.germ (show (p.1, d.Y p) ∈ _ from ⟨hp.1, trivial⟩)
    exact (congrFun ((e.world.yard_place hp.1).gradAt_comp hp.2 g.freeze) i).trans
      (MovingDomain.dirDerivWithin_freeze g _)

variable {E₀ : ℕ → Type} [Model E E₀] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

lemma pulse {A} (hy : Courier d.sundial 1 d.tier.flick y A) (hz : d.Sleeps y) :
    e.Pulse (d.strike F y) (A * d.tier.rate 3) := by
  have ok := e.world.journal_ok
  have le : 1 ≤ d.tier.flick := by ratify d.tier []
  have eval (p : ST) : IsLinearMap 𝓡 (fun x => F x (p.1, d.Y p)) :=
    ⟨fun _ _ => by rw [map_add]; rfl, fun _ _ => by rw [map_smul]; rfl⟩
  have k := (hy.clock ok).linear ok.open_dom le eval fun _ k => (h.courier k).rate le
  refine e.extend (fun p hp ne => ⟨?_, (h.inside _ hp ne).2⟩) k
  exact by_contra fun early => ne (by rw [hz _ hp.1 early, map_zero]; rfl)

end Blueprint

variable [HarmonicTransfer.FarApart]

private lemma cheap (e : d.Dock) {A f}
    (h : Priced d.tier.G d.days e.width True (f : Profile) A)
    (ha : A ≤ d.tier.rate 2) :
    Courier (d.arena AsymptoticVector3) (1, 0) 1 f (d.tier.rate 2) :=
  (e.station.priced_courier e.climate h).mono ha

/-- Moment profile for the voyage lift, for each (unit) vector.
Its ping will vanish when read. -/
structure Rig (e : d.Dock) where
  bump : AsymptoticVector3 → 𝓡
  F : AsymptoticVector3 →ₗ[𝓡] Profile
  lift : IsLift d.tier.G d.days exposure e.width True e.inner e.center trigger bump F

lemma rig [MomentAPI] (e : d.Dock) : Nonempty e.Rig :=
  let ⟨b, F, h⟩ := MomentAPI.impulse e.ramp
  ⟨⟨b, F, h⟩⟩

namespace Rig
variable (r : e.Rig)

lemma blue : e.Blueprint r.F where
  cheap y hy := e.cheap (r.lift.priced y) (by ratify d.tier [hy])
  area t ht y x ne := (r.lift.support y t ht x ne).elim
    (fun h => e.station.buffer _ ht (by rwa [Metric.mem_closedBall, dist_eq_norm]))
    (fun h => e.station.inner _ h.1 h.2)

include r in
lemma stamp : ∃ u, d.Stamp e.core u :=
  r.blue.stamp (norm_asymptoticUnitVec 0).le fun _ ht =>
    (congrFun (r.lift.regular _ _ ht).mean _).trans (by simp [asymptoticUnitVec])

variable [HarmCol] [HarmMomentTheory]

lemma inward_zero (y) : (d.charge (d.strike r.F y)).1 = 0 := by
  rw [e.world.charge_in]
  refine funext fun t => indicator_apply_eq_zero.mpr fun ht => ?_
  have hp := e.world.timing.exposed (ExposureLaw.phi ⟨_, ht, rfl⟩)
  exact (r.blue.ping hp y).trans (r.lift.ping_zero e.ramp hp (trigger_phi ht) _)

end Rig

variable [HarmCol] [HarmMomentTheory] [MomentAPI]

/-- Set the ping at phi-times. The target signal and the cloak
profile are initially available just on exposure. On each we
insert the trigger cutoff and extend on all days; makes it easy
to combine them by the blueprint bounds. -/
lemma cloak (e : d.Dock) {y : Line} {A} (hy : Courier d.lens 1 d.tier.flick y A) :
    ∃ m, e.Pulse m (d.tier.G ^ 2 * A * d.tier.rate 3) ∧
      (d.charge m).1 = hours.indicator (fun t => y (Slot.phi t)) ∧
      ((∀ t ∈ exposure, t < 1 → y t = 0) → d.Quiet m) := by
  obtain ⟨F, h⟩ := MomentAPI.cloak e.station.stage
  let G : Ports.Jet →ₗ[𝓡] Profile :=
    { toFun := fun b p => cutoff p.1 • F b p
      map_add' := fun _ _ => funext fun _ => by simp only [map_add, Pi.add_apply, smul_add]
      map_smul' := fun _ _ => funext fun _ => by rw [map_smul, Pi.smul_apply]; exact smul_comm .. }
  have g : e.Blueprint G :=
    { cheap := fun b hb => e.cheap (e.cut_price
        (mul_nonneg d.tier.bill_pos.le (norm_nonneg _)) (h.priced b)) (by ratify d.tier [hb])
      area := fun t ht b x ne => by
        change cutoff t • F b _ ≠ 0 at ne
        have he : t ∈ exposure := by_contra fun k => left_ne_zero_of_smul ne (e.cutoff_zero ht k)
        exact e.station.inner t he (h.support b t he (right_ne_zero_of_smul ne)) }
  have hz t (ht : t ∈ d.days) (hn : t ∉ exposure) :
      cutoff t • y t = 0 := by rw [e.cutoff_zero ht hn, zero_smul]
  refine ⟨_, g.pulse (e.cut_courier hy) (fun _ ht he =>
    hz _ ht (fun k => he (e.world.timing.exposed_late k))), ?_, ?_⟩
  · rw [e.world.charge_in]
    refine indicator_congr fun t ht => ?_
    have he := ExposureLaw.phi ⟨_, ht, rfl⟩
    rw [g.ping (e.world.timing.exposed he), cutoff_phi ht, one_smul]
    exact (congrArg (Repinning.ping _)
      (funext fun _ => by rw [MovingDomain.freeze]; simp [G, cutoff_phi ht])).trans
      (h.ping e.station.stage he _)
  · refine fun H => strike_quiet fun t ht hs => ?_
    by_cases k : t ∈ exposure
    · rw [H _ k hs, smul_zero]
    · exact hz _ ht k

end Dock
end ProbeBudget

end

/-!
## Response of impulse and price of the incident gradient via reciprocity
-/

section

open Ports Linker
variable [Scale] [Params]

namespace ProbeBudget

variable [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory] [Return.Baseline]
  {d : ProbeBudget} {m : Vec} {t : 𝓡}

namespace Dock
variable (e : d.Dock)

/-- Gradient of regular incidence at the stability probe. -/
def onset (t : 𝓡) := jacobianWithin univ
    (Slot.regField (e.background t)) (e.center t)

namespace Rig
variable {e} (r : e.Rig)
variable [VJet.ColFunctions]

omit [HarmonicTransfer.FarApart] in
lemma rebate_total (h : Parcel d m) (ht : t ∈ d.days)
    {y} (ink : send d m t = MovingDomain.freeze (r.F y) t) :
    d.total (d.rebate m) t = (e.onset t)ᵀ *ᵥ y := by
  have hv := e.station.velocity _ ht
  refine Eq.trans ?_ (Velocity.sample hv e.world.body_inset (h.slice ht) (h.compact ht) ?_ ?_)
  · apply congrArg spaceIntegral
    refine indicator_congr fun x _ => ?_
    rw [MovingDomain.freeze, rebate, Pi.sub_apply, ProbeBudget.turn, e.world.light_chart ht]
    rfl
  · exact show Moments.SamplesRegular _ _ (send _ _ _) from
      ink.symm ▸ r.lift.regular _ _ ht
  · by_cases hb : 1 ≤ t
    · exact .inr (show Moments.Silent _ (send _ _ _) from
        ink.symm ▸ r.lift.singular _ _ ht (trigger_one hb))
    exact .inl (ite_eq_right hb)

include r in
/-- Buy the regular incidence gradient through one time derivative,
by pricing the rebate on the unit profiles. -/
lemma onset : Post d.sundial 1 1 e.onset (d.tier.rate 4) := by
  refine Post.matrix_of (Post.pi (by ratify d.tier []) fun i => ?_)
  have a := r.blue.stock (norm_asymptoticUnitVec i).le
  have h := a.parcel
  have b := a.rebate
  refine ((e.world.post_total b.price b.parcel.inside).mono
    (by ratify d.tier [])).congr e.world.open_days.isOpen fun t ht => ?_
  rw [r.rebate_total h ht (r.blue.ink_direct ht (fun _ => asymptoticUnitVec i))]
  simp [asymptoticUnitVec]
  rfl

/-- Response of W on pulses made with the rig. Gives a stable ODE. -/
lemma response {y C} (p : e.Pulse (d.strike r.F y) C) (ht : t ∈ d.days) :
    d.total (d.gives (d.strike r.F y)) t = deriv y t + (e.onset t)ᵀ *ᵥ y t := by
  have pack := p.base.parcel
  have sum := total_add e.climate p.dot_stock.parcel p.base.rebate.parcel ht
  rw [rebate_eq, sum, r.rebate_total pack ht (r.blue.ink ht y),
    ← e.world.total_dot pack.reg pack.inside ht]
  refine congrArg (· + _) (Filter.EventuallyEq.deriv_eq ?_)
  refine Filter.eventuallyEq_of_mem (e.world.open_days.isOpen.mem_nhds ht) fun _ hu => ?_
  rw [← pack.total e.climate hu, r.blue.ink hu]
  exact (r.lift.regular _ _ hu).mean

end Rig
end Dock
end ProbeBudget

end

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
