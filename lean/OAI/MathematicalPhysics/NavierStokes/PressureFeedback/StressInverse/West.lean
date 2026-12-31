module

public import OAI.Analysis.AsymptoticField.Flow.TwoWay
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Rebate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Solver
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Linker.Step


open OAI.Analysis.AsymptoticField Flow
open SeparatedParameters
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

variable [Scale]

/-!
## Variation of constants and its prices
-/

section ODE

variable {c : MovingDomain.Clock} {H X : 𝓡 → AsymptoticMatrix3} {B G : ℝ}

/-- Picard iteration on one ray, for a small coefficient matrix. -/
private lemma picard (h : Fare H B) (hs : B < 1)
    (b : ∀ t ∈ MovingDomain.slit, ‖X t‖ ≤ G)
    (k : CTraj (fun t x => H t * x) X MovingDomain.slit) :
    Fare X G := by
  have init := b 0 MovingDomain.zero_mem_slit
  have hg := (norm_nonneg _).trans init
  have app (n : ℕ) : ∃ Y, Fare Y G ∧ ∀ t ∈ MovingDomain.slit, ‖X t - Y t‖ ≤ B ^ n * G := by
    induction n with
    | zero => exact ⟨0, (LineExtensionBound.zero _).mono hg,
      fun _ ht => by simpa using b _ ht⟩
    | succ n ih =>
      obtain ⟨Y, good, close⟩ := ih
      have u := (h.matMul good).mono (mul_le_of_le_one_left hg hs.le)
      refine ⟨_, ((LineExtensionBound.const _ _).mono init).add_same u.fare_primitive,
        fun t ht => ?_⟩
      have sub := MovingDomain.ordConnected_slit.uIcc_subset MovingDomain.zero_mem_slit ht
      have x := (h.ni.matMul k.ni).mono sub
      have y := u.ni.mono sub
      rw [← sub_sub,
        ← intervalIntegral_eq_sub_of_derivWithin MovingDomain.ordConnected_slit
          k.ni k.deriv MovingDomain.zero_mem_slit ht,
        ← intervalIntegral_sub x y]
      refine norm_intervalIntegral_le_short (x.sub y)
        (by simpa using MovingDomain.norm_le_of_slit ht) fun s hs => ?_
      rw [← mul_sub, pow_succ', mul_assoc]
      exact (norm_matMul_le ..).trans
        (mul_le_mul (h.bound (sub hs)) (close _ (sub hs)) (norm_nonneg _) h.nonneg)
  refine LineExtensionBound.of_approx fun ε hε => ?_
  obtain ⟨n, -, small⟩ := MovingDomain.exists_power_small h.nonneg hs G hε
  obtain ⟨Y, good, close⟩ := app n
  exact ⟨Y, good.mono (le_add_of_nonneg_right hε.le), fun _ ht => (close _ ht).trans small⟩

private lemma matrix_path
    (hc : c.OK) (h : MovingDomain.LineExtensionBound c H B) (hb : 1 ≤ B)
    (hs : ∀ t ∈ c.dom, c.span t * B < 1)
    (k : CTraj (fun t x => H t * x) X c.dom)
    (hg : 0 ≤ G) (b : ∀ t ∈ c.dom, ‖X t‖ ≤ G) :
    Post c 1 1 X (B * G) ∧
    ∀ t ∈ c.dom, dirDerivWithin univ 1 X t = H t * X t := by
  have o := hc.openRep.isOpen
  have der t ht := (k.deriv t ht).hasDerivAt (o.mem_nhds ht)
  have ln : MovingDomain.LineExtensionBound c X G := by
    refine .mk' hg k.ni fun {t w} r => ?_
    have hw := hc.norm_le r.mem (r.mem_dir hc.sheet)
    refine picard ((LineExtensionBound.const _ w).smul (h.fare r))
      ((mul_le_mul_of_nonneg_right hw h.nonneg).trans_lt (hs t r.mem))
      (fun _ ha => b _ (r.stays _ ha)) ⟨k.ni.comp (by fun_prop) r.stays, fun s ha => ?_⟩
    rw [smul_mul_assoc]
    exact ((der _ (r.stays s ha)).scomp s (dc_affine t w s)).hasDerivWithinAt
  have e t ht := (der t ht).deriv
  exact ⟨.of_deriv hc (ln.mono (by trop [hg, hb]))
    (((h.matMul ln).congr e).mono (one_mul _).symm.le),
    (MovingDomain.dirDerivWithin_deriv X).symm ▸ e⟩

end ODE

namespace ProbeBudget.Dock
variable [Params] [Return.Baseline] {d : ProbeBudget}

/-- Dual propagator T for the regular incidence gradient, and its inverse S. -/
structure Vessel (e : d.Dock) extends e.Rig where
  T : 𝓡 → AsymptoticMatrix3
  S : 𝓡 → AsymptoticMatrix3
  pair : ∀ t ∈ d.days, T t * S t = 1
  sail : Post d.sundial 1 1 T (d.tier.rate 5)
  stern : Post d.sundial 1 1 S (d.tier.rate 5)
  path : ∀ t ∈ d.days, dirDerivWithin univ 1 T t = -(e.onset t)ᵀ * T t

lemma vessel [HarmonicTransfer.FarApart] [Moments.MomentAPI]
    [VJet.ColFunctions] [NearlyInternal.ColKernelTheory] (e : d.Dock) :
    Nonempty e.Vessel := by
  obtain ⟨r⟩ := e.rig
  have h := r.onset
  have eq : (fun t x => e.onset t *ᵥ x) = clin (fun t =>
      Slot.regField (e.background t)) e.center := by
    funext t x
    rw [onset, jacobianWithin_mulVec, dirDerivWithin, fderivWithin_univ]
    rfl
  obtain ⟨F, R, k⟩ := fundamental h.loan.ni e.world.timing.days_ord
    e.world.timing.act_days (by rw [eq]; exact e.station.stable)
  have lo : 1 ≤ d.tier.rate 4 := by ratify d.tier []
  have small : ∀ t ∈ d.days, d.clock.span t * d.tier.rate 4 < 1 :=
    fun _ ht => by ratify d.tier [e.world.span ht.1]
  have hi := zero_le_one.trans e.station.prices.gt.le
  have stern := matrix_path e.world.day_clock h.loan lo small k.path hi k.bound
  have sail := matrix_path e.world.day_clock h.transpose.neg.loan lo small k.rev hi k.rev_bound
  have price : d.tier.rate 4 * d.tier.G ≤ d.tier.rate 5 := by ratify d.tier []
  exact ⟨⟨r, _, _, k.inv, sail.1.mono price, stern.1.transpose.mono price, sail.2⟩⟩

namespace Vessel

variable {e : d.Dock} (v : e.Vessel)

/-- Travel by impulse, producing total `f` via the ODE.
Always integrate starting at activation, to make a late impulse. -/
def course (f : 𝓡 → AsymptoticVector3) (t : 𝓡) :=
  v.T t *ᵥ intervalIntegral d.act t (fun s => v.S s *ᵥ f s)

variable {f : 𝓡 → AsymptoticVector3}

lemma course_zero {t} (hf : ∀ s ∈ uIcc d.act t, f s = 0) : v.course f t = 0 := by
  rw [course, intervalIntegral_eq_zero_of_uIcc (fun _ hs => by rw [hf _ hs, Matrix.mulVec_zero]),
    Matrix.mulVec_zero]

variable [HarmonicTransfer.FarApart]

/-- Pay a draft's total by a late impulse. -/
def voyage (m : Vec) := d.strike v.F (v.course (d.total m))

variable {m : Vec} {C : ℝ}

lemma stalled (h : e.Draft m C) {t} (ht : t ∈ d.days)
    (hz : t ∉ d.late ∨ (d.Quiet m ∧ t < 1)) : v.course (d.total m) t = 0 := by
  refine v.course_zero fun s hs => ?_
  have hm := e.world.timing.days_ord.uIcc_subset e.world.timing.act_days ht hs
  -- Total vanishes: a nonzero value would require a late s, so in particular s ≤ t.
  rw [total, ← spaceIntegral_zero]
  refine congrArg spaceIntegral (funext fun x => indicator_apply_eq_zero.mpr fun hx => ?_)
  by_contra ne
  have p : (s, x) ∈ d.yard := ⟨hm, hx⟩
  have late := (h.inside p ne).1
  have le := (le_max_iff.mp hs.2).resolve_left fun k => Climate.before_act k late
  obtain ⟨q, he⟩ := hz.resolve_left (not_not.mpr (late_upper le late))
  exact ne (q _ (e.world.yard_sub p) (le.trans_lt he))

lemma quiet (h : e.Draft m C) (q : d.Quiet m) : d.Quiet (v.voyage m) :=
  strike_quiet fun _ ht he => v.stalled h ht (.inr ⟨q, he⟩)

variable [VJet.ColFunctions] [NearlyInternal.ColKernelTheory]

/-- Transport an integrated source (arbitrary integration constant).
For billing the second derivative, invoke the transport equation just derived. -/
lemma tack (h : Post d.sundial 1 d.tier.flick f C)
    {y} (hy : Post d.sundial 1 1 y (d.tier.rate 5 * C))
    (hd : EqOn (dirDerivWithin univ 1 y) (fun t => v.S t *ᵥ f t) d.days) :
    let z := fun t => v.T t *ᵥ y t
    Courier d.sundial 1 d.tier.flick z (d.tier.rate 6 * C) ∧
    ∀ t ∈ d.days, deriv z t + (e.onset t)ᵀ *ᵥ z t = f t := by
  intro z
  have eqn t (ht : t ∈ d.days) : dirDerivWithin univ 1 z t = f t - (e.onset t)ᵀ *ᵥ z t := by
    rw [show dirDerivWithin univ 1 z t = _ from ((v.sail.cdAt ht).mulVec (hy.cdAt ht)).eqn,
      hd ht, Matrix.mulVec_mulVec, v.pair t ht, Matrix.one_mulVec,
      v.path t ht, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec]
    exact neg_add_eq_sub ..
  have p := v.sail.mulVec hy
  have q := h.sub ((v.onset.transpose.mulVec p).rate (by ratify d.tier []))
  refine ⟨⟨p.mono (by ratify d.tier [h.nonneg]),
    (q.congr e.world.open_days.isOpen eqn).mono (by ratify d.tier [h.nonneg])⟩,
    fun t ht => by rw [← MovingDomain.dirDerivWithin_deriv, eqn t ht, sub_add_cancel]⟩

lemma course_law (h : Post d.sundial 1 d.tier.flick f C) :
    Courier d.sundial 1 d.tier.flick (v.course f) (d.tier.rate 6 * C) ∧
    ∀ t ∈ d.days, deriv (v.course f) t + (e.onset t)ᵀ *ᵥ v.course f t = f t := by
  let k := e.world.timing
  obtain ⟨y, hd⟩ := Linker.post_primitive e.world.day_clock k.days_ord
    (fun _ ht => k.norm ht.1) k.act_days (v.stern.loan.mulVec h.loan)
  exact v.tack h y hd

lemma pulse (h : e.Draft m C) : e.Pulse (v.voyage m) (d.tier.rate 7 * C) := by
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_right h.loan.nonneg d.tier.H_pos
  have k := v.blue.pulse (v.course_law h.post).1
    (fun _ ht he => v.stalled h ht (.inl he))
  exact ⟨k.toCourier.mono (by ratify d.tier [hc]), k.inside⟩

lemma match_total (h : e.Draft m C) :
    EqOn (d.total m) (d.total (d.gives (v.voyage m))) d.days :=
  fun _ ht => ((v.response (v.pulse h) ht).trans ((v.course_law h.post).2 _ ht)).symm

end Vessel
end ProbeBudget.Dock

/-!
## The exterior wind feed

Linear integral of the singular incident wrench. Its spatial
integral only needs to be correct on winds after startup.
Accordingly we extend the integral linearly and only use its price on muted inputs.

Conversely a fixed input vector x at the base of the propagator
contributes, with the cavity cutoff, an outgoing exposure at t
(`echo`). The cutoff is one throughout t ≥ 1 and makes the
propagated signal admissible as a late impulse.
-/

section Feed

lemma integral_extension :
    ∃ L : (AsymptoticVector3 → AsymptoticVector3) →ₗ[𝓡] AsymptoticVector3,
      ∀ f, Spaceable f → L f = spaceIntegral f := by
  let P : Submodule 𝓡 (AsymptoticVector3 → AsymptoticVector3) :=
    { carrier := {f | Spaceable f}
      zero_mem' := Spaceable.zero
      add_mem' := fun h k => Spaceable.add h k
      smul_mem' := fun _ _ h => Spaceable.smul_left h (.const _) }
  let i : P →ₗ[𝓡] AsymptoticVector3 :=
    { toFun := fun f => spaceIntegral f.val
      map_add' := fun f g => spaceIntegral_add f.property g.property
      map_smul' := fun c f => spaceIntegral_smul f.property c }
  obtain ⟨L, h⟩ := i.exists_extend
  exact ⟨L, fun f hf => LinearMap.congr_fun h ⟨f, hf⟩⟩

open Ports Linker

variable [Params] [Return.Baseline] {d : ProbeBudget}
namespace ProbeBudget.Dock.Vessel
variable {e : d.Dock} (v : e.Vessel)

/-- Back through the propagator, integrate the wrench.
The algebraic extension merely lets us use the history solver's
requirement of additivity even at times when it sees only zero input. -/
def feed (t : 𝓡) (x : Ports.Jet) :=
  v.S t *ᵥ integral_extension.choose
    (send d (d.turn (d.gust (fun _ => x))) t)

lemma feeding {h} (a : Parcel d (d.turn (d.gust h))) {t} (ht : t ∈ d.days) :
    v.feed t (h t) = v.S t *ᵥ d.total (d.turn (d.gust h)) t := by
  exact congrArg (v.S t *ᵥ ·)
    ((integral_extension.choose_spec _ (a.spaceable e.climate ht)).trans (a.total e.climate ht))

lemma feed_add [VJet.ColFunctions] (t x y) : v.feed t (x + y) = v.feed t x + v.feed t y := by
  have a : d.turn (d.gust (fun _ => x + y)) =
      d.turn (d.gust (fun _ => x)) + d.turn (d.gust (fun _ => y)) := by
    funext p
    simp only [ProbeBudget.turn, gust,
      Slot.singFieldR_add, Pi.add_apply, Matrix.mulVec_add]
  simp only [feed]
  rw [a, Pi.add_def, send_add, map_add, Matrix.mulVec_add]

variable [HarmonicTransfer.FarApart]

open Slot

lemma feed_price [HarmCol] {A h} (hh : MovingDomain.LineExtensionBound d.dial.clock h A)
    (hm : Mute h (Slot.phi startup)) :
    MovingDomain.LineExtensionBound d.dial.clock (fun t => v.feed t (h t)) (d.tier.rate 8 * A) := by
  let w := e.world
  have p := (w.skew_post.loan.mulVec (w.gust hh hm)).restrict w.journal_sub
  have a : Parcel d (d.turn (d.gust h)) :=
    pack_parcel e.climate e.station.core_subset p (e.turn_area _)
  have loan := (v.stern.loan.mulVec (w.lineExtensionBound_total p a.inside)).congr
    (fun _ ht => v.feeding a ht)
  have zero t (ht : t ∈ hours ∩ Iio 1) : v.feed t (h t) = 0 := by
    have lo : 1 ≤ Slot.phi startup := Slot.phi_zero.symm.trans_le (Slot.phi_mono startup_pos.le)
    rw [hm _ ht.1 ((le_of_lt ht.2).trans lo)]
    simpa using v.feed_add t 0 0
  have cut {t} (ht : t ∈ hours) (he : t ∉ d.days) : t ∈ hours ∩ Iio 1 :=
    ⟨ht, lt_of_not_ge fun k => he (w.timing.exposed ⟨ht, .inl k⟩)⟩
  have ok := w.timing.dial.clock
  refine Loan.of_mute ok w.day_clock (loan.mono (by ratify d.tier [hh.nonneg])) ?_
    fun _ ht he => zero _ (cut ht he)
  exact ((loan.reg w.day_clock.sheet).union ((RegularOn.const 0).congr fun _ ht => zero _ ht)
    w.open_days (ok.openRep.inter (.Iio _))).ni.mono fun _ ht =>
      or_iff_not_imp_left.mpr (cut ht)

lemma follow {h A} (a : e.Draft (d.turn (d.gust h)) A) (q : d.Quiet (d.turn (d.gust h)))
    {t} (ht : t ∈ d.days) :
    cutoff t • (v.T t *ᵥ intervalIntegral d.act t (fun s => v.feed s (h s))) =
      v.course (d.total (d.turn (d.gust h))) t := by
  let k := e.world.timing
  have sub := k.days_ord.uIcc_subset k.act_days ht
  rw [intervalIntegral_congr (fun _ hs => v.feeding a.parcel (sub hs))]
  change cutoff t • v.course _ t = _
  rcases lt_or_ge t 1 with he | he
  · rw [v.stalled a ht (.inr ⟨q, he⟩), smul_zero]
  · rw [cutoff_on (trigger_one he), one_smul]

end ProbeBudget.Dock.Vessel

namespace ProbeBudget
open Repinning

omit [Return.Baseline] in
lemma Climate.beam_smul [NearlyInternal.ColKernelTheory] (c : d.Climate) {f}
    (hf : Source d.D d.K f) (t) (a : 𝓡) :
    Repinning.beam .leray d.D d.Y (a • f) t = a • Repinning.beam .leray d.D d.Y f t := by
  rw [c.beam, c.beam, show MovingDomain.freeze (a • f) t =
    (fun x => a • MovingDomain.freeze f t x) from rfl, MovingDomain.put_smul]
  exact NearlyInternal.cLeray_op.smul a (hf.regular_put c.move c.layout.inlage t)
    (hf.supp_put c.move c.layout.inlage t)

lemma charge_smul [NearlyInternal.ColKernelTheory]
    [HarmFrame] (w : d.World) {m} (hm : Source d.D d.K m)
    (a : 𝓡) : d.charge (a • m) = a • d.charge m := by
  rw [charge, charge, exportWind, exportWind, ← emit_smul (hm.visible w.move w.layout.inlage _)]
  apply congrArg emit
  funext t
  rw [Pi.smul_apply, expose, expose, w.beam_smul hm]
  exact smul_comm ..

lemma out_congr (w : d.World) {m n : Vec} {t}
    (h : ∀ x, m (t, x) = n (t, x)) (ht : t ∈ hours) :
    (d.charge m).2.1 t = (d.charge n).2.1 t := by
  change hours.indicator (fun s => Repinning.send (d.exportWind m s)) t =
    hours.indicator (fun s => Repinning.send (d.exportWind n s)) t
  rw [indicator_of_mem ht, indicator_of_mem ht, exportWind, exportWind, expose, expose,
    w.beam, w.beam, show MovingDomain.freeze m t = MovingDomain.freeze n t from funext h]

namespace Dock.Vessel
variable {e : d.Dock} (v : e.Vessel)

def paddle (x : AsymptoticVector3) : Vec :=
  d.strike v.F (fun t => cutoff t • (v.T t *ᵥ x))

lemma paddle_linear : IsLinearMap 𝓡 v.paddle :=
  let atLabel (p : ST) : AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3 :=
    LinearMap.proj (p.1, d.Y p) ∘ₗ v.F ∘ₗ (cutoff p.1 • (v.T p.1).mulVecLin)
  ((restrictLinear d.yard).toLinearMap.comp (LinearMap.pi atLabel)).isLinear

def echo (t : 𝓡) (x : AsymptoticVector3) :=
  (d.charge (v.paddle x)).2.1 t

variable [HarmonicTransfer.FarApart]

lemma echo_eq {h A} (a : e.Draft (d.turn (d.gust h)) A) (q : d.Quiet (d.turn (d.gust h)))
    {t} (ht : t ∈ hours) :
    v.echo t (intervalIntegral d.act t (fun s => v.feed s (h s))) =
      (d.charge (v.voyage (d.turn (d.gust h)))).2.1 t := by
  refine out_congr e.world (fun x => ?_) ht
  unfold paddle voyage strike
  simp only [indicator]
  split
  · rename_i hx
    rw [v.follow a q hx.1]
  · rfl

variable [NearlyInternal.ColKernelTheory] [HarmCol]

lemma stroke (x) :
    e.Pulse (v.paddle x)
      (d.tier.G ^ 2 * (d.tier.rate 6 * ‖x‖) * d.tier.rate 3) := by
  have le : 1 ≤ d.tier.flick := by ratify d.tier []
  have k := v.tack (f := fun _ => 0) (Post.zero.mono (norm_nonneg x))
    ((Post.const x).mono (by ratify d.tier []))
    (fun _ _ => by simp only [Matrix.mulVec_zero, dirDerivWithin_const])
  refine v.blue.pulse ((e.courier.rate le).smul k.1 e.world.open_days.isOpen le)
    fun t ht he => ?_
  rw [e.cutoff_zero ht (fun h => he (e.world.timing.exposed_late h)), zero_smul]

variable [HarmFrame]

lemma echo_linear (t) : IsLinearMap 𝓡 (v.echo t) := by
  have src x : Source d.D d.K (v.paddle x) := ((v.stroke x).negative.reserve e.climate).1
  constructor
  · intro x y
    rw [echo, v.paddle_linear.map_add, show d.charge _ = _ from (src x).charge_add (src y)
      e.world.move e.world.layout.inlage d.fade]
    rfl
  · intro a x
    rw [echo, v.paddle_linear.map_smul, charge_smul e.world (src x)]
    rfl

lemma feedback [Exposures] :
    Feedback d.dial v.feed v.echo (d.tier.rate 8) := by
  have ok := e.world.timing.dial.clock
  have k (x) (hx : ‖x‖ ≤ 1) :
      Post d.dial.clock 1 1 (fun t => v.echo t x) (d.tier.rate 8) :=
    (Post.of_pathExtensionBound ok ((v.stroke x).negative.exposed e.world).cash.j).mono
      (by ratify d.tier [hx])
  exact ⟨by ratify d.tier [], fun t _ => v.feed_add t, fun t _ => (v.echo_linear t).map_add,
    v.feed_price, fun h _ => (h.moving_of_linear (fun t _ => v.echo_linear t)
      (fun x hx => (k x hx).loan)).mono (mul_comm ..).le,
    fun h _ => ((Post.of_pathExtensionBound ok h).linear
      (fun t => v.echo_linear t) k).hist.mono (mul_comm ..).le⟩

end Dock.Vessel
end ProbeBudget

end Feed

/-!
## Closing the exterior channel

A draft's total can be matched by an impulse voyage, and then
its raw receipt balances the outgoing exposure: for late impulses
there is no launch bill, and for impulses made with the triggered
lift there is no incoming bill. This leaves only the exterior channel.

That channel is itself sold: responding to its jet with the singular
incident, the raw receipt due is that of a draft. Thus we need to pay
for its outgoing exposure as well as the jet readback. But this
whole loop is of the form handled by the exterior feedback solver.
Once sold, the channel is eliminated and we can sell raw drafts.

Finally apply the same accounting to cloak impulses to buy the
incoming channel on arbitrary smooth enough signals.
-/

open Ports

lemma feedback_bill [Params] {j m q e : Line}
    (trim : hours.indicator j = j) (cut : hours.indicator q = q)
    (eqn : ∀ t ∈ hours, j t = q t + e t + m t) :
    j - hours.indicator m = q + hours.indicator e := by
  rw [← trim, ← cut, ← indicator_add', ← indicator_sub']
  exact indicator_congr fun t ht => sub_eq_iff_eq_add.mpr (eqn t ht)

namespace ProbeBudget.Broker
open Repinning

variable [Params] [Return.Baseline] {d : ProbeBudget} {e : d.Dock}
  {G : Type} [AddCommGroup G] (b : d.Broker G) (v : e.Vessel)

lemma raw_neg {f} (hf : RegularOn f d.D) : b.raw (-f) = -b.raw f := by
  rw [raw, b.office.raw_neg hf, map_neg, ← raw]

variable [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory] [Moments.CompactAPI]

lemma mate {u} (stamp : d.Stamp e.core u)
    {f g} (h : e.Draft f d.tier.closing) (k : e.Draft g d.tier.closing)
    (tie : EqOn (d.total f) (d.total g) d.days) :
    b.raw f = b.raw g := by
  have j := h.sub k
  have mean t (ht : t ∈ d.days) : d.total (f - g) t = 0 := by
    have r := total_add e.climate j.parcel k.parcel ht
    rw [sub_add_cancel, tie ht] at r
    exact add_right_cancel (r.symm.trans (zero_add _).symm)
  obtain ⟨_, _, _, hy, hS, hE, eqn⟩ := Linker.delivery
    b.world b.office b.bonus e.station stamp j.early j.toLetter mean
  have sale := congrArg b.get eqn
  rw [map_add, map_sub, b.order hS, b.rough hE, b.pose hy, sub_zero, add_zero] at sale
  rw [← sub_eq_zero, ← b.raw_sub h.reg k.reg]; exact sale

variable [AwakeAPI] [HarmFrame] [Exposures]
  [HarmCol] [HarmMomentTheory]

lemma voyage {m C} (h : e.Draft m C) (pay : C ≤ d.tier.storm 80)
    (low : C ≤ d.tier.mist 80 ∨ d.Quiet m) :
    b.raw m = b.outward (d.charge (v.voyage m)).2.1 := by
  have p := v.pulse h
  obtain ⟨_, s⟩ := v.stamp
  have nop : (d.charge (v.voyage m)).1 = 0 := v.inward_zero _
  rw [b.mate s (h.mono (by ratify d.tier [pay]))
    (p.gives.mono (by ratify d.tier [pay])) (v.match_total h),
    b.pulse p (by ratify d.tier [pay]) (low.imp (fun c => by ratify d.tier [c]) (v.quiet h)),
    nop, map_zero, zero_add]

variable [HarmColShift]
include v

/-- Pay arbitrary exterior jet by matching the bill of a jet incident. -/
lemma west {j₀ : Line} (fee : MovingDomain.PathExtensionBound d.dial.clock j₀ (d.tier.storm 60))
    (mute : Mute j₀ startup) (trim : hours.indicator j₀ = j₀) :
    b.outward j₀ = 0 := by
  have k := e.world.timing
  have start : d.act ∈ hours ∩ Iic 1 :=
    ⟨k.hours k.act_days.1, k.endAct.trans (by norm_num)⟩
  obtain ⟨j, f, z, tj, eqn⟩ := v.feedback.solve start k.dial
    ⟨le_rfl, startup_lt_last.le⟩ fee mute
  have p := f.mono (B := d.tier.storm 61) (by rw [Real.log_exp]; ratify d.tier [])
  let m := d.turn (d.gale j)
  let out := (d.charge (v.voyage m)).2.1
  have late := k.exposed_late ExposureLaw.one
  have a : e.Draft m (d.tier.storm 62) :=
    (e.turn (e.world.gale p z) (fun _ _ he =>
      d.gale_before _ (lt_of_not_ge fun g => he (late_upper g late)))).mono (by ratify d.tier [])
  have q : d.Quiet m := fun _ _ h => by unfold m; rw [turn, d.gale_before _ h, Matrix.mulVec_zero]
  have val : b.raw m = b.outward out :=
    b.voyage v a (by ratify d.tier []) (.inr q)
  have cut : hours.indicator out = out :=
    congrArg (fun x => x.2.1) (((v.pulse a).negative.exposed e.world).cash.trim)
  -- Feedback exactly charges the voyage surplus
  have pay : j - hours.indicator (Ports.outward j) = j₀ + out := by
    rw [← cut]
    refine feedback_bill tj trim fun t ht => ?_
    rw [eqn t ht, v.echo_eq a q ht, add_right_comm]
  have sale := b.gale_sale (p.mono (by ratify d.tier [])) tj z
  rw [pay, b.raw_neg a.reg, val, map_add, add_comm _ (b.outward out),
    ← add_assoc, neg_add_cancel, zero_add] at sale
  exact sale

variable {m : Vec} {C : ℝ}

lemma export_sale {J} (h : d.Negative True J C m) (pay : C ≤ d.tier.storm 55) :
    b.outward (d.charge m).2.1 = 0 := by
  have k := (h.exposed b.world).cash
  exact b.west v (k.j.mono (by ratify d.tier [pay])) k.mute
    (congrArg (fun x => x.2.1) k.trim)

lemma draft_sale (h : e.Draft m C) (pay : C ≤ d.tier.storm 50)
    (low : C ≤ d.tier.mist 78 ∨ d.Quiet m) :
    b.raw m = 0 :=
  (b.voyage v h (by ratify d.tier [pay]) (low.imp_left fun c => by ratify d.tier [c])).trans
    (b.export_sale v (v.pulse h).negative (by ratify d.tier [pay]))

lemma send_sale (p : e.Pulse m C) (pay : C ≤ d.tier.storm 45)
    (low : C ≤ d.tier.mist 75 ∨ d.Quiet m) :
    b.inward (d.charge m).1 = 0 := by
  have k := b.draft_sale v p.gives (by ratify d.tier [pay])
    (low.imp (fun c => by ratify d.tier [c]) (fun q => q.gives e.climate))
  rwa [b.pulse p (by ratify d.tier [pay]) (low.imp_left fun c => by ratify d.tier [c]),
    b.export_sale v p.negative (by ratify d.tier [pay]), add_zero] at k

variable [Moments.MomentAPI]

lemma east {y : Line} (hy : Courier d.lens 1 d.tier.flick y C)
    (pay : C ≤ d.tier.storm 40)
    (low : C ≤ d.tier.mist 70 ∨ (∀ t ∈ exposure, t < 1 → y t = 0)) :
    b.inward (hours.indicator (fun t => y (Slot.phi t))) = 0 := by
  obtain ⟨_, p, h, q⟩ := e.cloak hy
  rw [← h]
  exact b.send_sale v p (by ratify d.tier [pay]) (low.imp (fun c => by ratify d.tier [c]) q)

end ProbeBudget.Broker

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
