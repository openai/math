module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Bleaching.PhysicalBoundsRead
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.TransportBoundsAndLocalization
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Closing the bleach bootstrap

Under loose diagnostics:

* Velocity prices (including strain relative to replay frame).
* Pay LP balance for full and stripped velocity.
* Propagate pilot and active (including tails) in replay coordinates.
* Propagate spectator, from the absolute start.
* Thus diagnostics are strict; finish by buffered continuity.
-/

open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

open Filter Set
open scoped Topology ContDiff FastVector

open Purify Purify.Executive Metric LP LocalizedVorticity.Lens

variable {K : Type} [RCLike K] {d : Rigging} {r : Slot d}

open scoped Prices

variable {f : Lamps r} {s : Stack K} {ν : K} {q v : VF K} {b t : ℝ}

/-- Additive component prices for velocity overlays. -/
structure Fee (r : Slot d) (t : ℝ) (w : R3 → V 3 K) (c : ℝ) : Prop where
  diff : Differentiable ℝ w
  speed (x) : ‖w x‖ ≤ c / d.p.V
  grad (x) : ‖fderiv ℝ w x‖ ≤ c
  bent (x) : ‖r.bwd t x‖ * ‖(fderiv ℝ w x).comp (r.fwd t x)‖ ≤ c
  park {x} : x ∈ r.park → ‖fderiv ℝ w x‖ ≤ c * d.p.V ^ (-0.4 : ℝ)

namespace Fee

variable {w w' : R3 → V 3 K} {c c' : ℝ}

lemma add (h : r.Fee t w c) (h' : r.Fee t w' c') : r.Fee t (w + w') (c + c') where
  diff := h.diff.add h'.diff
  speed x := by
    rw [add_div]
    exact (norm_add_le ..).trans (add_le_add (h.speed x) (h'.speed x))
  grad x := by
    rw [fderiv_add (h.diff x) (h'.diff x)]
    exact (norm_add_le ..).trans (add_le_add (h.grad x) (h'.grad x))
  bent x := by
    rw [fderiv_add (h.diff x) (h'.diff x), ContinuousLinearMap.add_comp]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (norm_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add (h.bent x) (h'.bent x)
  park {x} hx := by
    rw [fderiv_add (h.diff x) (h'.diff x), add_mul]
    exact (norm_add_le ..).trans (add_le_add (h.park hx) (h'.park hx))

lemma mono (h : r.Fee t w c) (le : c ≤ c') : r.Fee t w c' :=
  ⟨h.diff,
   fun x => (h.speed x).trans (div_le_div_of_nonneg_right le (by payfund [])),
   fun x => (h.grad x).trans le, fun x => (h.bent x).trans le,
   fun hx => (h.park hx).trans (mul_le_mul_of_nonneg_right le (by payfund []))⟩

end Fee

abbrev penny (p : TierBudgets) := p.T ^ (-0.95 : ℝ)
abbrev toll (p : TierBudgets) := p.T ^ (-0.9 : ℝ)

lemma Parked.fee [KernelTheory] {c : Cargo K} (a : r.Parked c t) {w}
    (g : r.Focus t w) : r.Fee t (c.u d.L t) (penny d.p) where
  diff := ((a.reg.w.biotSavart g.Lpos).contDiff (mem_singleton _)).differentiable (by decide)
  speed x := (a.speed x).trans (by payfund [])
  grad x := (a.grad x).trans (by payfund [])
  park {x} _ := (a.grad x).trans (by payfund [])
  bent x := by
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..)
      (norm_nonneg _)).trans ?_
    payfund [a.bent g x]

/-- Subtract active self advection. -/
abbrev strip (d : Rigging) (s : Stack K) (v : VF K) := v - s.A.u d.L

namespace Test

variable (h : r.Test f s ν q v b t)
include h

lemma mantle_fee : r.Fee t (q t) (penny d.p) := by
  have sl : SpatiallyPeriodic (1 : ℕ) d.L (q t) :=
    (h.runs.mantle.reg.slice _ h.time).of_le (by decide)
  have cost x := (sl.jetOn h.Lpos x trivial).weaken (h.runs.mantle.tight _ h.time)
  have grad x := (cost x).fderiv_le zero_lt_one le_rfl
  obtain ⟨_, g⟩ := h.eye
  refine ⟨sl.smooth.differentiable (by decide), fun x => ((cost x).norm_le.trans (by payfund [])),
    fun x => (grad x).trans (by payfund []), ?_, fun {_} _ => (grad _).trans (by payfund [])⟩
  intro x
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..)
    (norm_nonneg _)).trans ?_
  payfund [grad x, g.product x]

lemma strip_eq : overlay d (strip d s v) t = q t + s.S.u d.L t + s.P.u d.L t := by
  have := h.runs.velocity t h.time
  unfold overlay strip at *
  rw [Pi.sub_apply, sub_right_comm, this]
  abel

variable [KernelTheory] [SonarLaw d.p K]

lemma strip_fee : r.Fee t (overlay d (strip d s v) t) (toll d.p) := by
  rw [h.strip_eq]
  obtain ⟨_, g⟩ := h.eye
  exact ((h.mantle_fee.add (h.parked_spec.fee g)).add
    (h.parked_pilot.fee g)).mono (by payfund [])

lemma active_fee : r.Fee t (s.A.u d.L t) (penny d.p) := by
  have reg : CxPer 4 d.L (s.A.u d.L) (Icc r.a b) := h.runs.reg.A.w.biotSavart h.Lpos
  refine ⟨(reg.contDiff h.time).differentiable (by decide),
    fun x => (h.self_speed x).trans (by payfund []),
    fun x => (h.self_grad x).trans (by payfund []),
    ?_, fun hx => (h.self_far hx).trans (by payfund [])⟩
  intro x
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox h.Lpos x
  change ‖r.reed.C t x‖ * ‖(fderiv ℝ (s.A.u d.L t) x).comp (r.reed.B t x)‖ ≤ _
  rw [← (reg.per t h.time).fderiv.perShift x k,
    ← (h.tape.regC.per t h.now).perShift x k,
    ← (h.tape.regB.per t h.now).perShift x k]
  exact (h.bent_cost hk).trans (by payfund [])

lemma fee : r.Fee t (overlay d v t) (toll d.p) := by
  rw [h.runs.velocity t h.time]
  obtain ⟨_, g⟩ := h.eye
  exact (((h.mantle_fee.add h.active_fee).add (h.parked_spec.fee g)).add
    (h.parked_pilot.fee g)).mono (by payfund [])

end Test

/-! ## Motion-relative balance -/

abbrev draft (d : Rigging) (ν : K) (v : VF K) : LP.Air K :=
  Air.one d.p (fun _ => ν) v

private lemma slot_jac {w : R3 → V 3 K} (h : Differentiable ℝ w) (A : Mat 3 3) (x) :
    ‖jacobian w x * ofRealMat K A‖ ≤ 2 * ‖(fderiv ℝ w x).comp A‖ := by
  let φ := fun y => A y + x
  have hp : HasFDerivAt φ A 0 := A.hasFDerivAt.add_const x
  have hx : φ 0 = x := by simp [φ]
  have hh := norm_jacobian_le (fun y => w (φ y)) 0
  rw [jacobian_comp (h _) hp.differentiableAt, ← Function.comp_def w φ,
    ((h _).hasFDerivAt.comp 0 hp).fderiv,
    jacobian_eq_fderiv, hp.fderiv, hx] at hh
  exact hh

lemma Fee.balance (h : r.Fee t (overlay d v t) (toll d.p))
    (hr : r.Good) (ht : t ∈ r.c.I) (x) :
    BalanceAt d.p (arena d) (draft d ν v) r.reed t x where
  dual := r.bwd_mul_fwd t x
  grad i := by
    obtain ⟨_, g⟩ := hr.focus ht
    obtain ⟨l, n, j⟩ := g.stamp x
    have rel := replay_rel j.warp i
    rw [Motion.apply_symm_apply] at rel
    change ‖(replay _).C _ _ * _‖ * (d.p.V⁻¹ * _ + ‖overlay d v t x‖) ≤ _
    payfund [h.speed x, rel, j.costs, g.swept, g.ord]
  strain := by
    rw [mul_assoc]
    refine (norm_mul_le ..).trans ?_
    rw [norm_ofRealMat]
    exact (mul_le_mul_of_nonneg_left (slot_jac h.diff _ x) (norm_nonneg _)).trans
      (by payfund [h.bent x])
  strain' := by
    change ‖_ * jacobian 0 x * _‖ ≤ _
    rw [jacobian_op.zero, Pi.zero_apply, mul_zero, zero_mul, norm_zero]
    payfund []

/-! ## Common office for the whole drift or drift with Active part stripped -/

/-- Velocity budget also meaningful before this card. -/
structure Calm (d : Rigging) (v : VF K) (t : ℝ) : Prop where
  speed (x) : ‖overlay d v t x‖ ≤ toll d.p / d.p.V
  grad (x) : ‖fderiv ℝ (overlay d v t) x‖ ≤ toll d.p

lemma Fee.calm_view (h : r.Fee t (overlay d v t) (toll d.p)) : Calm d v t :=
  ⟨h.speed, h.grad⟩

lemma Calm.quiet (h : Calm d v t) (x) : QuietAt d.p (draft d ν v) t x := by
  have hi : imVec K (overlay d v t x) = imVec K (v t x) := by simp [overlay]
  exact ⟨(hi ▸ norm_imVec_le (overlay d v t x)).trans
    ((h.speed x).trans (by change _ ≤ d.p.V⁻¹ / _; payfund [])),
    norm_zero.le.trans (by change _ ≤ d.p.V⁻¹ / _; payfund [])⟩

lemma Calm.mild (h : Calm d v t) (x) : MildAt d.p (arena d) (draft d ν v) t x :=
  MildAt.of_small rfl ((h.speed x).trans (by payfund [])) ((h.grad x).trans (by payfund []))

variable {a : Segment}

/-- LP ambient setup when no frame specified. -/
structure Sea (d : Rigging) (a : Segment) (ν : K) (v : VF K) : Prop where
  office : Office d.p (arena d) a (draft d ν v)
  calm : ∀ t ∈ a.I, Calm d v t

lemma Trial.sea (h : r.Trial s ν q v b) (ha : a.Good) {w : VF K}
    (reg : CxRPer 4 d.L w a.I)
    (div : ∀ t ∈ a.I, coordDivergence (w t) = 0)
    (hc : ∀ t ∈ a.I, Calm d w t) :
    Sea d a ν w :=
  ⟨⟨ha, h.ok.arena a, Air.Good.one (reg.of_le (by decide))
    div (continuousOnR_of_continuousOn continuousOn_const) (fun _ _ => h.runs.viscosity)⟩, hc⟩

namespace Sea

variable (h : Sea d a ν v)
include h

lemma shade {χ} (hm : Mask (arena d) a χ)
    (hb : ∀ t ∈ a.I, ∀ x, ‖fderiv ℝ (χ t) x‖ ≤ d.p.V / d.p.tierBudget 159500) :
    Shade d.p (arena d) a (draft d ν v) χ := by
  refine ⟨hm, fun t ht x => affordable _ (norm_nonneg _) t x (by payfund [hb t ht x]) ?_⟩
  change _ * (d.p.V⁻¹ + ‖overlay d v t x‖) ≤ _
  payfund [hb t ht x, (h.calm t ht).speed x]

lemma cover {O I} (hc : Hood d.p (arena d) a (draft d ν v) O I 1) :
    Cover d.p (arena d) a (draft d ν v) O I :=
  hc.cover (by norm_num) fun t ht x _ => (h.calm t ht).quiet x

lemma unit : Cover d.p (arena d) a (draft d ν v) (fun _ _ => True) (fun _ _ => True) :=
  cover_unit fun t ht x => (h.calm t ht).quiet x

end Sea

/-- Prefix of current card and whole run, respectively. -/
abbrev leg (r : Slot d) (t : ℝ) : Segment := ⟨r.a, t⟩
abbrev trip (t : ℝ) : Segment := ⟨start, t⟩

/-- This card with the replay frame. -/
structure Ride (r : Slot d) (t : ℝ) (ν : K) (v : VF K) : Prop where
  sea : Sea d (r.leg t) ν v
  balance : ∀ u ∈ (r.leg t).I, ∀ x, BalanceAt d.p (arena d) (draft d ν v) r.reed u x

namespace Test
variable (h : r.Test f s ν q v b t)
include h

lemma trip_good : (trip t).Good :=
  ⟨(by norm_num [trip, start]), h.past.1, (h.span h.past).2.trans (by norm_num [release])⟩

lemma leg_good : (r.leg t).Good :=
  ⟨h.trip_good.lo.trans h.card.start_le, h.time.1, h.trip_good.hi⟩

lemma trip_sub : (trip t).I ⊆ Icc start b :=
  Icc_subset_Icc le_rfl h.time.2

lemma leg_sub : (r.leg t).I ⊆ Icc r.a b :=
  Icc_subset_Icc le_rfl h.time.2

lemma leg_in : (r.leg t).I ⊆ Icc start b :=
  Icc_subset_Icc h.card.start_le h.time.2

lemma active_reg [KernelTheory] : CxPer 4 d.L (s.A.u d.L) (r.leg t).I :=
  (h.runs.reg.A.w.biotSavart h.Lpos).mono h.leg_sub

variable [KernelTheory] [SonarLaw d.p K]

lemma sea_trip : Sea d (trip t) ν v := by
  refine h.sea h.trip_good (h.runs.velocity_reg.mono h.trip_sub)
    (fun u hu => h.runs.velocity_div u (h.trip_sub hu)) ?_
  intro u hu
  rcases lt_or_ge u r.a with lt | ge
  · rcases h.enter.prior with e | prior
    · exact (lt.not_ge (e.le.trans hu.1)).elim
    · have w := prior u ⟨hu.1, lt.le⟩
      exact ⟨w.sup, w.grad⟩
  · exact (h.back ⟨ge, hu.2⟩).fee.calm_view

lemma ride : r.Ride t ν v where
  sea := h.sea h.leg_good (h.runs.velocity_reg.mono h.leg_in)
    (fun u hu => h.runs.velocity_div u (h.leg_in hu)) (fun _ hu => (h.back hu).fee.calm_view)
  balance _ hu := (h.back hu).fee.balance h.toGood (h.back hu).now

lemma ride_strip : r.Ride t ν (strip d s v) where
  sea := by
    have reg := h.runs.velocity_reg.mono h.leg_in
    refine h.sea h.leg_good (reg.sub (h.active_reg.cxRPer h.Lpos isCompact_Icc) h.Lpos) ?_
      (fun _ hu => (h.back hu).strip_fee.calm_view)
    intro u hu
    have e : coordDivergence (s.A.u d.L u) = 0 :=
      coordDivergence_biotSavart
        ((h.runs.reg.A.w.contDiff (h.leg_sub hu)).of_le (by decide)) (.inl h.Lpos)
    funext x
    refine (coordDivergence_op.sub ((reg.slice u hu).smooth.differentiable (by decide) x)
      ((h.active_reg.contDiff hu).differentiable (by decide) x)).trans ?_
    rw [h.runs.velocity_div u (h.leg_in hu), e, sub_self]; rfl
  balance _ hu := (h.back hu).strip_fee.balance h.toGood (h.back hu).now

end Test

/-! ## Load manifests -/

abbrev Manifest (d : Rigging) (a : Segment) (ν : K) (v : VF K)
    (k : LP.Kind) (g G : LP.Field (k.E K)) : Prop :=
  (Load.one (k := k) g G).Good d.p (arena d) a (draft d ν v)

/-- LP both passengers of one cargo; w travels by full drift v,
m by the indicated drift (stripped for Active, full otherwise). -/
structure Routed (d : Rigging) (a : Segment) (ν : K) (v : VF K)
    (c : Cargo K) (drift force : VF K) : Prop where
  m : Manifest d a ν drift .impulse c.m force
  w : Manifest d a ν v .vorts c.w 0

private lemma book (hL : 0 < d.L) {c : Cargo K} {I} (sub : a.I ⊆ I)
    (hc : c.Reg 4 d.L I) (hi : ∀ u ∈ a.I, c.High u 4 (d.p.tierBudget 296000))
    {drift force} (hm : Impulses (fun _ => ν) drift force c.m I)
    (hw : VorticityEquation (fun _ => ν) v 0 c.w I) :
    Routed d a ν v c drift force := by
  refine ⟨Load.Good.one ((hc.m.mono sub).of_le (by decide)) ?_ (hm.mono sub),
    Load.Good.one ((hc.w.mono sub).of_le (by decide)) ?_ (hw.mono sub)⟩
  · intro _ u hu
    exact ((hc.m.slice _ (sub hu)).bcNorm_mono hL (by decide)).trans
      ((hi u hu).1.trans (by payfund []))
  · intro _ u hu
    exact ((hc.w.slice _ (sub hu)).bcNorm_mono hL (by decide)).trans
      ((hi u hu).2.trans (by payfund []))

namespace Test
variable (h : r.Test f s ν q v b t)
include h

lemma route_spec : Routed d (trip t) ν v s.S v 0 :=
  book h.Lpos h.trip_sub h.runs.spec_reg (fun _ hu => h.past_high hu)
    h.runs.spec.m h.runs.spec.w

lemma route_pilot : Routed d (r.leg t) ν v s.P v 0 :=
  book h.Lpos h.leg_sub h.runs.reg.P (fun _ hu => (h.back hu).high.P)
    h.runs.pilot.m h.runs.pilot.w

lemma route_active :
    Routed d (r.leg t) ν v s.A (strip d s v) (source d s) := by
  exact book h.Lpos h.leg_sub h.runs.reg.A (fun _ hu => (h.back hu).high.A)
    h.runs.active.m h.runs.active.w

end Test

variable {k : LP.Kind}

private lemma restrict_reed {p ℛ} {a a' : Segment} {w : Reed}
    (h : w.Good p ℛ a) (sub : a'.I ⊆ a.I) :
    w.Good p ℛ a' :=
  ⟨h.regB.mono sub, h.regC.mono sub, h.regρ.mono sub, h.eqB.mono sub, h.eqC.mono sub,
    h.smallB.restrict sub, h.smallC.restrict sub, fun _ ht => h.smallρ _ (sub ht)⟩

/-! ## Pilot & Active -/

abbrev eye (r : Slot d) (k : LP.Kind) (g : LP.Field (k.E K)) (t x) :=
  k.size r.reed t x (g t x)

/-- Source budget for one diagnostic; extra margin for the tail. -/
structure Fuel (r : Slot d) (t : ℝ) (u χ : LP.Field ℝ) (c e θ : ℝ) : Prop where
  live : ∀ z ∈ (r.leg t).I, ∀ x, u z x ≤ bid d.p c
  chill : ∀ z ∈ (r.leg t).I, ∀ x, χ z x < θ + 0.1 → u z x ≤ bid d.p e

namespace Test

variable (h : r.Test f s ν q v b t)
  {drift : VF K} (ride : r.Ride t ν drift) {g G : LP.Field (k.E K)}
  (load : Manifest d (r.leg t) ν drift k g G)
include h ride load

lemma price {O I} (cover : Cover d.p (arena d) (r.leg t) (draft d ν drift) O I)
    {c} (hc : (d.p.bond 155990)⁻¹ ≤ c)
    (hi : ∀ x, O r.a x → r.eye k g r.a x ≤ bid d.p c)
    (hf : ∀ z ∈ (r.leg t).I, ∀ x, O z x → r.eye k G z x ≤ bid d.p c) :
    ∀ x, I t x → r.eye k g t x ≤ c := by
  have sub : (r.leg t).I ⊆ r.session.I := h.leg_sub.trans h.part
  have gain : Gain d.p (r.leg t) k r.reed.ρ (fun _ => bid d.p c) :=
    Gain.const (.inl (fun _ _ => rfl)) (by payfund [hc])
  have cost := cover.framed ride.sea.office load (restrict_reed h.tape sub)
    (fun z hz x _ => ride.balance z hz x) gain
    (fun x hx => Load.one_boundIn (hi x hx))
    (fun z hz x hx => Load.one_forceIn (hf z hz x hx)) t ⟨h.time.1, le_rfl⟩
  exact fun x hx => (cost x hx).2.trans (by payfund [hc])

/-- Primed at entrance and sufficient fuel → diagnostic strict. -/
lemma paid {χ} (wick : r.Wick χ) {c e θ} (hθ : θ ≤ 0.8)
    (seed : Primed d.p (r.eye k g) χ c e r.a)
    (hf : r.Fuel t (r.eye k G) χ c e θ) :
    Alarm (r.eye k g) χ c e θ true t where
  live x := h.price ride load ride.sea.unit (seed.scale.1.trans seed.scale.2)
    (fun _ _ => seed.live _) (fun z hz y _ => hf.live z hz y) x trivial
  chill x hx := by
    have sub : (r.leg t).I ⊆ r.c.I := h.leg_sub.trans h.part
    have shade := ride.sea.shade (restrictMask wick.mask sub)
      (fun _ hz => wick.grad _ (sub hz))
    have cover := ride.sea.cover (shade.cold θ (θ + 0.1) (by linarith only))
    exact h.price ride load cover seed.scale.1
      (fun _ hy => seed.chill _ (hy.trans_le (by linarith only [hθ]))) hf.chill x hx

end Test

private lemma zero_cost (r : Slot d) (k : LP.Kind) (z x) : r.eye (K := K) k 0 z x = 0 := by
  cases k with
  | impulse => change ‖ofRealMat K _ 0‖ = _; simp
  | vorts => change ‖ofRealMat K _ 0‖ = _; simp
  | scalar => exact norm_zero

private lemma no_fuel {g : LP.Field (k.E K)} {χ c e θ}
    (seed : Primed d.p (r.eye k g) χ c e r.a) :
    r.Fuel t (r.eye (K := K) k 0) χ c e θ :=
  ⟨fun _ _ _ => (zero_cost ..).le.trans (by payfund [seed.scale]),
    fun _ _ _ _ => (zero_cost ..).le.trans (by payfund [seed.scale])⟩

namespace Test

variable [KernelTheory] [SonarLaw d.p K]

variable (h : r.Test f s ν q v b t)
include h

lemma signal {c : Cargo K} {drift force}
    (route : Routed d (r.leg t) ν v c drift force) (ride : r.Ride t ν drift)
    {χ} (wick : r.Wick χ) {a e} (seed : r.Seeded c χ a e)
    (hf : r.Fuel t (r.eye .impulse force) χ (red d a) (pale d e) 0.5) :
    r.Signal c χ a e true t :=
  ⟨h.paid ride route.m wick (by norm_num) seed.m hf,
   h.paid h.ride route.w wick le_rfl seed.w (no_fuel seed.w)⟩

lemma pilot : r.Signal s.P f.pilot (pilotCharge d.p) (pilotDust d.p) true t :=
  h.signal h.route_pilot h.ride f.wick_pilot (h.seed_pilot f) (no_fuel (h.seed_pilot f).m)

lemma active : r.Signal s.A f.active r.amp r.ε true t :=
  h.signal h.route_active h.ride_strip f.wick_active (h.seed_active f)
    ⟨fun _ hu => (h.back hu).source_live,
      fun _ hu _ hx => (h.back hu).source_chill (hx.le.trans (by norm_num))⟩

end Test

/-! ## Spectator

Here use the spectator torch from the start of purification. Where it's hot,
its tame frame suffices with constant rates: Storage doesn't compress.
-/

lemma Good.storage_rate (h : r.Good) {z} (hz : z ∈ full.I) :
    rate d.spec.R z = 0 := by
  have top : IsLocalMax d.W z := Eventually.of_forall fun y =>
    (h.ok.timing.cap_storage y).trans_eq (h.ok.timing.storage z hz.2).symm
  change rate d.W z = 0
  rw [rate, top.deriv_eq_zero, zero_div, zero_smul]

lemma Good.storage_gain (h : r.Good) {a : Segment} (sub : a.I ⊆ full.I)
    {c} (hc : (d.p.bond 156000)⁻¹ ≤ c) :
    Gain d.p a k (rate d.spec.R) (fun _ => c) :=
  Gain.const (.inl fun _ hz => h.storage_rate (sub hz)) hc

namespace Test

variable [KernelTheory] [SonarLaw d.p K]

variable (h : r.Test f s ν q v b t)
include h

lemma shade :
    Shade d.p (arena d) (trip t) (draft d ν v) d.sfire := by
  have sub : (trip t).I ⊆ full.I := h.trip_sub.trans h.span
  refine h.sea_trip.shade (restrictMask h.torch.mask sub) ?_
  intro u hu x
  refine (h.torch.grad _ (sub hu) x).trans ?_
  change _ * d.W u / _ ≤ _
  payfund [h.ok.spec_base, h.ok.timing.tune_storage.1, h.ok.timing.storage u (sub hu).2]

/-- Spectator propagation, using overheated LP for the tail and
sheltered (mild-frame) LP where warm. -/
lemma storage_alarm {g : LP.Field (k.E K)} (load : Manifest d (trip t) ν v k g 0)
    {c} (hc : frost d.p ≤ c)
    (hi : ∀ x, ‖g start x‖ ≤ c / d.p.Ts)
    (hz : ∀ x, d.sfire start x ≤ 0.99 → ‖g start x‖ ≤ 0) :
    Alarm (fun z x => ‖g z x‖) d.sfire c (frost d.p) 0.985 true t := by
  have sub : (trip t).I ⊆ full.I := h.trip_sub.trans h.span
  have ht : t ∈ (trip t).I := ⟨h.past.1, le_rfl⟩
  have sea := h.sea_trip
  have cold x (hx : d.sfire t x ≤ 0.985) : ‖g t x‖ ≤ frost d.p := by
    have cost := (sea.cover (h.shade.cold 0.985 0.99 (by norm_num))).overheated sea.office load
      (fun _ hu y _ => (sea.calm _ hu).mild y)
      (fun y hy => Load.one_bound ((hz y hy.le).trans (by payfund [])))
      (fun _ _ _ _ => Load.one_force (norm_zero.le.trans (by payfund []))) t ht x hx
    exact cost.2.trans (by payfund [])
  refine ⟨fun x => ?_, cold⟩
  rcases le_total (d.sfire t x) 0.985 with hx | hx
  · exact (cold x hx).trans hc
  obtain ⟨w, good, rate, tame⟩ := h.torch.moving
  have gain : Gain d.p (trip t) k w.ρ (fun _ => c / d.p.Ts) := by
    rw [rate]; exact h.storage_gain sub (by payfund [hc])
  have cost := (sea.cover (h.shade.warm 0.02 0.985 (by norm_num))).sheltered sea.office load
    (restrict_reed good sub)
    (fun _ hu y hy => tame _ (sub hu) y hy.le)
    (fun _ hu y _ => (sea.calm _ hu).mild y)
    gain (fun y _ => Load.one_bound (hi y))
    (fun _ _ _ _ => Load.one_force (norm_zero.le.trans (by payfund [hc]))) t ht x hx
  exact cost.2.trans (by payfund [hc])

lemma improve : r.Alert f s true t where
  m := h.storage_alarm h.route_spec.m (by payfund [])
    (fun x => (h.enter.origin.box x).1) (fun x hx => (h.enter.origin.exact x hx).1)
  w := h.storage_alarm h.route_spec.w (by payfund [])
    (fun x => (h.enter.origin.box x).2) (fun x hx => (h.enter.origin.exact x hx).2)
  active := h.active
  pilot := h.pilot

lemma storage : Storage d s.S v t where
  box x := ⟨h.improve.m.live x, h.improve.w.live x⟩
  tail x hx := ⟨h.improve.m.chill x hx, h.improve.w.chill x hx⟩
  sup := h.fee.speed
  grad := h.fee.grad
  parked x hx := (h.fee.park (h.hot_spec hx)).trans (by payfund [])

end Test

section Boot

variable [KernelTheory] [SonarLaw d.p K]

lemma Trial.tested (h : r.Trial s ν q v b) (f : Lamps r) (ht : t ∈ Icc r.a b) :
    r.Test f s ν q v b t := by
  have boot := h.buffer.boot (h.buffer.self h.first (h.seeded f))
    (fun _ hu good => Test.improve ⟨h, hu, good⟩)
  refine ⟨h, ht, fun u hu => ?_⟩
  have hu' : u ∈ Icc r.a b := ⟨hu.1, hu.2.trans ht.2⟩
  exact h.buffer.self hu' (boot u hu')

lemma Trial.leave (h : r.Trial s ν q v b) (ht : t ∈ Icc r.a b) : r.Leave s v t :=
  let tested := h.tested h.lamps.some ht
  tested.quit tested.storage

end Boot

variable [KernelTheory]

theorem bleach_law (p : TierBudgets)
    [SonarLaw p K] :
    Law p K where
  leave he _ hr _ _ _ _ _ e runs _ ht := by
    subst p; exact Trial.leave ⟨hr, e, runs⟩ ht

end VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

end

end OAI.MathematicalPhysics.NavierStokes
