module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Audit.Link
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Link
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Tangent
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.SoftInterpolationAndIntegration
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Gust
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices

/-!
# Variation calls; completion of the solver

Use the tangent reactor.

* Coarse first and second: with launch prices (`Register.Stock`) and load
  prices (`Rider`). Open second after first; there is room for even
  naive derivative losses. We also solve with a restart, after
  observing a small first variation; key initial step is
  **interpolation** at restart, before this new call.
* Sharp first: use a Leray projection estimate for the launch,
  then track a momentum on the returned solution. We also need
  this momentum to solve the nominal equation with **priced
  residual** (`Rigorous`). For a proxy wind we instead need a
  `Loaded` test. For the latter we reuse estimates even for
  measurable histories, hence the import from Exact
  (these estimates are upstream logically; see there).
* `solverLawTheory` completes the solver output, validating
  on both levels, for downstream use (VX; Exact).
-/

open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ChamberPackets.RN
open VX Set Hall Kit Zone Finish Bridge Chamber
open scoped FastNormed FastVector FastPacket

section

variable [Hall]

/-! ## Entry and coarse estimates -/

lemma rider {a} (ha : Rider sched c f a) : Mellow sched a :=
  model.mellow ha.toClean

lemma scaled_seal {u} (h : Entry.Seal c u) (r : ℝ) (I) :
    Seed I (fixed (r • u)) :=
  ⟨(Seed.seal h I).good.const_smul _, fun _ =>
    show coordDivergence (r • u) = _ by rw [coordDivergence_op.const_smul_pi, h.div, smul_zero],
    .const _ _⟩

variable [Kit]

section

variable [Bridge]

namespace Paid

variable {k : ℕ} {s s' : Pass} {A B : ℝ} {u : Wind}

/-- Vortex velocity contribution from changing a vorticity. -/
lemma reply (hu : Paid plain k s rim u A) (hs : mark 6 ≤ s) (gp : Gap s s')
    (hk : k ≤ 300 := by decide) :
    Paid plain k s' free (σ • vortexX X u) (p.a 890 * A) :=
  (((speed_price s').scaled.order hu.rank).smul
    (((host.spot.slot hs).order hk).velocity hu.widen gp).base).weaken (by spend [hu.nonneg])

lemma diffuse {a} (hv : Paid plain k s free (visc sched a) A)
    (hu : Paid plain (k+1) s rim u B) (hs : mark 6 ≤ s)
    (hk : k+1 ≤ 300 := by decide) :
    Paid plain k s rim (diffuse sched X a u) (p.a 895 * p.V * A * B) :=
  (hv.smul (((basin.slot hs).order hk).tension_cost hu)).weaken (by spend [hv.nonneg, hu.nonneg])

end Paid

namespace Tangent

variable {s s' : Pass} {b : Fare} {v C l θ z q : Wind} {a : Chamber.Load} {d : ℝ}

/-- A simple way to make a request. -/
lemma Request.easy (b : Fare) (hd : d ∈ sched.I) (hs : mark 6 ≤ s) (gp : Gap s s')
    (drift : Drift X v) (seed : Seed (Icc d sched.b) l)
    (hv : Paid plain (b.k+2) s free v b.r) (hl : Paid plain (b.k+2) s rim l b.r)
    (hc : Paid plain b.k s rim C ((W ^ 400)⁻¹ * b.r)) :
    Request b s' d v C l :=
  ⟨hd, hs.trans gp.le, drift, seed, (hl.down.slot gp.le).weaken (by spend []),
    ((hv.slot gp.le).add (hl.reply hs gp b.room)).weaken (by spend []),
    hc.slot gp.le⟩

/-! ## Conversion: first variation -/

-- External velocity and forcing, setting up flux₁ for a
-- first variation at load `a` via a tangent call.
def jetVel (a) := velocity sched X η a
def jetForce (a) := -diffuse sched X a η

lemma jet_drift (ha : Mellow sched a) : Drift X (jetVel a) :=
  moves.drift_vel fluid.light ha

lemma Answer.first (h : Answer b s d (jetVel a) (jetForce a) l z q θ) :
    First sched c (Icc d sched.b) X η loads.A a θ := by
  rw [First, flux₁, sub_eq_add_neg (drive _ _ _)]
  exact h.evolves

lemma jet_external {A B} (hh : Sky a.H A)
    (hs : Paid plain 300 (mark 7) free (speed sched a) B) :
    Paid plain 300 (mark 7) free (jetVel a) (p.a 894 * (A + B)) := by
  have gp := mark_gap 6 7
  exact ((host.spot.sky hh gp).base.add
    (hs.smul (host.spot.velocity fluid.widen gp).base)).weaken (by spend [hh.low, hs.nonneg])

lemma jet_forcing {A} (hv : Paid plain 299 (mark 6) free (visc sched a) A) :
    Paid plain 299 (mark 6) rim (jetForce a) (p.a 896 * p.V * A) :=
  (hv.diffuse fluid le_rfl).neg.weaken (by spend [hv.nonneg])

lemma jet_zero : jetVel 0 = 0 ∧ jetForce 0 = 0 := by
  constructor
  · change (0 : Wind) + (0 : Scalar) • _ = _
    rw [zero_smul, add_zero]
  · change -((0 : Scalar) • (_ : Wind)) = _
    rw [zero_smul, neg_zero]

end Tangent

namespace Coarse

open Tangent

/-! ## Rider prices -/

variable {a : Chamber.Load}

omit [Bridge] [Kit] in
lemma rider_speed (ha : Rider sched c f a) (s) :
    Paid plain 379 s free (speed sched a) (p.a 881 * p.big 928.2) :=
  (speed_cost (rider ha) ha.speed s).base

omit [Bridge] [Kit] in
lemma rider_visc (ha : Rider sched c f a) (s) :
    Paid plain 379 s free (visc sched a) (p.a 881 * p.big 928.2) :=
  (visc_cost (rider ha) ha.visc s).base

lemma rider_field (ha : Rider sched c f a) :
    Paid plain 300 (mark 7) free (jetVel a) (p.big 928.21) :=
  (jet_external (A := p.big 928.2) ⟨by spend [], by spend [], ha.reg.ambient, _, ha.ambient⟩
    ((rider_speed ha _).level 300)).weaken (by spend [])

lemma rider_forcing (ha : Rider sched c f a) :
    Paid plain 299 (mark 6) rim (jetForce a) (p.big 928.21) :=
  (jet_forcing ((rider_visc ha _).level 299)).weaken (by spend [])

omit [Kit] [Bridge] in
lemma stock {u} (hu : Entry.Register.Stock c u) :
    Paid plain 350 (mark 2) rim (fixed u) (p.big 928.1) :=
  register_cost hu.cost hu.compact

/-! ## First call -/

/-- First variation and cost. -/
structure RiderOne (θ : Wind) : Prop where
  first : First sched c sched.I X η loads.A loads.A₁ θ
  paid : Paid plain 241 (mark 9) rim θ (p.big 928.31)
  init : θ sched.a = reg.first

lemma first_call : ∃ θ, RiderOne θ := by
  let b : Fare := ⟨240, p.big 928.3, by decide, by decide, by spend [], by spend []⟩
  have ha := eligible.first
  have h := Request.easy b opening (mark_le 6 7) (mark_gap 7 8)
    (jet_drift (rider ha)) (.seal Kit.first.toSeal _)
    (((rider_field ha).level 242).weaken (by spend []))
    ((((stock Kit.first).slot (mark_le 2 7)).level 242).weaken (by spend []))
    ((((rider_forcing ha).slot (mark_le 6 7)).level 240).weaken (by spend []))
  obtain ⟨_, _, θ, h⟩ := h.solve (mark_space 8 9)
  exact ⟨θ, h.first, h.cost.weaken (by spend []), h.left⟩

/-! ## Second call -/

-- External velocity and forcing to set up flux₂. These
-- include terms quadratic in first-order contributions.
def secondV (θ : Wind) :=
  jetVel loads.A₂ + speed sched loads.A₁ • vortexX X θ

def secondC (θ : Wind) :=
  (drive X (tvel (jetVel loads.A₁) θ) θ - diffuse sched X loads.A₁ θ) +
    jetForce loads.A₂

lemma second_formula (θ φ) :
    tflux (secondV θ) (secondC θ) φ = flux₂ sched X η loads θ φ := by
  have e : velocity₂ sched X η loads θ φ = tvel (secondV θ) φ :=
    add_right_comm _ _ _
  rw [flux₂, e, secondC, jetForce, ← sub_eq_add_neg]
  rfl

variable {θ : Wind}

lemma RiderOne.drift (h : RiderOne θ) : Drift X (secondV θ) :=
  (jet_drift (rider eligible.second)).add
    ((h.paid.light.drift moves).scale (rider eligible.first)) moves

lemma RiderOne.air (h : RiderOne θ) :
    Paid plain 241 (mark 10) free (secondV θ) (p.big 928.35) := by
  have hx := (host.spot.slot (mark_le 6 9)).order (by decide : 241 ≤ 300)
  have ha := ((rider_field eligible.second).level 241).slot (mark_le 7 10)
  have hb := (rider_speed eligible.first (mark 10)).level 241
  exact (ha.add (hb.smul (hx.velocity h.paid.widen (mark_gap 9 10)).base)).weaken (by spend [])

lemma RiderOne.fuel (h : RiderOne θ) :
    Paid plain 240 (mark 10) rim (secondC θ) (p.big 928.36) := by
  have ha := eligible.first
  have hs := mark_le 6 10
  have ht := h.paid.slot (mark_le 9 10)
  have hv := (((rider_field ha).level 241).slot (mark_le 7 10)).add
    (h.paid.reply (mark_le 6 9) (mark_gap 9 10))
  have hp := (pull_cost hv hs (by decide)).wedge (((basin.multiplier.slot hs).level 241).smul ht)
  have hd := ((rider_visc ha (mark 10)).level 240).diffuse ht hs
  have hf := ((rider_forcing eligible.second).slot hs).level 240
  exact ((hp.down.sub hd).add hf).weaken (by spend [])

lemma second_call (h : RiderOne θ) :
    ∃ φ, Evolves c sched.I φ (flux₂ sched X η loads θ φ) ∧
      φ sched.a = (2 : ℝ)⁻¹ • reg.second := by
  let b : Fare := ⟨220, p.big 928.45, by decide, by decide, by spend [], by spend []⟩
  have hl := ((stock Kit.second).slot (mark_le 2 10)).const_smul 2⁻¹
  have req := Request.easy b opening (mark_le 6 10) (mark_gap 10 11)
    h.drift (scaled_seal Kit.second.toSeal 2⁻¹ _)
    ((h.air.level 222).weaken (by spend []))
    ((hl.level 222).weaken (by spend []))
    ((h.fuel.level 220).weaken (by spend []))
  obtain ⟨_, _, φ, ha⟩ := req.solve (mark_space 11 12)
  exact ⟨φ, second_formula θ φ ▸ ha.evolves, ha.left⟩

/-! ## Recovery -/

-- On reaching a small value, interpolate the soft ball
-- estimate for the vorticity after `step` at that time.
-- This gives a cheap launch, hence also a cheap restarted
-- solution (with external data zero).

lemma RiderOne.reset (h : RiderOne θ) (d : ℝ) :
    Seed (Icc d sched.b) (step d θ) := by
  refine ⟨h.paid.good.step d, fun t => ?_, ?_⟩
  · cases le_or_gt d t with
    | inl hle =>
      rw [step_eq _ hle]
      exact h.first.closed d
    | inr hlt =>
      rw [step_eq_zero _ hlt]
      exact coordDivergence_op.zero
  exact (HasDtR.const (θ d) _).congr (fun _ ht => step_eq _ ht.1) (eqOn_refl ..)

lemma RiderOne.reset_cost (h : RiderOne θ) (d) {τ : ℝ}
    (lo : (p.x 0.0000001)⁻¹ ≤ τ) (hi : τ ≤ (p.big 928.7)⁻¹)
    (small : ∀ x, ‖θ d x‖ ≤ τ ^ (0.5 : ℝ)) :
    Paid plain 240 (mark 71) rim (step d θ) (τ ^ (1e-9 : ℝ)) := by
  have gp := mark_gap 9 71
  have ht := h.paid.step d
  refine .ofBall ((ht.ball.interp (τ := τ ^ (0.5 : ℝ)) chart (mark 9).ok (mark 71).ok
    (by decide) (by decide) gp.ball_room (by spend [lo]) (by spend [lo, hi])
    (fun t x => ?_)).weaken (by spend [lo, hi])) (ht.kept.slot gp.le)
  cases le_or_gt d t with
  | inl hle =>
    rw [step_eq _ hle]
    spend [lo, small x]
  | inr hlt =>
    rw [step_eq_zero _ hlt, Pi.zero_apply, norm_zero]
    spend [lo]

lemma recovery (h : RiderOne θ) :
    Recovers sched c X η loads.A θ := by
  rintro d hd τ ⟨lo, hi⟩ small
  let b : Fare := ⟨220, τ ^ (1e-9 : ℝ), by decide, by decide, by spend [lo], by spend [lo, hi]⟩
  have req : Request b (mark 72) d (jetVel 0) (jetForce 0) (step d θ) := by
    refine .easy b hd (mark_le 6 71) (mark_gap 71 72)
      (jet_drift .zero) (h.reset d) ?_ ((h.reset_cost d lo hi small).level 222) ?_
    · rw [jet_zero.1]
      exact (Paid.zero (show 222 ≤ 380 by decide)).weaken b.nonneg
    · rw [jet_zero.2]
      exact (Paid.zero (show 220 ≤ 380 by decide)).weaken (by spend [lo])
  obtain ⟨_, _, u, ha⟩ := req.solve (mark_space 72 73)
  exact ⟨u, ha.first, ha.left.trans (step_eq _ le_rfl),
    ha.cost.cheap (by unfold budget; spend [lo, hi]) (by change 120 ≤ 221; decide)⟩

/-- Completing the coarse calls. -/
theorem preview : ∃ θ φ, Preview sched c f W loads X η θ φ ∧ Opens sched reg X η θ φ := by
  obtain ⟨θ, h⟩ := first_call
  obtain ⟨φ, hφ, e⟩ := second_call h
  exact ⟨θ, φ, ⟨host.toBase, h.first, hφ, recovery h⟩,
    host.pos, host.init, h.init, e⟩

end Coarse

end

/-! ## A sharp call -/

open Tangent

namespace Fine

/-- A sharp call: breeze prices, impulse split. -/
class Test where
  r : ℝ
  π₀ : R3 → R3
  g₀ : R3 → R3
  q₀ : R3 → R3
  proxy : Wind
  breeze : Breeze sched c f W (r • loads.A₁) proxy
  leading : Entry.Lead c π₀
  offcuts : Entry.Offcuts c W (r • reg.first) π₀ g₀ q₀

variable [Test]
open Test

abbrev g := fixed g₀
abbrev π := fixed π₀
abbrev s₀ := fixed q₀

abbrev l := fixed (r • reg.first)

lemma g_cost : Paid plain 350 (mark 2) rim g (W ^ 1000)⁻¹ :=
  register_cost offcuts.direct.cost offcuts.direct.compact

lemma s_cost : Paid plain 350 (mark 2) rim s₀ (W ^ 1000)⁻¹ :=
  register_cost offcuts.potential.cost offcuts.potential.compact

lemma impulse_cost : Paid plain 350 (mark 2) rim π (p.a 899) :=
  register_cost leading.price leading.wall

lemma curl_cost : Paid plain 350 (mark 2) rim (rot π) (p.a 920) :=
  register_cost leading.curl leading.wall.rot

lemma split : l = g + rot (π + s₀) :=
  funext fun _ => offcuts.eqn

/-- The need for a separate `curl_cost` on the main impulse:
we can't afford a launch price as large as V. -/
lemma seed_cost : Paid plain 349 (mark 2) rim l (p.V * (W ^ 900)⁻¹) := by
  rw [split, impulse_cost.good.rot_add s_cost.good]
  exact (g_cost.down.add (curl_cost.down.add s_cost.rot)).weaken (by spend [])

abbrev a := r • loads.A₁

lemma proper : Mellow sched a :=
  (rider eligible.first).smul r

lemma air : Sky a.H (p.a 860) :=
  ⟨by spend [], by spend [],
    eligible.first.reg.ambient.smul_time (.const r) model.pos, _, breeze.ambient⟩

lemma pace : Paid plain 300 (mark 7) free (speed sched a) (p.a 881 * (W ^ 1000)⁻¹) :=
  (speed_cost proper breeze.speed _).base.level 300

lemma heat : Paid plain 299 (mark 6) free (visc sched a) (p.a 881 * (p.a 860 * p.ν)) := by
  refine (visc_cost proper (fun t ht => ?_) _).base.level 299
  have h : |a.ν t * p.V ^ 2| ≤ p.a 860 := breeze.visc _ ht
  rw [abs_mul, abs_of_pos (pow_pos p.V_pos _)] at h
  spend [h]

abbrev fare : Fare := ⟨240, 1, by decide, by decide, zero_le_one, by spend []⟩

variable [Bridge]

lemma force : Paid plain 299 (mark 6) rim (jetForce a) (p.a 897 * p.V⁻¹) :=
  (jet_forcing heat).weaken (by spend [])

/-! ## Velocity price -/

lemma ext_price : Paid plain 300 (mark 7) free (jetVel a) (p.a 895) :=
  (jet_external air pace).weaken (by spend [])

lemma small_price : Paid plain 300 (mark 7) free (σ • vortexX X g) (W ^ 900)⁻¹ :=
  (((g_cost.slot (mark_le 2 6)).level 300).reply le_rfl (mark_gap 6 7)).weaken (by spend [])

-- For velocity on the launch we don't differentiate π
-- (or s₀) at all, just pay as a Leray projection.
lemma initial_price : Paid plain 300 (mark 7) free (tvel (jetVel a) l) (p.a 901) := by
  have h := ((impulse_cost.add s_cost).slot (mark_le 2 6)).level 300
  have hp := ((speed_price (mark 7)).base.level 300).smul
    (host.spot.projection h.widen (mark_gap 6 7))
  rw [tvel, split, vortexX_add moves g_cost.light h.light.rot, smul_add]
  exact (ext_price.add (small_price.add hp)).weaken (by spend [])

/-! ## Call -/

abbrev Result := Answer fare (mark 8) sched.a (jetVel a) (jetForce a) l

lemma solved : ∃ z q θ, Result z q θ := by
  refine Request.solve ?_ (mark_space 7 8)
  exact ⟨opening, mark_le 6 7, jet_drift proper, scaled_seal Kit.first.toSeal _ _,
    ((seed_cost.slot (mark_le 2 7)).level 241).weaken (by spend []),
    (initial_price.level 242).weaken (by spend []),
    ((force.slot (mark_le 6 7)).level 240).weaken (by spend [])⟩

/-! ## Reading in momenta -/

/-- The output momentum for both sharp estimates. -/
def momentum (z) := π + pulse z

variable {z q θ : Wind}

lemma mom_cost (h : Result z q θ) :
    Paid plain 242 (mark 8) rim (momentum z) (p.a 915) :=
  (((impulse_cost.slot (mark_le 2 8)).level 242).add h.pos.pulse).weaken (by spend [])

omit [Bridge] in
lemma mom_wall (z) : c.wall.In 0 (momentum z) :=
  leading.wall.add (pulse_kept _)

lemma guard_cost (h : Result z q θ) :
    Paid plain 242 (mark 8) rim (s₀ + q) (W ^ 190)⁻¹ :=
  (((s_cost.slot (mark_le 2 8)).level 242).add h.heat).weaken (by spend [])

lemma form (h : Result z q θ) : θ = g + rot (momentum z + (s₀ + q)) := by
  rw [h.shape, Tangent.response, split, add_assoc,
    ← (impulse_cost.add s_cost).good.rot_add (h.pos.pulse.add h.heat).good,
    add_add_add_comm, momentum]

lemma expresses (h : Result z q θ) : Expresses c W θ (momentum z) := by
  have hm := mom_cost h
  have hs := guard_cost h
  exact ⟨hm.role (by spend []), fun t x => (hm.val t x).trans (by spend []),
    fun t x => (h.cost.val t x).trans (by spend []), g, s₀ + q,
    (hm.add hs).role (by spend []), form h,
    fun t x => (g_cost.val t x).trans (by unfold discount; spend []),
    fun t x => (hs.val t x).trans (by unfold discount; spend [])⟩

/-! ## Model charge -/

def incoming := atPositions (run sched a.H) Y

/-- Vector field on labels in the nominal momentum equation. -/
def route (m) := invT F ⊡ incoming + direct m

lemma external_shift : Paid plain 300 (mark 7) free (jetVel a - incoming) (W ^ 530)⁻¹ := by
  have gp := mark_gap 6 7
  have hx := host.spot
  have ha := (hx.sky_lip hx.reference air hx.offset gp).base
  have hb := pace.smul (hx.velocity fluid.widen gp).base
  rw [jetVel, velocity, add_sub_right_comm]
  exact (ha.add hb).weaken (by spend [])

lemma cmd_small :
    Paid plain 300 (mark 7) free (cmd (jetVel a) g - invT F ⊡ incoming) (W ^ 510)⁻¹ := by
  have hs := mark_le 6 7
  have hp := pull_shift (ext_price.add small_price) hs le_rfl
  have hi := ((inverse (mark 7)).base.level 300).act (external_shift.add small_price)
  refine ((hp.add hi).congr ?_).weaken (by spend [])
  rw [sub_add_eq_add_sub (jetVel a), act_sub, sub_add_sub_cancel]
  rfl

/-- In the answer, therefore with `θ` given by `form`, the
movement field is very close to the nominal one (on the
output momentum). -/
lemma cmd_shift (h : Result z q θ) :
    Paid plain 242 (mark 9) free (cmd (jetVel a) θ - route (momentum z)) (W ^ 180)⁻¹ := by
  have hm := mom_cost h
  have hg := guard_cost h
  have gp := mark_gap 8 9
  have hs := mark_le 6 8
  have hc := (cmd_small.slot (mark_le 7 9)).level 242
  rw [form h, cmd_grow g_cost.light (hm.add hg).light, relay_add hm.light hg.light,
    route, ← add_assoc, add_sub_right_comm, add_sub_add_comm]
  exact ((hc.add (relay_shift hm hs (by decide) gp)).add
    (relay_cost hg hs (by decide) gp)).weaken (by spend [])

omit [Bridge] in
lemma drive_eq {m} (hm : Good m) :
    Cargo.drive f (run sched a.H) m = pulse (route m) := by
  rw [route, direct, ← act_add, press_eq model.moves hm]
  rfl

def residual (m) :=
  m - π - prim sched.a sched.b (Cargo.drive f a.H m)

/-- The residual in the inviscid momentum equation, even before slot desk. -/
lemma residual_cost (h : Result z q θ) :
    Paid plain 242 (mark 9) rim (residual (momentum z)) (W ^ 100)⁻¹ := by
  obtain ⟨e, he, ez⟩ := h.motion
  have cst := ((cmd_shift h).pulse.add (he.slot (mark_le 8 9)).pulse).prim opening
  refine (cst.congr ?_).weaken (by spend [])
  let v := cmd (jetVel a) θ
  let u := route (momentum z)
  have gu : Good u :=
    sub_sub_cancel v u ▸ h.cmd_good.sub (cmd_shift h).good
  have gw : Good (taper • v + e) := (taper_good.smul h.cmd_good).add he.good
  have em : momentum z - π = prim sched.a sched.b (pulse (taper • v + e)) :=
    (add_sub_cancel_left ..).trans ((congrArg pulse ez).trans (pulse_prim gw _ _))
  -- Drop time clamp on external wind inside the primitive.
  have ed := ChamberPersistence.prim_same model.ab
    (model.span ▸ ChamberPersistence.drive_run model a.H (momentum z))
  rw [residual, em, ← ed, drive_eq (mom_cost h).good, ← (pulse_light gw).good.prim_sub
    (pulse_light gu).good, pulse_add, pulse_sub, pulse_taper, add_sub_right_comm]

/-! ## Active case and proxy -/

omit [Bridge] in
lemma active (hs : Function.support π₀ ⊆ c.e '' Cargo.cabins c 1) (z t) :
    Function.support (momentum z t) ⊆ c.e '' Cargo.cabins c 10 :=
  (Function.support_add ..).trans
    (union_subset
      (hs.trans (image_mono (chart.cabins_mono (by norm_num))))
      ((pulse_support z t).trans (image_mono (chart.cabins_mono (by norm_num)))))

-- Momentum price, equation, and cargo test in active case.
lemma rigorous (h : Result z q θ) :
    Rigorous sched c f W π₀ a.H proxy (momentum z) := by
  have hm := mom_cost h
  have hr := residual_cost h
  have hb := ((hm.slot (mark_le 8 70)).level 200).weaken (B := p.a 918) (by spend [])
  have hw := mom_wall z
  refine ⟨hw, mark_desk ▸ hb.ball, mark_desk ▸ ((hr.slot (mark_le 9 70)).level 200).ball,
    fun hs => ?_⟩
  -- Test for cargo: with simpler prices, using active
  -- support of π, also allowing proxy for wind.
  have strip : ChamberPersistence.Strip c (momentum z) := ⟨hm.good, hw⟩
  have hv := ChamberPersistence.climate model.pos air.regular
  have hp := ChamberPersistence.climate model.pos breeze.regular
  refine ChamberPersistence.loaded model eligible.voucher.low strip (h := a.H) (fun t x => ?_)
    ⟨_, (mark 70).ok, (hb.level 2).ball⟩ (active hs z) hp breeze.price
    (ChamberPersistence.source_error model hv hp
      (fun t ht => (breeze.prim t ht).trans (by unfold small; spend [])) _)
  rw [← strip.deviation model (hv.gust_reelable model), model.a, model.b]
  exact (hr.val t x).trans (by spend [])

theorem sharp :
    ∃ θ m, First sched c sched.I X η loads.A a θ ∧ θ sched.a = r • reg.first ∧
      Expresses c W θ m ∧ Rigorous sched c f W π₀ a.H proxy m := by
  obtain ⟨z, _, θ, h⟩ := solved
  exact ⟨θ, momentum z, h.first, h.left, expresses h, rigorous h⟩

end Fine

/-! ## Complete solver output -/

theorem performance [Chamber.SpeedTheory] [Chamber.SpeedJetTheory]
    [Chamber.PreserveCore] [Chamber.VarPairTheory]
    [Audit.Fund p] {d : Start} (hs : d.OK sched.L c reg) :
    ∃ n, Receipt sched c f W loads reg d n := by
  obtain ⟨X, η, h⟩ := start
  let : Bridge := ⟨X, η, h⟩
  obtain ⟨θ, φ, preview, opens⟩ := Coarse.preview
  obtain ⟨n, play, begins⟩ := Audit.play model eligible preview hs opens
  refine ⟨n, play.revealed, begins, play.tails, ?_⟩
  intro r wind π hr breeze hand
  obtain ⟨g, q, cuts⟩ := hand.split
  let : Fine.Test := ⟨r, π, g, q, wind, breeze, hand.toLead, cuts⟩
  obtain ⟨_, m, first, launch, expresses, rigorous⟩ := Fine.sharp
  obtain ⟨report, filed, tags⟩ := play.unit hs opens begins hr first launch expresses
  exact ⟨m, report, rigorous, filed, tags⟩

end

public theorem solverLawTheory [KernelLawTheory] [ReturnLawTheory]
    [KernelTheory] [Chamber.SpeedTheory] [Chamber.SpeedJetTheory]
      [Chamber.PreserveCore] [Chamber.VarPairTheory]
    [Chamber.TameTheory] : SolverLawTheory where
  provided := by
    have geometry := KernelLawTheory.provided.and
      (provided_thermal.and ReturnLawTheory.provided)
    refine (provided_ready.and (geometry.and Audit.provided_fund)).mono ?_
    rintro p ⟨ready, ⟨kernel, thermal, returns⟩, funds⟩
    constructor
    rintro s c f W l R _ stage coerces eligible ⟨base, first, second, starts⟩
    let : Hall := ⟨p, c, f, s, ready, stage, coerces, kernel, thermal, returns, inferInstance⟩
    let : Kit := ⟨W, l, R, eligible, base, first, second⟩
    let : Audit.Fund Hall.p := funds
    exact performance starts

end PressureFeedback.ChamberPackets.RN

end

end OAI.MathematicalPhysics.NavierStokes
