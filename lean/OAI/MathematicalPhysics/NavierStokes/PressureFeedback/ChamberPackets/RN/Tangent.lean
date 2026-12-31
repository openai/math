module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Nonlinear


open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN
open VX Set Hall Kit Zone Finish
open scoped FastNormed FastVector FastPacket

/-! ## Fixed base -/

/-- Fixed (approximate) base motion for solving variations. -/
class Bridge [Hall] [Kit] where
  X : Wind
  η : Wind
  host : Host X η

variable [Hall] [Kit] [Bridge] {k : ℕ} {s s' : Pass} {A : ℝ}

namespace Bridge

abbrev ρ := density X
abbrev fire := burn X ρ

lemma moves : Moves X := host.spot.moves

lemma fluid : Paid plain 300 (mark 6) rim η (p.a 891) :=
  vorticity_cost host.delta

lemma basin : Basin 300 (mark 6) X ρ :=
  .actual host.spot (mark_le 2 6)

lemma gap_cost : Paid plain 300 (mark 6) rim (ρ • η - η₀) (W ^ 550)⁻¹ := by
  have h := (host.spot.density_close (mark_le 2 6)).smul fluid
  rw [sub_smul, one_smul] at h
  exact ((h.add host.delta).congr (sub_add_sub_cancel ..).symm).weaken (by spend [])

end Bridge

namespace Paid

variable {u : Wind}

open Bridge

lemma gap (hu : Paid plain k s free u A) (hs : mark 6 ≤ s) (hk : k ≤ 300) :
    Paid plain k s rim (u ⋏₃ (ρ • η - η₀)) ((W ^ 500)⁻¹ * A) :=
  (hu.wedge ((gap_cost.slot hs).order hk)).weaken (by spend [hu.nonneg])

lemma fire_cost (hu : Paid plain (k+1) s rim u A) (hs : mark 6 ≤ s) (hk : k+1 ≤ 300) :
    Paid plain k s rim (fire u) (p.a 895 * p.V⁻¹ * A) :=
  ((basin.slot hs).order hk).burn_cost hu

end Paid

namespace Tangent

open Bridge
variable {u v : Wind}

/-! ## Velocity feedback -/

/-- Sending velocity to label components (including determinant). -/
def pull (u) := adj (dx X) ⊡ u

/-- Velocity feedback from a curl input. -/
def relay (m) := pull (σ • press X m)

/-- Nominal approximation to `relay`. -/
def direct (m) := invT F ⊡ press Y m

lemma pull_cost (hu : Paid plain k s free u A) (hs : mark 6 ≤ s) (hk : k ≤ 300) :
    Paid plain k s free (pull u) (p.a 893 * A) :=
  (((host.spot.adj_cost.slot hs).order hk).act hu).weaken (by spend [hu.nonneg])

lemma pull_shift (hu : Paid plain k s free u A) (hs : mark 6 ≤ s) (hk : k ≤ 300) :
    Paid plain k s free (pull u - invT F ⊡ u) ((W ^ 560)⁻¹ * A) :=
  ((((host.spot.adj_close (mark_le 2 6)).slot hs).order hk).act hu).weaken (by spend [hu.nonneg])

lemma relay_cost (hu : Paid plain k s rim u A) (hs : mark 6 ≤ s) (hk : k ≤ 300)
    (gp : Gap s s') :
    Paid plain k s' free (relay u) (p.a 894 * A) := by
  have hm := ((host.spot.slot hs).order hk).projection hu.widen gp
  exact (pull_cost (((speed_price s').scaled.order hu.rank).smul hm) (hs.trans gp.le) hk).weaken
    (by spend [hu.nonneg])

lemma relay_shift (hu : Paid plain k s rim u A) (hs : mark 6 ≤ s) (hk : k ≤ 300)
    (gp : Gap s s') :
    Paid plain k s' free (relay u - direct u) ((W ^ 500)⁻¹ * A) := by
  have hx := (host.spot.slot hs).order hk
  have ha := hx.projection hu.widen gp
  have hb := hx.projection_shift hu.widen gp
  have hc := ((faster s').scaled.order hu.rank).smul ha
  have hs' := hs.trans gp.le
  have he := pull_cost (hc.add hb) hs' hk
  have hd := pull_shift (hx.reference.projection hu.widen gp) hs' hk
  refine ((he.add hd).congr ?_).weaken (by spend [hu.nonneg])
  unfold relay pull direct
  rw [sub_smul, one_smul, sub_add_sub_cancel, act_sub, sub_add_sub_cancel]

/-- Velocity including feedback and exterior contributions. -/
def tvel (v θ : Wind) := v + σ • vortexX X θ

/-- Vector field on labels prescribing z's velocity. -/
def cmd (v θ) := pull (tvel v θ)

/-- The forced first-order flux, external velocity v, forcing C. -/
def tflux (v C θ : Wind) :=
  (cmd v θ ⋏₃ (ρ • η) + C) - fire θ

lemma cmd_grow (hl : Light u) {m} (hm : Light m) (v) :
    cmd v (u + rot m) = cmd v u + relay m := by
  unfold cmd tvel relay press pull
  rw [vortexX_add moves hl hm.rot, smul_add, ← add_assoc, act_add]

lemma relay_sub (hu : Light u) (hv : Light v) :
    relay (u - v) = relay u - relay v := by
  unfold relay pull
  rw [press_sub moves hu hv, smul_sub, act_sub]

lemma relay_add (hu : Light u) (hv : Light v) :
    relay (u + v) = relay u + relay v := by
  unfold relay pull
  rw [press_add moves hu hv, smul_add, act_add]

/-! ## Lie bracket contribution -/

def bend (z) := dx z ⊡ η₀ - dx η₀ ⊡ z

section
omit [Kit] [Bridge]

lemma bend_fee {z} (hz : Paid plain (k+1) s here z A) (gp : Gap s s') :
    Paid plain k s' rim (bend z) (p.a 892 * A) := by
  have he := (launch s').unscaled.order (Nat.le_of_succ_le_succ hz.rank)
  exact ((hz.horizontal gp).sub (he.act (hz.down.slot gp.le))).weaken (by spend [hz.nonneg])

lemma good_bend (hu : Good u) : Good (bend u) :=
  (hu.dx.act model.launch).sub (model.launch.dx.act hu)

lemma bend_zero : bend 0 = 0 := by simp [bend]

lemma bend_sub (hu : Good u) (hv : Good v) :
    bend (u - v) = bend u - bend v := by
  rw [bend, hu.dx_sub hv, sub_act, act_sub, sub_sub_sub_comm]
  rfl

end

/-! ## Request and budgets -/

/-- Parameters to price a call. We work with k+2 orders on states.
r = multiplier relative to unit prices; may be large (crude calls)
or small (restart calls). -/
structure Fare where
  k : ℕ
  r : ℝ
  low : 200 ≤ k
  room : k+2 ≤ 300
  nonneg : 0 ≤ r
  top : r ≤ p.big 928.5

variable {b : Fare}

omit [Kit] [Bridge] in
@[trop_rule pay]
lemma fare_rate : Tropical.Trop.Trigger b.r (0 ≤ b.r ∧ b.r ≤ p.big 928.5) :=
  ⟨b.nonneg, b.top⟩

namespace Fare

variable (b)

omit [Kit] [Bridge] in
lemma high : b.k ≤ 300 := (Nat.le_add_right ..).trans b.room

omit [Kit] [Bridge] in
lemma more : b.k+1 ≤ 300 := (Nat.le_succ _).trans b.room

abbrev R : Reactor where
  finish := plain
  k := b.k+2
  j := b.k
  α := p.a 914 * b.r
  β := (W ^ 200)⁻¹ * b.r
  hk := ⟨Nat.le_add_left .., b.room.trans (by decide)⟩
  hj := b.high.trans (by decide)
  hα := by spend []
  hβ := by spend []

end Fare

/-- Request to solve with flux `tflux v C`, given a seed. Note
that we must price its induced velocity together with v. -/
structure Request (b : Fare) (s : Pass) (d : ℝ) (v C l : Wind) : Prop where
  open_at : d ∈ sched.I
  slot : mark 6 ≤ s
  drift : Drift X v
  seed : Seed (Icc d sched.b) l
  bill : Paid plain (b.k+1) s rim l (p.V * (W ^ 400)⁻¹ * b.r)
  speed : Paid plain (b.k+2) s free (tvel v l) (p.a 902 * b.r)
  forcing : Paid plain b.k s rim C ((W ^ 400)⁻¹ * b.r)

/-! ## Equations

Unknowns z, q. Vorticity `response` consists of a given
launch plus the curl of our unknown momentum.
`J` and `K` are the reactor defects.

* Thus z integrates cmd (with taper).
* q carries the remaining costs. In the diffusion source,
  omit a divergence term, so we use the Lie bracket instead
  of the full curl of pulse.
-/

def response (l z q) := l + rot (pulse z + q)

def J (v l z q) :=
  taper • cmd v (response l z q) - kick z

def K (v C l z q) :=
  (cmd v (response l z q) ⋏₃ (ρ • η - η₀) + C) +
    (tax X ρ q - fire (l + bend z))

variable {z z' q q' l C : Wind} {d τ : ℝ}

omit [Kit] [Bridge] in
lemma response_zero (l) : response l 0 0 = l := by simp [response, pulse]

lemma Request.start (h : Request b s d v C l) :
    b.R.Source s (J v l 0 0) (K v C l 0 0) 1 := by
  have hm : Paid plain (b.k+2) s free (cmd v l) (p.a 893 * (p.a 902 * b.r)) :=
    pull_cost h.speed h.slot b.room
  constructor
  · rw [J, response_zero, kick_zero, sub_zero]
    exact (((Paid.taper s).scaled.order hm.rank).smul hm).weaken (by spend [])
  · rw [K, response_zero, bend_zero, add_zero, tax_zero moves moves.good_density, zero_sub]
    exact (((hm.down.down.gap h.slot b.high).add h.forcing).add
      (h.bill.fire_cost h.slot b.more).neg).weaken (by spend [])

/-! ## Lipschitz command -/

/-- Feedback from z, q to cmd via Leray projection. -/
def loopback (z q) := relay (pulse z + q)

private lemma cmd_sub (h : b.R.State s z q 1) (h' : b.R.State s z' q' 1) (hl : Light l) (v) :
    cmd v (response l z q) - cmd v (response l z' q') = loopback (z - z') (q - q') := by
  have hm := (h.z.pulse.add h.q).light
  have hm' := (h'.z.pulse.add h'.q).light
  rw [response, response, cmd_grow hl hm, cmd_grow hl hm', add_sub_add_left_eq_sub,
    ← relay_sub hm hm', loopback, pulse_sub,
    add_sub_add_comm]

private lemma loop_cost (h : b.R.State s z q τ) (hs : mark 6 ≤ s) (gp : Gap s s') (ht : 0 ≤ τ) :
    Paid plain (b.k+2) s' free (loopback z q) (τ * p.a 915 * b.r) :=
  (relay_cost (h.z.pulse.add h.q) hs b.room gp).weaken (by spend [ht])

/-- After subtracting the leading feedback (kick),
the rest is small by shift from host to nominal,
and small q price. -/
private lemma loop_minus (h : b.R.State s z q τ) (hs : mark 6 ≤ s) (gp : Gap s s') (ht : 0 ≤ τ) :
    Paid plain (b.k+2) s' here
      (taper • loopback z q - kick z) (τ * b.R.sourceZ) := by
  have dz := relay_shift h.z.pulse hs b.room gp
  have dq := relay_cost h.q hs b.room gp
  change Paid _ _ _ _ (_ - taper • direct (pulse z)) _
  rw [← smul_sub, loopback, relay_add h.z.pulse.light h.q.light, add_sub_right_comm]
  exact (((Paid.taper s').scaled.order dq.rank).smul (dz.add dq)).weaken (by spend [ht])

lemma Request.lip (h₀ : Request b s d v C l) :
    b.R.Lipschitz s (J v l) (K v C l) := by
  intro a a' ha gp τ z q z' q' ht h h' diff
  have hs := h₀.slot.trans ha
  have e := cmd_sub h h' h₀.bill.light v
  constructor
  · rw [J, J, sub_sub_sub_comm, ← smul_sub, e, ← kick_sub h.z.good h'.z.good]
    exact loop_minus diff hs gp ht
  · have hs' := hs.trans gp.le
    have dm := (loop_cost diff hs gp ht).down.down.gap hs' b.high
    have dz := (bend_fee diff.z gp).fire_cost hs' b.more
    have dq := ((basin.slot hs).order b.more).tax_cost diff.q gp
    refine ((dm.add (dq.sub dz)).congr ?_).weaken (by spend [ht])
    have ef : fire (l + bend z) - fire (l + bend z') = fire (bend (z - z')) := by
      unfold fire
      rw [← burn_sub moves moves.good_density (h₀.seed.good.add (good_bend h.z.good))
          (h₀.seed.good.add (good_bend h'.z.good)),
        add_sub_add_left_eq_sub, bend_sub h.z.good h'.z.good]
    rw [K, K, add_sub_add_comm, add_sub_add_right_eq_sub, ← sub_wedge, e,
      sub_sub_sub_comm, ef, tax_sub moves moves.good_density h.q.good h'.q.good]

/-! ## Readout

We retain z's displacement equation, in primitive form,
for sharper analysis. -/

/-- Result of a tangent call. -/
structure Answer (b : Fare) (s : Pass) (d : ℝ) (v C l z q θ : Wind) : Prop where
  pos : Paid plain (b.k+2) s here z (p.a 914 * b.r)
  heat : Paid plain (b.k+2) s rim q ((W ^ 200)⁻¹ * b.r)
  shape : θ = response l z q
  cmd_good : Good (cmd v θ)
  motion : ∃ e, Paid plain (b.k+2) s here e (p.x 1.121)⁻¹ ∧
    z = prim d sched.b (taper • cmd v θ + e)
  cost : Paid plain (b.k+1) s rim θ (p.V * p.a 915 * b.r)
  left : θ d = l d
  evolves : Evolves c (Icc d sched.b) θ (tflux v C θ)

/-! ## Pulse evolution -/

def divergence (z : Wind) : Scalar := fun t => coordDivergence (z t)

/-- Divergence term. -/
def tip (z) := divergence z • η₀

section
omit [Kit] [Bridge]

lemma rot_pulse (hz : Good z) :
    rot (pulse z) = bend z - tip z := by
  funext t x
  have h : coordDivergence (η₀ t) x = 0 := congrFun model.woven.closed x
  refine (curl_cross (hz.diff t x) (model.launch.diff t x)).trans ?_
  rw [advect_eq_fderiv, advect_eq_fderiv, h, zero_smul, add_zero]
  rfl

omit [Hall] in
lemma divergence_prim (hz : Good z) (d e) :
    divergence (prim d e z) = prim d e (divergence z) := by
  funext t x
  change mtraceCLM ℝ (fderiv ℝ _ x) = _
  rw [hz.fderiv_prim]
  exact (hz.fderiv.prim_map (mtraceCLM ℝ) ..).symm

lemma tip_prim (hu : Good u) (hd : ∀ t, coordDivergence (u t) = 0) (hv : Good v) (d e) :
    tip (prim d e (taper • u + v)) = tip (prim d e v) := by
  unfold tip
  have hw : Good (taper • u) := taper_good.smul hu
  rw [divergence_prim (hw.add hv), divergence_prim hv]
  funext t x
  change (_ : ℝ) • f.launch x = (_ : ℝ) • f.launch x
  by_cases hx : f.launch x = 0
  · rw [hx, smul_zero, smul_zero]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  change coordDivergence ((taper • u) r + v r) x = _
  rw [coordDivergence_op.add_pi (hw.diff ..) (hv.diff ..)]
  have eq : (taper • u) r =ᶠ[nhds x] u r := by
    have hn := ((isOpen_lt continuous_norm continuous_const).mem_nhds (near_launch hx))
    apply Filter.eventually_of_mem hn
    intro y hy
    change c.wall.taper r y • u r y = _
    rw [Wall.taper_one wall_pos r (le_of_lt hy), one_smul]
  rw [coordDivergence_op.congr eq, hd, Pi.zero_apply, zero_add]
  rfl

lemma tip_fee (hz : Paid plain (k+1) s here z A) :
    Paid plain k s rim (tip z) (p.a 891 * p.V * A) :=
  ((hz.op coordDivergence_op).smul ((launch s).scaled.order hz.down.rank)).weaken
    (by spend [hz.nonneg])

end

/-! ## Identifying the answer's flux -/

/-- Final error in flux. -/
def noise (z ez eq) := (pulse ez + eq) - fire (tip z)

private lemma minus_tip (hz : Good z) (hq : Good q) (hl : Good l) :
    fire (response l z q) + fire (tip z) = fire (l + bend z) + fire (rot q) := by
  have hm := (pulse_light hz).good
  have ht : Good (tip z) := hz.divg.smul model.launch
  unfold fire response
  rw [← burn_add moves moves.good_density (hl.add (hm.add hq).rot) ht,
    ← burn_add moves moves.good_density (hl.add (good_bend hz)) hq.rot, hm.rot_add hq, rot_pulse hz]
  congr 1
  abel

private lemma identify (hz : Good z) (hq : Good q) (hl : Good l) (v C ez eq) :
    pulse (taper • cmd v (response l z q) + ez) + (f.chill p q + K v C l z q + eq) -
      p.ν • gauge q =
    tflux v C (response l z q) + noise z ez eq := by
  rw [pulse_add, pulse_taper, K, tax, tflux, noise, wedge_sub,
    eq_sub_iff_add_eq.mpr (minus_tip hz hq hl)]
  unfold fire pulse
  abel

/-- Make a tangent call. -/
theorem Request.solve (req : Request b s d v C l) (room : Space s s') :
    ∃ z q θ, Answer b s' d v C l z q θ := by
  have hs := req.slot.trans room.le
  have hk := b.room.trans (by decide : 300 ≤ 380)
  obtain ⟨z, q, ez, eq, h⟩ := b.R.run req.open_at room
    ((Paid.zero hk).weaken (by spend [])) req.start req.lip
  have hz := h.state.z_one
  have hq := h.state.q_one
  have hm := hz.pulse.add hq
  let θ := response l z q
  have cost : Paid plain (b.k+1) s' rim θ (p.V * p.a 915 * b.r) :=
    ((req.bill.slot room.le).add hm.rot).weaken (by spend [])
  let z' := taper • cmd v θ + ez
  have euler : z = prim d sched.b z' := by
    refine h.euler.trans ?_
    rw [zero_add, J, add_sub_cancel]
  have drift : Drift X (tvel v θ) := req.drift.add ((cost.light.drift moves).scale mellow) moves
  have cv : Good (cmd v θ) := moves.good.dx.adj.act drift.good
  refine ⟨z, q, θ, hz, hq, rfl, cv,
    ⟨ez, h.error.z.weaken (by spend []), euler⟩, cost, origin ?_ _, ?_⟩
  · rw [Pi.add_apply, h.left_q, add_zero]
    funext x
    rw [pulse, wedge, h.left_z, Pi.zero_apply, Pi.zero_apply, cross_zero_left]

  -- Evolution
  have gz : Good z' := (taper_good.smul cv).add h.error.z.good
  have dz : HasDtR z z' (Icc d sched.b) := euler.symm ▸ gz.hasDtR_prim d sched.b
  have dm := (pulse_dt dz).add h.dt_q
  -- tip z only sees ez, by solenoidal drift
  have et : tip z = tip (prim d sched.b ez) :=
    (congrArg tip euler).trans (tip_prim cv drift.div h.error.z.good d sched.b)
  have ht := (tip_fee (h.error.z.prim req.open_at)).congr et
  have hn := (h.error.z.pulse.down.down.add h.error.q).sub (ht.fire_cost hs b.more)
  have low := (show 120 ≤ 200 by decide).trans b.low
  exact req.seed.grow ordConnected_Icc hm.good ((pulse_light gz).good.add h.good_q) dm
    (cost.role (by spend []) (Nat.le_succ_of_le low)) hq.good hn.good
    (hn.inside.relax wall_pos s'.ok.2) (hn.cheap (by unfold error; spend []) low)
    (fun t _ => congrFun (identify hz.good hq.good req.seed.good v C ez eq) t)

end Tangent

end PressureFeedback.ChamberPackets.RN

end

end OAI.MathematicalPhysics.NavierStokes
