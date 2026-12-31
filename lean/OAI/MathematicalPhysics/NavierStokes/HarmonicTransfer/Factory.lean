module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Widen
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MoreOnQuietSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Post
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Template
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.Dynamics
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet HamiltonJacobi
open scoped FastPack

variable [Scale]

/-! ## Hamiltonian properties of the bed -/

theorem HamiltonJacobi.base_macro {f : Qpkt} (w) (h : BaseQ f) : RMacro w f :=
  ⟨h.macro _, h.real⟩

theorem HamiltonJacobi.bed_vel_macro [AxisymmetricTransport] [BedEst]
    {b i v} : VMacro v (axial (AxisymmetricTransport.u b i)) :=
  ⟨base_macro _ (BedEst.base_u b i), .zero⟩

theorem HamiltonJacobi.bed_shift_macro [AxisymmetricTransport] [BedEst]
    {b i v} : VMacro v (axial (AxisymmetricTransport.shift b i)) :=
  ⟨base_macro _ (BedEst.base_shift b i), .zero⟩

theorem HamiltonJacobi.norm_vgrad_axial {f : Qpkt} (h : Sole f) :
    ‖vgrad (axial f)‖ = ‖dz f‖ := by
  change ‖(grad f, grad 0)‖ = _
  simp [Prod.norm_def, h.da_eq]

section

namespace AxisymmetricTransport

variable [AxisymmetricTransport] (b : Block) (i : Strip)

/-- Bed momentum on a strip. -/
def k : V := HamiltonJacobi.mom (Y b i) (axial (u b i))

local notation "Y₀" => Y b i
local notation "v₀" => axial (u b i)
local notation "k₀" => k b i

theorem D_eq_along (f) : (lane b i).D f = along v₀ f := by
  rw [Lane.D, lane_w, zero_mul, add_zero, along_apply, add_assoc]
  rfl

theorem rr_eq_hj : (lane b i).rr Y₀ = HamiltonJacobi.rr Y₀ v₀ := by
  simp only [Lane.rr, D_eq_along]
  rfl

variable [BedEst]

theorem Y_near : Near Y₀ := by
  unfold Near
  cost_le [norm_two_Y_sub_one b i]

theorem vel_k : vel Y₀ k₀ = v₀ :=
  (Y_near b i).vel_mom _

theorem k_fst : k₀.1 = u b i + radial Y₀ v₀ * dz Y₀ :=
  (phase_point (Y_near b i) (vel_k b i)).mom₁

theorem k_snd : k₀.2 = 0 := by
  rw [(phase_point (Y_near b i) (vel_k b i)).mom₂, grad_snd,
    (BedEst.base_Y b i).sole.da_eq]
  simp [axial]

theorem base_k_fst : BaseQ k₀.1 := by
  have a := BedEst.base_Y b i
  have g := BedEst.base_u b i
  rw [k_fst, radial, along_axial]
  exact g.add (((a.dt.add (g.mul a.dz)).mul
    ((BaseQ.two.mul a).inverse (Y_near b i).g_lt)).mul a.dz)

theorem closed_k : Closed k₀ := by
  rw [Closed, k_snd, (base_k_fst b i).sole.da_eq, ContinuousLinearMap.map_zero]

theorem shift_material : Material v₀ (axial (shift b i)) := by
  apply Prod.ext
  · change along v₀ (shift b i) = -u b i
    rw [along_axial, BedEst.shift_eq]
  · change along v₀ 0 = -0
    rw [ContinuousLinearMap.map_zero, neg_zero]

section
variable [BedLaneLaw]

theorem norm_k_sub : ‖k₀ - v₀‖ ≤ ‖P‖⁻¹ ^ 4 := by
  have g : ‖Ring.inverse (2 * Y₀)‖ ≤ 1 := (Y_near b i).gi_le
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, k_fst, k_snd, radial, ← D_eq_along]
  change max ‖_ - u b i‖ ‖0 - (0 : Qpkt)‖ ≤ _
  rw [add_sub_cancel_left]
  spend2 [BedLaneLaw.norm_D_Y b i, g, BedEst.norm_dz_Y b i]

/-- The radial accelerations in the bed force equations are the same
correction as in the Hamilton formulation. -/
theorem force : resid Y₀ k₀ = -gpred (p b i) := by
  rw [resid_eq (Y_near b i) (vel_k b i), ← D_eq_along, ← D_eq_along,
    ← rr_eq_hj, eq_neg_iff_add_eq_zero, add_right_comm]
  have h := BedLaneLaw.eqs b i
  exact Prod.ext h.axial h.angular

omit [BedEst] in
theorem zero_cont : cont v₀ (m b i) = 0 := by
  have h := (BedLaneLaw.eqs b i).continuity
  rw [lane_w, mul_zero, ContinuousLinearMap.map_zero, add_zero] at h
  exact h

end

variable [BedVelvet]

theorem cap_Y : CapSmall Y₀ (‖P‖⁻¹ ^ 10) :=
  cap_velvet (BedEst.base_Y b i) (BedVelvet.y_Y b i) (by
    rw [← norm_two_Q]; exact (Y_near b i).g_le.trans (by cost_le))

theorem cap_p : CapSmall (p b i) (‖P‖⁻¹ ^ 10) :=
  cap_velvet (BedEst.base_p b i) (BedVelvet.y_p b i) (by cost_le [BedEst.norm_p b i])

theorem cap_shift : CapSmallV (axial (shift b i)) (Real.exp (-5)) := by
  intro x hx ht hz
  have e := cap_velvet (BedEst.base_shift b i) (BedVelvet.y_shift b i)
    (by cost_le [BedEst.norm_shift b i]) x hx ht hz
  change ‖(pd x (shift b i), pd x 0)‖ ≤ _
  rw [ContinuousLinearMap.map_zero]
  spend2 [e]

theorem cap_k [BedLaneLaw] : CapSmallV k₀ (Real.exp (-5)) := by
  intro x hx ht hz
  have e := cap_velvet (BedEst.base_u b i) (BedVelvet.y_u b i)
    (by cost_le [norm_u b i]) x hx ht hz
  have d : ‖pd x (k₀.1 - u b i)‖ ≤ ‖P‖⁻¹ ^ 4 :=
    (pd_bound hx _).trans ((norm_fst_le (k₀ - v₀)).trans (norm_k_sub b i))
  rw [k_snd, ContinuousLinearMap.map_zero, ← sub_add_cancel k₀.1 (u b i), map_add]
  spend2 [e, d]

end AxisymmetricTransport
end

/-!
## Restore detuned motion from packets

A detuned lane has no q-drift, and all the equations are local
expressions that commute with the restoration map.
-/

section

namespace HamiltonJacobi.Restore

variable (v : V) (m : Qpkt)

def motion : Motion := ((playQ v.1, playQ v.2), 0, playQ m)

theorem u : (motion v m).u = playQ v.1 := rfl
theorem ang : (motion v m).v = playQ v.2 := rfl
theorem w : (motion v m).w = 0 := rfl
theorem mass : (motion v m).m = playQ m := rfl

open Ride.Kit (playQ_add playQ_sub playQ_mul playQ_sq playQ_two playQ_inv)

theorem da (f) : playQ (Packet.da f) = Motion.da (playQ f) := playQ_da _

theorem D (f) : (motion v m).D (playQ f) = playQ (along v f) := by
  simp only [Motion.D, u, ang, w, zero_mul, add_zero, add_assoc, along_apply,
    dot, grad_fst, grad_snd, playQ_add, playQ_mul, playQ_dt, playQ_dz, da]

theorem op (spin : Bool) (f) :
    (motion v m).op spin (playQ f) = playQ (if spin then turnOp v f else along v f) := by
  rw [Motion.op, D]
  split
  · simp only [Motion.div, turnOp, playQ_sub, playQ_mul, playQ_add, playQ_dz, da, u, ang, w,
      ContinuousLinearMap.map_zero, add_zero]
  · rw [sub_zero]

variable {Y : Qpkt}

theorem radial_accel (hn : Near Y) :
    (motion v m).rr (playQ Y) = playQ (HamiltonJacobi.rr Y v) := by
  simp only [Motion.rr, HamiltonJacobi.rr, radial, D, ang, playQ_sub, playQ_sq, playQ_mul]
  rw [playQ_inv (f := 2 * Y) (near_unit hn.g_lt), playQ_mul, playQ_two]

theorem res (hn : Near Y) {k} (hv : vel Y k = v) (pz pa : PhysQ) :
    (motion v m).res (playQ Y) pz pa =
      (playQ (resid Y k).1 + pz, playQ (resid Y k).2 + pa, playQ (cont v m)) := by
  simp only [Motion.res, u, ang, Motion.j, mass, w, mul_zero,
    ContinuousLinearMap.map_zero, add_zero, resid_eq hn hv,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, grad_fst, grad_snd,
    smul_eq_mul, cont, playQ_add, playQ_dt, playQ_dz, da, playQ_mul,
    ← D v m, ← radial_accel v m hn, playQ_two]
  rw [add_right_comm _ pz, add_right_comm _ pa]

theorem disc {v : 𝓡 → V} {m : 𝓡 → Qpkt} (dv : Disc v) (dm : Disc m) :
    Disc (fun x => motion (v x) (m x)) :=
  ((dv.fst.cmap playQ).prodMk (dv.snd.cmap playQ)).prodMk
    ((Disc.const (0 : PhysQ)).prodMk (dm.cmap playQ))

end HamiltonJacobi.Restore
end

/-!
## Horizontal service on detuned strips

Common wrapper for turning a **nominal** detuned-lane solver into
the actual service on a strip: given a post, find the nominal narrow lane,
then in each world bump it to the exact inputs and residuals. Solve
continuity with the given residual. The solved horizontal motion is free
of any q transfer.

The input lane and solver are in packet variables here, but
the result is on the profile deck (`physQ`) as needed for splice,
positivity and extension.
-/

section

variable [AxisymmetricTransport] [Vacuum] [Challenge]

namespace Post

variable (p : Post) (b : Block) (i : Strip) (w : World)

/-- Small scratch to Y, in packet form. -/
def mark : Duo Qpkt :=
  fun w => deckQ.recover (p.scratch w).Y

/-- Small scratches to forces, in packet form. -/
def noise : Duo V :=
  fun w => -grad (deckQ.recover (p.scratch w).p) +
    (deckQ.recover (p.scratch w).fz, deckQ.recover (p.scratch w).fa)

def pressure : Duo Qpkt :=
  fun w => liftQ ((p.scene w).dp b)

/-- Target area increment relative to the bed. -/
def area : Duo Qpkt :=
  (fun w => liftQ ((p.scene w).dY b)) + p.mark

/-- Change in forcing (including pressure). -/
def forces : Duo V :=
  -(fun w => gpred (p.pressure b w)) + p.noise

def targetY : Qpkt := AxisymmetricTransport.Y b i + p.area b w

/-- Target tangential force (z and angular components). -/
def targetG : V := -gpred (AxisymmetricTransport.p b i) + p.forces b w

/-- Target continuity forcing. -/
def targetFM : Qpkt := deckQ.recover (p.scratch w).fm

end Post

namespace HamiltonJacobi.Factory

variable (b : Block) (i : Strip) (o : Post → PacketPerturbation)

def actual (p : Post) (w : World) : PacketPerturbation :=
  (o p).bump (p.targetY b i w) (p.targetG b i w)

def density (p : Post) (w : World) : Qpkt :=
  (actual b i o p w).fill (AxisymmetricTransport.m b i) (p.targetFM w)

/-- The motion served by this nominal solver. -/
def serve (p : Post) (w : World) : Motion :=
  Restore.motion (actual b i o p w).v (density b i o p w)

variable [SceneRule]

structure EarlyMatch (r : PacketPerturbation) : Prop where
  vel : VSilent (r.v - (AxisymmetricTransport.u b i, 0))
  shift : VSilent (r.δ - (AxisymmetricTransport.shift b i, 0))

/-- Nominal solver inputs: all the qualitative and quantitative requirements
on the lane are on-mission; outside the box of allowed posts the solver
can do anything. Nominal area and forces should match the targets up to
a small silent discrepancy. -/
structure Open (C : ℝ) : Prop where
  track_ne : track b i ≠ .compact
  ceiling : C ≤ Real.exp 1e26
  trial (p) (hp : p ∈ Post.box b i) (w : World) :
    (o p).Trial w.width (p.targetY b i w) (p.targetG b i w) C (C ^ 20)⁻¹
  early (p) (hp : p ∈ Post.box b i) : EarlyMatch b i (o p)
  arc (w : World) {p : 𝓡 → Post} :
    Disc p → (∀ x, ‖x‖ < 1 → p x ∈ Post.box b i) → PacketPerturbation.Arc w.width (fun x => o (p x))
  /-- For wide saddle: velocity remains an admissible change (even after
  a tiny perturbation) from a fixed reference. -/
  anchor : Challenge.goal = .wide →
    ∃ v, Charted v ∧ Onto .wide v ∧ ∀ p ∈ Post.box b i, ∀ u,
      VMacro .wide u → ‖u - (o p).v‖ ≤ Real.exp (-20) → SweepChange .wide v u

/-- What we can expect (via `Law`) given open premises: even after motion is
played to provide a service, record these estimates on the construction at
the packet level, e.g. for estimating returns to other lanes. -/
structure Response (C : ℝ) (p : Post) (w : World) : Prop where
  bump : (o p).Bumped w.width (p.targetG b i w) C (C ^ 20)⁻¹ (actual b i o p w)
  early : EarlyMatch b i (actual b i o p w)
  fill : (actual b i o p w).Filled w.width (AxisymmetricTransport.m b i)
    (p.targetFM w) (density b i o p w)

variable [Birth]

class Law : Prop where
  service {b i o C} : Open b i o C → Service b i (serve b i o)
  response {b i o C} : Open b i o C → ∀ p ∈ Post.box b i, ∀ w, Response b i o C p w

alias Open.service := Law.service
alias Open.response := Law.response

end HamiltonJacobi.Factory
end

/-! ## Anchor data: template increments -/

namespace Template
open ElasticDrive

variable [Reference] [Vacuum]

/-- Reference area increment. -/
def area (b) := liftQ (staticY b)

/-- Reference pressure increment. -/
def pressure (b) := liftQ (staticP b)

variable [AxisymmetricTransport] (b : Block) (i : Strip)

def Y : Qpkt := AxisymmetricTransport.Y b i + area b
def p : Qpkt := AxisymmetricTransport.p b i + pressure b

abbrev size := Real.exp (-0.38)

/-- Preparedness of template data for sweep. Transverse bounds are for
passing to wide solves. -/
structure Anchor : Prop where
  good : Good .narrow (area b)
  pale : Pale .narrow (area b) size
  forcing : Good .narrow (pressure b)
  decay (z) : WOver (pressure b) tWeight (ZPatch z) (.const (fee * zGain z))
  y : CapSmall (Y b i) (‖P‖⁻¹ ^ 5)
  g : CapSmallV (-gpred (p b i)) (Real.exp (-5))
  k : CapSmallV (AxisymmetricTransport.k b i) (Real.exp (-5))
  shift : CapSmallV (axial (AxisymmetricTransport.shift b i)) (Real.exp (-5))

class Law : Prop where
  anchor (b : Block) (i : Strip) : Anchor b i

end Template

/-! ## The targets along the post -/

section
variable [Challenge]

def HamiltonJacobi.VFits (f : Duo V) (k : ℝ) :=
  Fits (fun w => (f w).1) k ∧ Fits (fun w => (f w).2) k

theorem HamiltonJacobi.VFits.mono {f k l} (h : VFits f k) (hl : k ≤ l) : VFits f l :=
  ⟨h.1.mono hl, h.2.mono hl⟩

namespace Post

variable [AxisymmetricTransport] [Vacuum] [ElasticDrive.Reference]

/-- Tolerance on marks. -/
abbrev hiss : ℝ := Real.exp (-5e32)
/-- Ceiling for detuned lanes (see `Open`). -/
abbrev loud : ℝ := Real.exp 1e26
abbrev error : ℝ := Real.exp (-100)

/--
On a detuned strip the small marks themselves are detuned packets on
playing. We get the correct physical quantities on restoration. And the
increments are close (even in duo difference cost) to the template ones,
with the exception of cap pressure.
-/
structure Targets (p : Post) (b : Block) (i : Strip) : Prop where
  playY (w) : playQ (p.targetY b i w) = p.Y b i w
  playZ (w) : playQ (p.targetG b i w).1 = -(p.pz b i w) + (p.scratch w).fz
  playA (w) : playQ (p.targetG b i w).2 = -(p.pa b i w) + (p.scratch w).fa
  playM (w) : playQ (p.targetFM w) = (p.scratch w).fm
  dry : ∃ f, Good .narrow f ∧ p.forces b .dry = -gpred f
  markM : Fits p.targetFM (Real.exp (-2.5e33))
  mark : Fits p.mark hiss
  noise : VFits p.noise (Real.exp (-1e32))
  pressure : Fits (p.pressure b) (Scene.pCost b)
  area : Fits (p.area b) Template.size
  forces : VFits (p.forces b) (Real.exp (3 * Ex.H))
  delta : Fits (p.area b - fun _ => Template.area b) error
  force_diff (hb : b ≠ .cap) :
    VFits (p.forces b - fun _ => -gpred (Template.pressure b)) error

structure Arc (p : 𝓡 → Post) (b : Block) (w : World) : Prop where
  area : Disc (fun x => (p x).area b w)
  forces : Disc (fun x => (p x).forces b w)
  fm : Disc (fun x => (p x).targetFM w)

variable [SceneRule]

class TargetLaw : Prop where
  fields {b i} : track b i ≠ .compact → ∀ p ∈ Post.box b i, Targets p b i
  arc {b i} : track b i ≠ .compact → ∀ {p}, Disc p →
    (∀ x, ‖x‖ < 1 → p x ∈ Post.box b i) → ∀ w, Arc p b w

end Post
end

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
