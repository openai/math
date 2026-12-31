module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobiMotion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Propagation.Relations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall

/-!
# Hamiltonian geometry of a lane

Horizontal particles on the moving graph of Y (area = radius²/2).
For use in the detuned surface solver (§§A12, A15.5–6). As in Paper II
we use angular velocity and the canonical angular covector component.
The surface-induced kinetic Hamiltonian (TeX label eq:A7.4) and associated
formulae only depend on the graph and its first derivatives.

We write

* g = 2Y, b = ∇Y, t = ∂ₜY;
* R = diag(1, g⁻¹), rb = Rb, a = (g + b·rb)⁻¹;
* H(k) = (k·Rk − a (t + rb·k)²)/2;
* mat = inverse induced metric R − a rb rbᵀ;
* vel(k) = Rk − a (t + rb·k) rb = ∇ₖH.

The formulas are convenient even under a change of frame; e.g. for
uniform estimates as the lane speed p varies from 1 to P, we'll also
use the chart with t divided by p (thus normalizing both momenta and
velocities by p).

By storing the few necessary inverses we can do much of the algebra in
plain commutative rings.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.HamiltonJacobi

variable {R : Type*}

structure Chart (R : Type*) where
  g : R
  b : Vec R
  t : R
  gi : R
  a : R
  half : R

namespace Chart

variable [CommRing R] (c : Chart R)

def sharp (k : Vec R) : Vec R := (k.1, c.gi * k.2)
def flat (u : Vec R) : Vec R := (u.1, c.g * u.2)
def rb : Vec R := c.sharp c.b
def denom : R := c.g + dot c.b c.rb

structure Valid : Prop where
  g : c.g * c.gi = 1
  a : c.denom * c.a = 1
  half : 2 * c.half = 1

/-- Rate of change of Y along the lane velocity. -/
def rate (u : Vec R) : R := c.t + dot c.b u

def phase (k : Vec R) : R := c.t + dot c.rb k

/-- Kinetic Hamiltonian (pressure not included). -/
def ham (k : Vec R) : R :=
  c.half * (dot k (c.sharp k) - c.a * (c.phase k) ^ 2)

/-- Velocity at given momentum. -/
def vel (k : Vec R) : Vec R :=
  c.sharp k - (c.a * c.phase k) • c.rb

/-- Momentum at given velocity. -/
def mom (u : Vec R) : Vec R :=
  c.flat u + (c.gi * c.rate u) • c.b

/-- Inverse induced metric. -/
def mat : Mat R :=
  ((1, 0), (0, c.gi)) - c.a • (c.rb.1 • c.rb, c.rb.2 • c.rb)

def atSpeed (s : R) : Chart R := { c with t := s * c.t }

variable (k r : Vec R)

theorem sharp_add : c.sharp (k + r) = c.sharp k + c.sharp r := by
  simp only [sharp, Prod.fst_add, Prod.snd_add, mul_add]; rfl

theorem sharp_smul (s : R) : c.sharp (s • k) = s • c.sharp k := by
  simp only [sharp, Prod.smul_fst, Prod.smul_snd, mul_smul_comm]
  rfl

theorem flat_sub : c.flat (k - r) = c.flat k - c.flat r := by
  simp only [flat, Prod.fst_sub, Prod.snd_sub, mul_sub]; rfl

theorem flat_smul (s : R) : c.flat (s • k) = s • c.flat k := by
  simp only [flat, Prod.smul_fst, Prod.smul_snd, mul_smul_comm]
  rfl

theorem dot_sharp : dot k (c.sharp r) = dot (c.sharp k) r := by
  simp only [dot, sharp]
  rw [← mul_assoc, mul_comm k.2]

theorem phase_add : c.phase (k + r) = c.phase k + dot c.rb r := by
  rw [phase, phase, dot_add, add_assoc]

theorem mv_mat : mv c.mat k = c.sharp k - (c.a * dot c.rb k) • c.rb := by
  refine Prod.ext ?_ ?_ <;>
    simp only [mv, mat, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      sub_dot, smul_dot, smul_eq_mul] <;>
    simp only [dot, sharp] <;> ring

theorem vel_add : c.vel (k + r) = c.vel k + mv c.mat r := by
  rw [vel, sharp_add, phase_add, mul_add, add_smul, mv_mat, vel]
  abel

theorem ham_add (hh : 2 * c.half = 1) :
    c.ham (k + r) = c.ham k + dot (c.vel k) r + c.half * dot r (mv c.mat r) := by
  rw [ham, sharp_add, add_dot, dot_add, dot_add, phase_add, ham, vel, sub_dot, smul_dot,
    dot_sharp c k r, dot_comm r (c.sharp k), mv_mat, dot_sub, dot_smul, dot_comm r c.rb]
  simp only [smul_eq_mul]
  linear_combination (dot (c.sharp k) r - c.a * c.phase k * dot c.rb r) * hh

namespace Valid
variable {c}

@[simp] theorem sharp_flat (h : c.Valid) : c.sharp (c.flat k) = k := by
  simp only [sharp, flat, ← mul_assoc, mul_comm c.gi c.g, h.g, one_mul, Prod.mk.eta]

@[simp] theorem flat_sharp (h : c.Valid) : c.flat (c.sharp k) = k := by
  simp only [flat, sharp, ← mul_assoc, h.g, one_mul, Prod.mk.eta]

/-- Trace identities. In particular, a surface flux defect `r` contributes
linearly to velocity but **quadratically** in Bernoulli. -/
theorem trace (h : c.Valid)
    {k v : Vec R} {w r : R} (hk : k = c.flat v + w • c.b)
    (hr : r = c.g * w - (c.t + dot c.b v)) :
    c.vel k - v = (c.a * r) • c.rb ∧
    c.ham k = c.half * (dot (c.flat v) v + c.g * w ^ 2 - 2 * c.t * w - c.a * r ^ 2) := by
  have s : c.sharp k = v + w • c.rb := by
    rw [hk, c.sharp_add, c.sharp_smul, h.sharp_flat]; rfl
  have q : c.phase k = c.denom * w - r := by
    rw [Chart.phase, Chart.rb, ← Chart.dot_sharp, s, dot_add, dot_smul, smul_eq_mul,
      hr, Chart.denom]
    ring
  have inv : c.a * c.phase k = w - c.a * r := by
    rw [q, mul_sub, ← mul_assoc, mul_comm c.a, h.a, one_mul]
  constructor
  · rw [Chart.vel, inv, s, sub_smul]
    abel
  · rw [Chart.ham, s, dot_add, dot_smul, smul_eq_mul, dot_comm k c.rb,
      ← show c.phase k - c.t = _ from add_sub_cancel_left ..,
      sq, ← mul_assoc, inv, q, hk, add_dot, smul_dot]
    congr 1
    rw [smul_eq_mul]
    linear_combination w * hr + w * r * h.a

/-- Specialize to zero defect. -/
theorem exact_trace (h : c.Valid)
    {k v : Vec R} {w : R} (hk : k = c.flat v + w • c.b)
    (hw : c.g * w = c.t + dot c.b v) :
    c.vel k = v ∧ 2 * (dot k v - c.ham k) = v.1 * v.1 + c.g * (v.2 * v.2 + w * w) := by
  obtain ⟨a, b⟩ := h.trace hk (sub_eq_zero.mpr hw).symm
  simp only [mul_zero, zero_smul, sub_eq_zero] at a
  refine ⟨a, ?_⟩
  rw [b, mul_sub, ← mul_assoc, h.half, hk, add_dot, smul_dot, smul_eq_mul]
  generalize dot c.b v = x at *
  simp only [dot, flat]
  linear_combination -2 * w * hw

theorem vel_mom (h : c.Valid) (u : Vec R) : c.vel (c.mom u) = u :=
  (h.exact_trace rfl (by rw [← mul_assoc, h.g, one_mul]; rfl)).1

theorem rate_vel (h : c.Valid) :
    c.rate (c.vel k) = c.g * c.a * c.phase k := by
  have e := h.a
  rw [denom] at e
  rw [rate, vel, dot_sub, dot_smul, smul_eq_mul, ← add_sub_assoc, dot_sharp,
      ← rb, ← phase]
  linear_combination -(c.phase k) * e

theorem mom_vel (h : c.Valid) : c.mom (c.vel k) = k := by
  rw [mom, h.rate_vel, ← mul_assoc, ← mul_assoc, mul_comm c.gi c.g, h.g, one_mul,
    vel, flat_sub, h.flat_sharp, flat_smul, rb, h.flat_sharp, sub_add_cancel]

end Valid

theorem phase_atSpeed (s : R) : (c.atSpeed s).phase (s • k) = s * c.phase k := by
  unfold phase atSpeed
  rw [dot_smul, smul_eq_mul, mul_add]
  rfl

theorem rate_atSpeed (s : R) : (c.atSpeed s).rate (s • k) = s * c.rate k := by
  rw [rate, dot_smul, smul_eq_mul, rate, mul_add]
  rfl

theorem ham_atSpeed (s : R) :
    (c.atSpeed s).ham (s • k) = s ^ 2 * c.ham k := by
  rw [ham, phase_atSpeed, sharp_smul, dot_smul, smul_dot, ham]
  simp only [atSpeed, sharp, smul_eq_mul]
  ring

theorem vel_atSpeed (s : R) : (c.atSpeed s).vel (s • k) = s • c.vel k := by
  rw [vel, phase_atSpeed, sharp_smul, vel, smul_sub, smul_smul, mul_left_comm s]; rfl

theorem mom_atSpeed (s : R) : (c.atSpeed s).mom (s • k) = s • c.mom k := by
  rw [mom, rate_atSpeed, flat_smul, mom, smul_add, smul_smul, mul_left_comm s]; rfl

end Chart

/-! ## Packet surface -/

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale] {Y : Qpkt}

def halfQ : Qpkt := (2⁻¹ : 𝓡) • (1 : Qpkt)

def chart (Y : Qpkt) : Chart Qpkt :=
  let g := 2 * Y
  let c : Chart Qpkt := ⟨g, grad Y, dt Y, Ring.inverse g, 0, halfQ⟩
  { c with a := Ring.inverse c.denom }

def ham (Y : Qpkt) (k : V) : Qpkt := (chart Y).ham k
def vel (Y : Qpkt) (k : V) : V := (chart Y).vel k
def mom (Y : Qpkt) (v : V) : V := (chart Y).mom v
def mat (Y : Qpkt) : M := (chart Y).mat

def Near (Y : Qpkt) : Prop := ‖2 * Y - 1‖ * ‖K‖ < 1

/-! ### Half -/

@[spend_rule ↓]
theorem norm_halfQ : ‖halfQ‖ = 1 := by
  simp [halfQ, norm_smul]

theorem two_mul_halfQ : 2 * halfQ = 1 := by
  rw [halfQ, two_mul, ← two_smul 𝓡, smul_inv_smul₀ (by norm_num)]

theorem halfQ_mul (x : Qpkt) : halfQ * x = (2⁻¹ : 𝓡) • x := by
  rw [halfQ, smul_mul_assoc, one_mul]

theorem grad_halfQ : grad halfQ = 0 := by
  rw [halfQ, ContinuousLinearMap.map_smul_of_tower, grad_one, smul_zero]

theorem dt_halfQ : dt halfQ = 0 := by
  rw [halfQ, ContinuousLinearMap.map_smul_of_tower, pd_one, smul_zero]

theorem norm_two_Q (x : Qpkt) : ‖2 * x‖ = ‖x‖ := by
  rw [two_mul, ← two_smul 𝓡, norm_smul]
  simp

theorem dist_half (x : Qpkt) : ‖2 * x - 1‖ = ‖x - halfQ‖ := by
  rw [← two_mul_halfQ, ← mul_sub, norm_two_Q]

/-! ### Near geometry -/

theorem near_iff : Near Y ↔ Y ∈ Metric.ball halfQ ‖K‖⁻¹ := by
  rw [Near, dist_half, mem_ball_iff_norm, ← one_div, lt_div_iff₀ (by tfast)]

theorem vel_add (Y k r) : vel Y (k + r) = vel Y k + mv (mat Y) r :=
  (chart Y).vel_add ..

theorem ham_add (Y k r) :
    ham Y (k + r) = ham Y k + dot (vel Y k) r + halfQ * dot r (mv (mat Y) r) :=
  (chart Y).ham_add k r two_mul_halfQ

namespace Near
variable {X : Qpkt}

theorem ball (h : Near Y) : Near X ↔ ‖X - Y‖ < ‖K‖⁻¹ := by
  rw [near_iff, IsUltrametricDist.ball_eq_of_mem (near_iff.mp h), mem_ball_iff_norm]

theorem of_change (hx : Near X) (h : ‖Y - X‖ ≤ Real.exp (-1)) : Near Y :=
  hx.ball.mpr (h.trans_lt (by tfast))

private theorem b_le {δ} (hδ : ‖2 * Y - 1‖ ≤ δ) :
    ‖(chart Y).b‖ ≤ ‖K‖ * δ := by
  have := gradCost ((dist_half Y).symm.trans_le hδ)
  rwa [ContinuousLinearMap.map_sub, grad_halfQ, sub_zero] at this

variable (h : Near Y)
include h

theorem rate_lt : ‖K‖ * ‖2 * Y - 1‖ < 1 := by rw [mul_comm]; exact h

theorem g_lt : ‖(chart Y).g - 1‖ < 1 :=
  (le_mul_of_one_le_left (norm_nonneg _) (by tfast)).trans_lt h.rate_lt

theorem g_le : ‖(chart Y).g‖ ≤ 1 := by
  rw [← sub_add_cancel (chart Y).g 1]
  spend2 [h.g_lt.le]

theorem b_lt : ‖(chart Y).b‖ < 1 := (b_le le_rfl).trans_lt h.rate_lt

theorem t_lt : ‖(chart Y).t‖ < 1 := by
  have := dtCost (dist_half Y).symm.le
  rw [ContinuousLinearMap.map_sub, dt_halfQ, sub_zero] at this
  exact this.trans_lt h.rate_lt

theorem gi_le : ‖(chart Y).gi‖ ≤ 1 := norm_inverse_le h.g_lt

theorem sharp {k : V} {C : ℝ} (hk : ‖k‖ ≤ C) : ‖(chart Y).sharp k‖ ≤ C := by
  unfold Chart.sharp
  spend2? [h.gi_le, hk]
  rw [one_mul, max_self]

theorem rb_lt : ‖(chart Y).rb‖ < 1 := (h.sharp le_rfl).trans_lt h.b_lt

theorem denom_lt : ‖(chart Y).denom - 1‖ < 1 := by
  rw [Chart.denom, add_sub_right_comm]
  spend2? [le_refl ‖(chart Y).g - 1‖, h.b_lt.le, le_refl ‖(chart Y).rb‖]
  rw [one_mul]
  exact max_lt h.g_lt h.rb_lt

theorem a_le : ‖(chart Y).a‖ ≤ 1 := norm_inverse_le h.denom_lt

theorem valid : (chart Y).Valid where
  g := Ring.mul_inverse_cancel _ (near_unit h.g_lt)
  a := Ring.mul_inverse_cancel _ (near_unit h.denom_lt)
  half := two_mul_halfQ

theorem vel_mom (v) : vel Y (mom Y v) = v := h.valid.vel_mom v

theorem mom_vel (k) : mom Y (vel Y k) = k := h.valid.mom_vel k

theorem norm_mat : ‖mat Y‖ ≤ 1 := by
  unfold mat Chart.mat
  spend2 [h.gi_le, h.a_le, h.rb_lt.le]

theorem mat_error {δ} (hδ : ‖2 * Y - 1‖ ≤ δ) :
    ‖mat Y - idMat‖ ≤ max δ ((‖K‖ * δ) ^ 2) := by
  have e : ‖((1, 0), (0, (chart Y).gi)) - idMat‖ ≤ δ := by
    have : ‖(chart Y).gi - 1‖ ≤ δ := (norm_inverse_sub_one_le h.g_lt).trans hδ
    simpa [idMat, Prod.norm_def] using this
  rw [mat, Chart.mat, sub_right_comm]
  spend2? [e, h.a_le, show ‖(chart Y).rb‖ ≤ _ from h.sharp (b_le hδ)]
  rw [max_self, one_mul, sq]

theorem norm_mom {v} (hv : ‖v‖ ≤ 1) : ‖mom Y v‖ ≤ 1 := by
  unfold mom Chart.mom Chart.flat Chart.rate
  spend2 [hv, h.t_lt.le, h.b_lt.le, h.g_le, h.gi_le]

variable {k : V} {C : ℝ} (hc : 1 ≤ C) (hk : ‖k‖ ≤ C)
include hc hk

theorem norm_phase : ‖(chart Y).phase k‖ ≤ C := by
  unfold Chart.phase
  spend2? [hk, h.t_lt.le, h.rb_lt.le]
  rw [one_mul, max_eq_right hc]

theorem norm_vel : ‖vel Y k‖ ≤ C := by
  unfold vel Chart.vel
  spend2? [h.sharp hk, h.a_le, h.rb_lt.le, h.norm_phase hc hk]
  rw [one_mul, mul_one, max_self]

theorem norm_ham : ‖ham Y k‖ ≤ C ^ 2 := by
  unfold ham Chart.ham
  spend2? [hk, h.sharp hk, h.a_le, h.norm_phase hc hk,
    show ‖(chart Y).half‖ ≤ 1 from norm_halfQ.le]
  rw [one_mul, one_mul, sq, max_self]

end Near

/-! ### Disc dependence -/

section

variable {Y : 𝓡 → Qpkt} {k : 𝓡 → V}
variable (h : ∀ x, ‖x‖ < 1 → Near (Y x)) (hy : Disc Y)
include h hy

private theorem disc_gi : Disc (fun x => (chart (Y x)).gi) :=
  ((Disc.const 2).mul hy).inverse (fun x hx => (h x hx).g_lt)

private theorem disc_rb : Disc (fun x => (chart (Y x)).rb) :=
  (hy.cmap grad).fst.prodMk ((disc_gi h hy).mul (hy.cmap grad).snd)

private theorem disc_a : Disc (fun x => (chart (Y x)).a) :=
  (((Disc.const 2).mul hy).add (Asymptotic.Disc.dot_pair (hy.cmap grad) (disc_rb h hy))).inverse
    (fun x hx => (h x hx).denom_lt)

variable (hk : Disc k)
include hk

private theorem disc_phase : Disc (fun x => (chart (Y x)).phase (k x)) :=
  (hy.cmap dt).add (Asymptotic.Disc.dot_pair (disc_rb h hy) hk)

private theorem disc_sharp : Disc (fun x => (chart (Y x)).sharp (k x)) :=
  hk.fst.prodMk ((disc_gi h hy).mul hk.snd)

theorem disc_vel : Disc (fun x => vel (Y x) (k x)) :=
  (disc_sharp h hy hk).sub (((disc_a h hy).mul (disc_phase h hy hk)).smul (disc_rb h hy))

theorem disc_ham : Disc (fun x => ham (Y x) (k x)) :=
  (Disc.const _).mul ((Asymptotic.Disc.dot_pair hk (disc_sharp h hy hk)).sub
    ((disc_a h hy).mul ((disc_phase h hy hk).pow 2)))

theorem disc_mom : Disc (fun x => mom (Y x) (k x)) :=
  (hk.fst.prodMk (((Disc.const 2).mul hy).mul hk.snd)).add
    (((disc_gi h hy).mul ((hy.cmap dt).add (Asymptotic.Disc.dot_pair (hy.cmap grad) hk))).smul
      (hy.cmap grad))

end

namespace Near

variable {X : Qpkt} {C : ℝ} (hx : Near X) (hy : Near Y)
include hx hy

private theorem lip {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [CompleteSpace E] [IsUltrametricDist E]
    (f : Qpkt → E) (hr : RigOn f {Z | Near Z}) (hb : ∀ Z, Near Z → ‖f Z‖ ≤ C) :
    ‖f X - f Y‖ ≤ ‖K‖ * C * ‖X - Y‖ := by
  rw [mul_comm, ← mul_assoc, ← div_inv_eq_mul _ ‖K‖]
  refine WDisc.norm_sub_of_line (fun v hv => ?_) (hy.ball.mp hx)
  have w := WDisc.line Y hv
  have n (z) (hz : ‖z‖ < 1) := hy.ball.mpr (w.lt (by tfast) hz)
  exact .of_bdisc ((hr w.disc n).bdisc (fun z hz => hb _ (n z hz))) (congrArg f w.center)

variable {k : V} (hc : 1 ≤ C) (hk : ‖k‖ ≤ C)
include hc hk

theorem vel_graph : ‖vel X k - vel Y k‖ ≤ ‖K‖ * C * ‖X - Y‖ :=
  hx.lip hy (vel · k) (fun _ d n => disc_vel n d (.const _)) (fun _ h => h.norm_vel hc hk)

theorem ham_graph : ‖ham X k - ham Y k‖ ≤ ‖K‖ * C ^ 2 * ‖X - Y‖ :=
  hx.lip hy (ham · k) (fun _ d n => disc_ham n d (.const _)) (fun _ h => h.norm_ham hc hk)

end Near

/-! ## Polynomial transfer

`Transfer` is a multi-output lemma to transport the chart operations
along relations compatible with ring operations and inverses near
one. Used for macro closure, reserve rate and locality.
-/

def Both {α : Type*} (r : α → α → Prop) (v v' : Vec α) : Prop :=
  r v.1 v'.1 ∧ r v.2 v'.2

structure Transfer (r : Qpkt → Qpkt → Prop) (Y Y' : Qpkt) : Prop where
  vel {v v'} : Both r v v' → Both r (vel Y v) (vel Y' v')
  ham {v v'} : Both r v v' → r (ham Y v) (ham Y' v')
  mom {v v'} : Both r v v' → Both r (mom Y v) (mom Y' v')
  mat : Both (Both r) (mat Y) (mat Y')

end HarmonicTransfer.HamiltonJacobi

namespace HarmonicTransfer.Propagation.AlgRel
open Analysis.AsymptoticField HamiltonJacobi Packet
open scoped FastPack

variable [Scale] {r : Binary} (d : AlgRel r)
include d

section

variable {x x' y y' : V} {f f' : Qpkt}

theorem vadd (hx : Both r x x') (hy : Both r y y') : Both r (x + y) (x' + y') :=
  ⟨d.add hx.1 hy.1, d.add hx.2 hy.2⟩

theorem vsub (hx : Both r x x') (hy : Both r y y') : Both r (x - y) (x' - y') :=
  ⟨d.sub hx.1 hy.1, d.sub hx.2 hy.2⟩

theorem vmul (hf : r f f') (hx : Both r x x') : Both r (f • x) (f' • x') :=
  ⟨d.mul hf hx.1, d.mul hf hx.2⟩

theorem grad (hf : r f f') : Both r (grad f) (grad f') := ⟨d.dz hf, d.da hf⟩

end

theorem transfer {Y Y' : Qpkt} (h : Near Y) (h' : Near Y') (y : r Y Y') :
    Transfer r Y Y' := by
  have dot {v v' w w'} (hv : Both r v v') (hw : Both r w w') : r (dot v w) (dot v' w') :=
    d.add (d.mul hv.1 hw.1) (d.mul hv.2 hw.2)
  have g := d.mul d.two y
  have gi := d.inverse g h.g_lt h'.g_lt
  have sharp {v v'} (hv : Both r v v') : Both r ((chart Y).sharp v) ((chart Y').sharp v') :=
    ⟨hv.1, d.mul gi hv.2⟩
  have b := d.grad y
  have t := d.dt y
  have rb := sharp b
  have a := d.inverse (d.add g (dot b rb)) h.denom_lt h'.denom_lt
  constructor
  · exact fun hv => d.vsub (sharp hv) (d.vmul (d.mul a (d.add t (dot rb hv))) rb)
  · intro v v' hv
    have φ := d.add t (dot rb hv)
    have half : r halfQ halfQ := d.scalar _
    exact d.mul half (d.sub (dot hv (sharp hv)) (d.mul a (d.pow φ 2)))
  · intro v v' hv
    have w := d.vmul (d.mul gi (d.add t (dot b hv))) b
    exact d.vadd ⟨hv.1, d.mul g hv.2⟩ w
  · exact ⟨d.vsub ⟨d.one, d.zero⟩ (d.vmul a (d.vmul rb.1 rb)),
      d.vsub ⟨d.zero, gi⟩ (d.vmul a (d.vmul rb.2 rb))⟩

end HarmonicTransfer.Propagation.AlgRel

namespace HarmonicTransfer.HamiltonJacobi
open Analysis.AsymptoticField Packet Propagation
open scoped FastPack

variable [Scale] {Y : Qpkt}

private theorem macro_rel {w : Width} : AlgRel (unary (RMacro w)) where
  closed := by
    have e {f} : RMacro w f ↔ Macro w f ∧ star f = f :=
      ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
    simp only [unary, e, Set.ofPred_and]
    exact (isClosed_macro.preimage continuous_fst).inter
      (isClosed_eq continuous_fst.star continuous_fst)
  zero := RMacro.zero
  add := RMacro.add
  sub := RMacro.sub
  pd v h := ⟨h.macro.pd v, by rw [← pd_star, h.real]⟩
  da := RMacro.da
  scalar _ := RMacro.one.smul _
  mul := RMacro.mul

namespace Near

variable {w : Width} (h : Near Y) (y : RMacro w Y) {v : V}
include h y

private theorem macro_transfer : Transfer (fun x _ => RMacro w x) Y Y :=
  macro_rel.transfer h h y

theorem macro_mat : MMacro w (mat Y) := (h.macro_transfer y).mat

theorem macro_vel (g : VMacro w v) : VMacro w (vel Y v) := (h.macro_transfer y).vel (v' := v) g

theorem macro_ham (g : VMacro w v) : RMacro w (ham Y v) := (h.macro_transfer y).ham (v' := v) g

theorem macro_mom (g : VMacro w v) : VMacro w (mom Y v) := (h.macro_transfer y).mom (v' := v) g

end Near
end HarmonicTransfer.HamiltonJacobi

/-! ## Locality -/

namespace HarmonicTransfer.HamiltonJacobi
open Analysis.AsymptoticField Set Packet
open scoped FastPack

variable [Scale]

def VAgree (R : Set StripPoint) (x y : V) : Prop :=
  Agree R x.1 y.1 ∧ Agree R x.2 y.2

variable {R : Set StripPoint}

theorem same {f : Qpkt} : Agree R f f := .refl _ _

theorem eq_univ {f g : Qpkt} (h : Agree univ f g) : f = g :=
  Pack.ext (fun i => TrigonometricField.ext (fun x hx => h i x hx trivial))

namespace VAgree
variable {x y z x' y' : V}

theorem refl : VAgree R x x := ⟨same, same⟩

theorem of_eq (e : x = y) : VAgree R x y := e ▸ refl

theorem symm (h : VAgree R x y) : VAgree R y x := ⟨h.1.symm, h.2.symm⟩

theorem trans (h : VAgree R x y) (g : VAgree R y z) : VAgree R x z :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

theorem eq (h : VAgree univ x y) : x = y := Prod.ext (eq_univ h.1) (eq_univ h.2)

theorem add (h : VAgree R x y) (g : VAgree R x' y') :
    VAgree R (x + x') (y + y') := ⟨h.1.add g.1, h.2.add g.2⟩

theorem sub (h : VAgree R x y) (g : VAgree R x' y') :
    VAgree R (x - x') (y - y') := ⟨h.1.sub g.1, h.2.sub g.2⟩

theorem mul (h : VAgree R x y) {f g : Qpkt} (h' : Agree R f g) :
    VAgree R (f • x) (g • y) := ⟨h'.mul h.1, h'.mul h.2⟩

theorem vt (h : VAgree R x y) (ho : IsOpen R) : VAgree R (vt x) (vt y) :=
  ⟨h.1.dt ho, h.2.dt ho⟩

theorem grad {f g} (h : Agree R f g) (ho : IsOpen R) :
    VAgree R (grad f) (grad g) := ⟨h.dz ho, h.da⟩

theorem curlAct (h : VAgree R x y) (g : VAgree R x' y') (ho : IsOpen R) :
    VAgree R (curlAct x x') (curlAct y y') :=
  mul ⟨h.2.neg, h.1⟩ ((g.2.dz ho).sub g.1.da)

theorem mono (h : VAgree R x y) {S} (hs : S ⊆ R) : VAgree S x y := ⟨h.1.mono hs, h.2.mono hs⟩

end VAgree

theorem VAgree.cont {v v' : V} (hv : VAgree R v v') {m m' : Qpkt} (hm : Agree R m m')
    (ho : IsOpen R) : Agree R (cont v m) (cont v' m') :=
  ((hm.dt ho).add ((hm.mul hv.1).dz ho)).add (hm.mul hv.2).da

structure Join (R : Set StripPoint) (Y Y' : Qpkt) : Prop where
  op : IsOpen R
  near : Near Y
  near' : Near Y'
  agree : Agree R Y Y'

namespace Join
variable {Y Y' : Qpkt} (h : Join R Y Y') {k k' : V}
include h

theorem transfer : Transfer (Agree R) Y Y' :=
  (Propagation.agree_rel h.op).transfer h.near h.near' h.agree

theorem ham (hk : VAgree R k k') :
    Agree R (ham Y k) (ham Y' k') :=
  h.transfer.ham hk

theorem vel (hk : VAgree R k k') :
    VAgree R (vel Y k) (vel Y' k') :=
  h.transfer.vel hk

theorem mom (hk : VAgree R k k') :
    VAgree R (mom Y k) (mom Y' k') :=
  h.transfer.mom hk

end Join

/-! Agreement at early times expressed by silence of the difference. -/

def earlyTime : Set StripPoint := {x | Early (Frame.t x)}

theorem earlyOpen : IsOpen earlyTime :=
  isOpen_early.preimage Frame.t.continuous

theorem earlyAgree {a b : Qpkt} : Agree earlyTime a b ↔ Silent (a - b) :=
  ⟨fun h i x hx he => sub_eq_zero.mpr (h i x hx he),
    fun h i x hx he => sub_eq_zero.mp (h i x hx he)⟩

theorem earlyV {x y : V} : VAgree earlyTime x y ↔ VSilent (x - y) :=
  and_congr earlyAgree earlyAgree

theorem Near.early {Y Y'} (h : Near Y) (h' : Near Y') (hs : Silent (Y - Y')) :
    Join earlyTime Y Y' := ⟨earlyOpen, h, h', earlyAgree.mpr hs⟩

theorem Near.response {Y B : Qpkt} {k x : V} {w}
    (h : Near Y) (b : Near B) (mb : RMacro w B) (mk : VMacro w k)
    (g : Good w (Y - B)) (gx : VGood w x) :
    Good w (ham Y (k + x) - ham B k) ∧ VGood w (vel Y (k + x) - vel B k) :=
  have m := sub_add_cancel Y B ▸ g.rm.add mb
  have n := mk.add gx.rm
  have a := h.early b g.silent
  have c : VAgree earlyTime (k + x) k := earlyV.mpr (by simpa using gx.silent)
  ⟨((h.macro_ham m n).sub (b.macro_ham mb mk)).good (earlyAgree.mp (a.ham c)),
   ((h.macro_vel m n).sub (b.macro_vel mb mk)).good (earlyV.mp (a.vel c))⟩

end HarmonicTransfer.HamiltonJacobi

/-!
## Lane mechanics

Here we justify the use of canonical momentum in horizontal equations.
The identity `resid_eq` relates the canonical residual to the physical
axial/angular equations, with the radial-acceleration term. We use
the Legendre transform relation between Hamiltonian and kinetic energy.

Unlike in the pure horizontal solver this does not require the momentum
one-form to be closed: we need the identity also in a formulation
allowing defects.
-/

namespace HarmonicTransfer.HamiltonJacobi
open Analysis.AsymptoticField Packet
open scoped FastPack

/-! ### Legendre transform -/

section
variable {R : Type*} [CommRing R]

/-- Algebraic relations at a surface phase point.
Here b is ∇Y, t = ∂ₜY, a radial velocity/radius,
g = 2Y, H kinetic Hamiltonian. -/
structure Phase (g : R) (b : Vec R) (t : R) (k v : Vec R) (a H : R) : Prop where
  radial : g * a = t + dot v b
  mom₁ : k.1 = v.1 + a * b.1
  mom₂ : k.2 = g * v.2 + a * b.2
  kinetic : 2 * (dot k v - H) = v.1 * v.1 + g * (v.2 * v.2 + a * a)

theorem Chart.Valid.phase_point {c : Chart R} (h : c.Valid) {k v} (hv : c.vel k = v)
    {a} (ha : a = c.gi * c.rate v) :
    Phase c.g c.b c.t k v a (c.ham k) := by
  have hr : c.g * a = c.t + dot v c.b := by
    rw [ha, ← mul_assoc, h.g, one_mul, Chart.rate, dot_comm]
  have hm : k = c.flat v + a • c.b := by
    rw [ha, ← Chart.mom, ← hv, h.mom_vel]
  exact ⟨hr, congrArg Prod.fst hm, congrArg Prod.snd hm,
    (h.exact_trace hm (hr.trans (by rw [dot_comm]))).2⟩

/-- Differentiating the kinetic and radial identities. Terms from
variation of velocity at fixed momentum cancel (envelope theorem).
`dy` is the variation of Y. -/
theorem Phase.envelope {g : R} {b : Vec R} {t : R} {k v : Vec R} {a H : R}
    (h : Phase g b t k v a H) (h2 : IsUnit (2 : R))
    {dy : R} {db : Vec R} {dt : R} {dk dv : Vec R} {da dH : R}
    (hr : 2 * dy * a + g * da = dt + (dot dv b + dot v db))
    (hk : 2 * (dot dk v + dot k dv - dH) =
      dv.1 * v.1 + v.1 * dv.1 +
        (2 * dy * (v.2 * v.2 + a * a) +
          g * (dv.2 * v.2 + v.2 * dv.2 + (da * a + a * da)))) :
    dH = dot v dk - a * (dt + dot v db) + (a ^ 2 - v.2 ^ 2) * dy := by
  rw [dot_comm dk, dot.eq_1 k, h.mom₁, h.mom₂] at hk
  rw [dot.eq_1 dv] at hr
  apply h2.mul_left_cancel
  linear_combination -hk - 2 * a * hr

end

variable [Scale]

/-- Radial velocity / radius. -/
def radial (Y : Qpkt) (v : V) : Qpkt :=
  along v Y * Ring.inverse (2 * Y)

/-- Radial acceleration / radius. -/
def rr (Y : Qpkt) (v : V) : Qpkt :=
  along v (along v Y) * Ring.inverse (2 * Y) - radial Y v ^ 2 - v.2 ^ 2

/-- Momentum residual. Should equal the applied force (in particular,
this includes the negative reduced pressure gradient). -/
def resid (Y : Qpkt) (k : V) : V :=
  vt k + grad (ham Y k) + curlAct (vel Y k) k

structure Canonical (Y p : Qpkt) (k : V) : Prop where
  closed : Closed k
  eqn : vt k + grad (ham Y k) + gpred p = 0

theorem two_unit : IsUnit (2 : Qpkt) :=
  isUnit_iff_exists_inv.mpr ⟨_, two_mul_halfQ⟩

theorem phase_point {Y k v} (h : Near Y) (hv : vel Y k = v) :
    Phase (2 * Y) (grad Y) (dt Y) k v (radial Y v) (ham Y k) :=
  h.valid.phase_point hv (by rw [radial, along_apply, Chart.rate, mul_comm, dot_comm]; rfl)

/-! ### Material differentiation -/

private theorem dbl {d : Qpkt →L[𝓒] Qpkt} (f) : d (2 * f) = 2 * d f := by
  rw [two_mul, map_add, two_mul]

theorem radial_consistency {Y} (h : Near Y) (v) :
    2 * Y * radial Y v = along v Y := by
  rw [radial, mul_left_comm, Ring.mul_inverse_cancel (2 * Y) (near_unit h.g_lt), mul_one]

theorem rr_eq {Y} (h : Near Y) (v) :
    rr Y v = along v (radial Y v) + radial Y v ^ 2 - v.2 ^ 2 := by
  have d := congrArg (along v) (radial_consistency h v)
  rw [along_mul, dbl] at d
  rw [rr, ← d, add_mul, mul_right_comm (2 * Y),
    Ring.mul_inverse_cancel (2 * Y) (near_unit h.g_lt), one_mul,
    mul_right_comm (2 * along v Y), mul_assoc 2, ← radial,
    mul_assoc, ← sq, two_mul, add_comm _ (along v _),
    ← add_assoc, add_sub_cancel_right]

/-! ### Variation

Two trace terms come from varying the graph of the surface: one in the
Hamiltonian, one in the momentum-velocity relation.
-/

def traceY (Y : Qpkt) (v : V) (y : Qpkt) : Qpkt :=
  -(radial Y v * along v y) + (radial Y v ^ 2 - v.2 ^ 2) * y

def driftY (Y : Qpkt) (v : V) (y : Qpkt) : V :=
  (0, 2 * y * v.2) + (Ring.inverse (2 * Y) * (along v y - 2 * y * radial Y v)) • grad Y
    + radial Y v • grad y

def metric (Y : Qpkt) (w : V) : V :=
  (w.1, 2 * Y * w.2) + (Ring.inverse (2 * Y) * dot (grad Y) w) • grad Y

theorem mom_add (Y v w) : mom Y (v + w) = mom Y v + metric Y w := by
  simp only [mom, Chart.mom, Chart.flat, Chart.rate, Prod.fst_add, Prod.snd_add]
  rw [mul_add, dot_add, ← add_assoc, mul_add, add_smul, metric, add_add_add_comm]
  rfl

theorem mat_metric {Y} (h : Near Y) (w) : mv (mat Y) (metric Y w) = w := by
  have t := h.vel_mom (0 + w)
  rwa [mom_add, vel_add, h.vel_mom, zero_add, zero_add] at t

/-- Varied momenta determine varied velocities, given the varied graph. -/
theorem vel_var {Y} (h : Near Y) {v y} {dk dv : V} {dr : Qpkt}
    (hr : 2 * y * radial Y v + 2 * Y * dr = along v y + dot dv (grad Y))
    (hk₁ : dk.1 = dv.1 + (dr * dz Y + radial Y v * dz y))
    (hk₂ : dk.2 = (2 * y * v.2 + 2 * Y * dv.2) + (dr * da Y + radial Y v * da y)) :
    dv = mv (mat Y) (dk - driftY Y v y) := by
  have hd : dr = Ring.inverse (2 * Y) * (along v y - 2 * y * radial Y v) +
      Ring.inverse (2 * Y) * dot (grad Y) dv := by
    rw [← mul_add, sub_add_eq_add_sub, dot_comm, ← hr, add_sub_cancel_left, ← mul_assoc,
      Ring.inverse_mul_cancel (2 * Y) (near_unit h.g_lt), one_mul]
  have hk : dk = metric Y dv + driftY Y v y := by
    rw [metric, driftY]
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        hk₁, hk₂, grad_fst, grad_snd, smul_eq_mul, hd, zero_add] <;>
      rw [add_mul] <;> abel
  rw [hk, add_sub_cancel_right, mat_metric h]

/-- Derivation commuting with horizontal and time derivatives. -/
structure Differential (d : Qpkt →L[𝓒] Qpkt) : Prop where
  mul : ∀ f g, d (f * g) = d f * g + f * d g
  t : ∀ f, d (dt f) = dt (d f)
  z : ∀ f, d (dz f) = dz (d f)
  a : ∀ f, d (da f) = da (d f)

@[simp] theorem vmap_fst (d : Qpkt →L[𝓒] Qpkt) (x : V) : (vmap d x).1 = d x.1 := rfl
@[simp] theorem vmap_snd (d : Qpkt →L[𝓒] Qpkt) (x : V) : (vmap d x).2 = d x.2 := rfl

namespace Differential

theorem pd (w) : Differential (Packet.pd w) :=
  ⟨pd_mul _, pd_comm _ _, pd_comm _ _, pd_da _⟩

theorem angular : Differential da :=
  ⟨da_mul, fun _ => (pd_da ..).symm, fun _ => (pd_da ..).symm, fun _ => rfl⟩

variable {d : Qpkt →L[𝓒] Qpkt}

open ContinuousLinearMap

variable (h : Differential d)
include h

theorem dot_var (x y) :
    d (dot x y) = dot (vmap d x) y + dot x (vmap d y) := by
  rw [dot, map_add, h.mul, h.mul, add_add_add_comm]
  rfl

theorem comp_smul (a : Qpkt) (x) :
    vmap d (a • x) = d a • x + a • vmap d x :=
  Prod.ext (h.mul ..) (h.mul ..)

theorem comp_vt (x) : vmap d (vt x) = vt (vmap d x) :=
  Prod.ext (h.t _) (h.t _)

theorem comp_grad (f) : vmap d (grad f) = grad (d f) :=
  Prod.ext (h.z _) (h.a _)

theorem comp_curl (v k) :
    vmap d (curlAct v k) = curlAct v (vmap d k) + curlAct (vmap d v) k := by
  rw [curlAct, h.comp_smul, map_sub, h.z, h.a]
  apply Prod.ext <;> simp [curlAct]

theorem along_var (v f) : d (along v f) = along v (d f) + dot (vmap d v) (grad f) := by
  rw [along_apply, map_add, h.t, h.dot_var, h.comp_grad, along_apply, add_right_comm, add_assoc]

variable {Y : Qpkt} {k v : V}

theorem ham (hn : Near Y) (hv : vel Y k = v) :
    d (HamiltonJacobi.ham Y k) = dot v (vmap d k) + traceY Y v (d Y) := by
  have p := phase_point hn hv
  have hr := congrArg d p.radial
  have hk := congrArg d p.kinetic
  simp only [map_add, map_sub, h.dot_var, h.comp_grad, h.t, h.mul, ↓dbl] at hr hk
  rw [traceY, along_apply, ← add_assoc, ← sub_eq_add_neg]
  exact p.envelope two_unit hr hk

theorem resid (hn : Near Y) (hv : vel Y k = v) :
    vmap d (HamiltonJacobi.resid Y k) =
      lie v (vmap d k) + grad (traceY Y v (d Y)) + curlAct (vmap d v) k := by
  rw [HamiltonJacobi.resid, hv, map_add, map_add, h.comp_vt, h.comp_grad,
    h.ham hn hv, map_add, h.comp_curl,
    ← add_assoc (vt _), add_add_add_comm, ← add_assoc]
  rfl

theorem vel (hn : Near Y) (hv : HamiltonJacobi.vel Y k = v) :
    vmap d v = mv (mat Y) (vmap d k - driftY Y v (d Y)) := by
  apply vel_var hn (dr := d (radial Y v))
  · rw [← dbl, ← h.mul, radial_consistency hn, h.along_var]
  · change d k.1 = _
    rw [(phase_point hn hv).mom₁, map_add, h.mul, grad_fst, h.z]
    rfl
  · change d k.2 = _
    rw [(phase_point hn hv).mom₂, map_add, h.mul, dbl, h.mul, grad_snd, h.a]
    rfl

end Differential

/-! ### Momentum residual -/

theorem grad_ham {Y k v} (h : Near Y) (hv : vel Y k = v) :
    grad (ham Y k) =
      mv (transp (vgrad k)) v +
      (- (radial Y v • valong v (grad Y)) + (radial Y v ^ 2 - v.2 ^ 2) • grad Y) := by
  apply Prod.ext
  · rw [grad_fst, (Differential.pd _).ham h hv, dot_comm]
    rfl
  · rw [grad_snd, Differential.angular.ham h hv, dot_comm]
    rfl

/-- The canonical residual equals the physical one (A7). -/
theorem resid_eq {Y k v} (h : Near Y) (hv : vel Y k = v) :
    resid Y k =
      (along v v.1, along v (2 * Y * v.2)) + rr Y v • grad Y := by
  have mm : k = (v.1, 2 * Y * v.2) + radial Y v • grad Y :=
    Prod.ext (phase_point h hv).mom₁ (phase_point h hv).mom₂
  rw [resid, hv, grad_ham h hv, ← add_assoc (mv ..), ← sub_eq_add_neg, ← add_assoc, ← add_sub_assoc,
    add_right_comm, sub_add_eq_add_sub, ← valong_skew,
    mm, map_add, valong_smul, ← add_assoc, add_sub_cancel_right,
    add_assoc, ← add_smul, ← add_sub_assoc, ← rr_eq h]
  rfl

theorem resid_add (Y k x) :
    resid Y (k + x) =
      resid Y k + lie (vel Y k) x +
        (grad (halfQ * dot x (mv (mat Y) x)) + curlAct (mv (mat Y) x) (k + x)) := by
  rw [resid, ham_add, map_add, map_add, map_add,
    vel_add, add_curlAct, curlAct_add]
  rw [← add_assoc (vt k + vt x), add_add_add_comm (vt k),
    add_add_add_comm _ _ (_ + _), add_add_add_comm (vt k + _)]
  rfl

theorem Join.res {R Y Y'} (h : Join R Y Y') {k k'} (hk : VAgree R k k') :
    VAgree R (resid Y k) (resid Y' k') :=
  ((hk.vt h.op).add (VAgree.grad (h.ham hk) h.op)).add ((h.vel hk).curlAct hk h.op)

end HarmonicTransfer.HamiltonJacobi

namespace HarmonicTransfer.Asymptotic.Disc

open HarmonicTransfer HamiltonJacobi
open scoped FastPack

theorem resid [Scale] {Y : 𝓡 → Qpkt} {k : 𝓡 → V} (h : ∀ z, ‖z‖ < 1 → Near (Y z))
    (hy : Disc Y) (hk : Disc k) : Disc (fun z => resid (Y z) (k z)) :=
  ((hk.cmap vt).add ((disc_ham h hy hk).cmap grad)).add
    (curlAct (disc_vel h hy hk) hk)

end HarmonicTransfer.Asymptotic.Disc

end

end OAI.MathematicalPhysics.NavierStokes
