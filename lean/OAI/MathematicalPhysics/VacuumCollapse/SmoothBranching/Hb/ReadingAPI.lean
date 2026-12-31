module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Plot

/-!
# Formulas and calculus for marks

Contract `Hb.ReadingAPI`. This gives the basic identities for
reading off calibrated consequences on a `Sample`:

* low-order output formulas including Base;
* consequences at zeros, e.g. phase gradients at gates and
  phase matching at links;
* write residual matching through the jets;
* all on an explicit set of coordinates with ordinary regularity,
  including during joint smooth variations (without even assuming
  the local readout comes from slot procedures).

Matching spacetime phase jets at logic via vacuum, and rank tools,
are treated separately.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false

noncomputable section

open Filter Set Matrix Code
open scoped Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false

/-! ## Index helpers -/

theorem Job.Good.valid {j : Job} (h : j.Good) : j.c.Valid :=
  let ⟨_, hd⟩ := h.2; hd.valid

theorem Job.Good.J {j : Job} (h : j.Good) : 2 ≤ j.d.J :=
  let ⟨_, hd⟩ := h.2; hd.J

theorem Job.Good.depth {j : Job} (h : j.Good) : 1 ≤ j.depth := by
  have := h.J
  unfold Job.depth
  cases j.tier
  · exact le_rfl
  · exact Nat.le_trans (by decide) this

theorem Job.depth_of_top {j : Job} (ht : j.tier = .top) : j.depth = j.d.J := by
  rw [Job.depth, ht]; rfl

theorem Job.depth_of_base {j : Job} (ht : j.tier = .base) : j.depth = 1 := by
  rw [Job.depth, ht]; rfl

def Job.base (j : Job) : Job := {j with tier := .base}

theorem Job.Good.base {j : Job} (h : j.Good) : j.base.Good :=
  h

/-! ## Joint plots on samples -/

/-- Smooth convergence of the sample data at relevant indices.
Measured at order `n`: the data including the phases (whose jets
are to be read) themselves converge at this order. `h` is a joint
variable, sample parameters and spacetime, when relevant. -/
structure TendsSampleAt (j : Job) {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (l : Filter ι) (s : ι → E → Sample) (s₀ : E → Sample) (x : E) : Prop where
  knob : ∀ k ∈ j.keys, TendsCAt n l (fun i y => (s i y).z k) (fun y => (s₀ y).z k) x
  rate : ∀ p ∈ j.c.nodes, TendsCAt n l (fun i y => (s i y).rate p) (fun y => (s₀ y).rate p) x
  gate : ∀ a ∈ j.c.gates, TendsCAt n l (fun i y => (s i y).gate a) (fun y => (s₀ y).gate a) x
  scale : ∀ a ∈ j.c.gates, TendsCAt n l (fun i y => (s i y).scale a) (fun y => (s₀ y).scale a) x
  frame : ∀ a ∈ j.c.gates, TendsCAt n l (fun i y => (s i y).frame a) (fun y => (s₀ y).frame a) x

  g : ∀ c ∈ j.c.cords,
    TendsCAt n l (fun i h => (s i h.1).g h.2)
      (fun h => (s₀ h.1).g h.2) (x, (s₀ x).event c)
  U : ∀ w ∈ j.c.sockets,
    TendsCAt n l (fun i h => (s i h.1).U w h.2)
      (fun h => (s₀ h.1).U w h.2) (x, (s₀ x).event w.cord)
  v : j.tier = .top → ∀ a ∈ j.c.writes,
    TendsCAt n l (fun i h => (s i h.1).v a h.2)
      (fun h => (s₀ h.1).v a h.2) (x, (s₀ x).gate a)

/-- Agreement on all relevant data. Does not track offsets. -/
structure Sample.Agrees (s s' : Sample) (j : Job) : Prop where
  knob : ∀ k ∈ j.keys, ¬ k.isOffset → s.z k = s'.z k
  rate : ∀ p ∈ j.c.nodes, s.rate p = s'.rate p
  gate : ∀ a ∈ j.c.gates, s.gate a = s'.gate a
  scale : ∀ a ∈ j.c.gates, s.scale a = s'.scale a
  frame : ∀ a ∈ j.c.gates, s.frame a = s'.frame a
  g : ∀ c ∈ j.c.cords, s.g =ᶠ[𝓝 (s.event c)] s'.g
  U : ∀ w ∈ j.c.sockets, s.U w =ᶠ[𝓝 (s.event w.cord)] s'.U w
  v : j.tier = .top → ∀ a ∈ j.c.writes, s.v a =ᶠ[𝓝 (s.gate a)] s'.v a

section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (j : Job) (n : ℕ) (l : Filter ι)

def TendsTiltsAt (v : ι → E → TiltKey → ℝ) (v₀ : E → TiltKey → ℝ)
    (x : E) : Prop :=
  ∀ k ∈ j.tilts, TendsCAt n l (fun i y => v i y k) (fun y => v₀ y k) x

variable (s : ι → E → Sample) (s₀ : E → Sample) (x : E)

/-- Consequences of smooth convergence on sample data. -/
structure TendsReadingsAt : Prop where
  event : ∀ c ∈ j.c.cords, TendsCAt n l (fun i y => (s i y).event c)
    (fun y => (s₀ y).event c) x
  cutPhase : ∀ e ∈ j.c.links, ∀ bside,
    TendsCAt n l (fun i y => (s i y.1).cutPhase e bside y.2)
      (fun y => (s₀ y.1).cutPhase e bside y.2) (x, 0)
  coords : ∀ e ∈ j.c.links,
    TendsCAt n l (fun i y => (s i y.1).linkCoords j.d e y.2)
      (fun y => (s₀ y.1).linkCoords j.d e y.2) (x, 0)

  chart : ∀ a ∈ j.c.gates,
    TendsCAt n l (fun i y => (s i y.1).chart j.d a y.2)
      (fun y => (s₀ y.1).chart j.d a y.2) (x, 0)
  metric : ∀ a ∈ j.c.gates,
    TendsCAt n l (fun i y => (s i y.1).metric j.d a y.2)
      (fun y => (s₀ y.1).metric j.d a y.2) (x, 0)
  phase : ∀ a ∈ j.c.arms,
    TendsCAt n l (fun i y => (s i y.1).phase j.d a y.2)
      (fun y => (s₀ y.1).phase j.d a y.2) (x, 0)
  writeError : j.tier = .top → ∀ a ∈ j.c.writes,
    TendsCAt n l (fun i y => (s i y.1).writeError j.d a y.2)
      (fun y => (s₀ y.1).writeError j.d a y.2) (x, 0)
  margins : 1 ≤ n → (s₀ x).Margins j →
    (∀ᶠ y in 𝓝 x, (s₀ y).Margins j) ∧ (∀ᶠ y in l ×ˢ 𝓝 x, (s y.1 y.2).Margins j)
  eval {v v₀} (hv : TendsTiltsAt j n l v v₀ x)
      {m} (hn : m + j.depth ≤ n) {r} (hr : r ∈ j.rows) :
    TendsCAt m l (fun i y => (s i y).eval j.d (v i y) r)
      (fun y => (s₀ y).eval j.d (v₀ y) r) x

end

/-! ## Reading rules -/

class ReadingAPI : Prop where
  -- coordinate calculus
  cd_linkLat (d z e) : ContDiff ℝ ∞ (linkLat d z e)
  cd_quotient (d z a) : ContDiff ℝ ∞ (quotient d z a)
  cd_chart (s : Sample) (d a) : ContDiff ℝ ∞ (s.chart d a)
  cd_targetLink (d tilt e) : ContDiff ℝ ∞ (targetLink d tilt e)
  cd_targetPhase (d z a) : ContDiffAt ℝ ∞ (targetPhase d z a) 0

  linkLat_zero (d z e) : linkLat d z e 0 = 0
  quotient_zero (d z a) : quotient d z a 0 = z (.quotient a 0)
  linkCoords_zero (s : Sample) (d e) : s.linkCoords d e 0 = 0
  chart_zero (s : Sample) (d a) : s.chart d a 0 = s.gate a
  jac_chart (s : Sample) (d a) : jacmat (s.chart d a) 0 = s.frame a

  targetLink_coeff (d tilt e) {m : DKey 3} (hm : m.card ≤ d.J) :
    Taylor.coeff (targetLink d tilt e) m = Taylor.coeff (d.target e) m + tilt (.jet e m)
  targetPhase_zero (d z a) : targetPhase d z a 0 = 0
  targetPhase_grad (d z a) : grad (targetPhase d z a) 0 = d.normal a
  targetPhase_piece (d z) {a : Arm} (ha : a.gate.kind ≠ .write) (x) :
    Taylor.piece 2 (fun y => targetPhase d z a (tx 0 y)) x =
      -z (.special a.gate) * d.normal a 0 * (x ⬝ᵥ x)

  -- regular samples
  regular_base {s : Sample} {j} (hj : j.Good) (h : s.Regular j) :
    s.Regular j.base

  metric_zero {s : Sample} {j a} (h : s.Regular j) (ha : a ∈ j.c.gates) :
    s.metric j.d a 0 = eta 4
  cd_metric {s : Sample} {j a} (h : s.Regular j) (ha : a ∈ j.c.gates) :
    ContDiffAt ℝ j.depth (s.metric j.d a) 0
  cd_phase {s : Sample} {j a} (h : s.Regular j) (ha : a ∈ j.c.arms) :
    ContDiffAt ℝ j.depth (s.phase j.d a) 0
  optical_phase {s : Sample} {j a} (hj : j.Good) (h : s.Regular j) (ha : a ∈ j.c.arms) :
    ∀ᶠ y in 𝓝 0, Optical (s.metric j.d a.gate) (s.phase j.d a) y

  -- First-order formulas
  eval_root (s : Sample) (d tilt e) :
    s.eval d tilt (.root e) = s.U (.link e .stable) (linkEvent s.z e)
  eval_link_zero {j : Job} (hj : j.Good) (s : Sample) {e} (he : e ∈ j.c.links) :
    s.eval j.d 0 (.link e 0) =
      s.U (.link e .unstable) (linkEvent s.z e) - s.U (.link e .stable) (linkEvent s.z e)
  eval_link_grad {s : Sample} {j} (hj : j.Good) (h : s.Regular j)
      {e} (he : e ∈ j.c.links) (i) :
    s.eval j.d 0 (.link e {i}) =
      sp (grad (s.U (.link e .unstable)) (linkEvent s.z e)) i -
        sp (grad (s.U (.link e .stable)) (linkEvent s.z e)) i

  eval_phase_zero (s : Sample) (d tilt a) :
    s.eval d tilt (.phase a 0) = s.U (.arm a) (s.gate a.gate)
  eval_phase_grad {s : Sample} {j} (hj : j.Good) (h : s.Regular j)
      {a} (ha : a ∈ j.c.arms) (tilt i) :
    s.eval j.d tilt (.phase a {i}) =
      sp ((s.frame a.gate)ᵀ *ᵥ grad (s.U (.arm a)) (s.gate a.gate)) i - sp (j.d.normal a) i

  mk_base {s : Sample} {j : Job} (hj : j.Good) (hs : s.Regular j.base)
      (h0 : ∀ x ∈ j.c.sockets, s.U x (s.event x.cord) = 0)
      (hl : ∀ e ∈ j.c.links,
        grad (s.U (.link e .unstable)) (linkEvent s.z e) =
          grad (s.U (.link e .stable)) (linkEvent s.z e))
      (hp : ∀ a ∈ j.c.arms,
        (s.frame a.gate)ᵀ *ᵥ grad (s.U (.arm a)) (s.gate a.gate) = j.d.normal a) :
    s.ZeroRows j.base 0

  fderiv_linkCoords {s : Sample} {j} (hj : j.Good) (hs : s.Regular j)
      {e} (he : e ∈ j.c.links) (h) :
    fderiv ℝ (s.linkCoords j.d e) 0 h =
      tx (sp (grad (s.U (.link e .stable)) (linkEvent s.z e)) ⬝ᵥ h)
        (Matrix.of (fun i k => s.z (.x e i {k})) *ᵥ h)

  -- at zeros
  rows_base {s : Sample} {j tilt} (hj : j.Good) (h : s.ZeroRows j tilt) :
    s.ZeroRows j.base tilt
  rate {s : Sample} {j tilt} (ht : j.tier = .top) (h : s.ZeroRows j tilt) {n}
      (hn : n ∈ j.c.nodes) : s.rate n = j.d.rate n
  socket_zero {s : Sample} {j} (hj : j.Good) (h : s.ZeroRows j 0)
      {x} (hx : x ∈ j.c.sockets) :
    s.U x (s.event x.cord) = 0
  root {s : Sample} {j tilt} (h : s.ZeroRows j tilt) {e} (he : e ∈ j.c.links) :
    s.U (.link e .stable) (linkEvent s.z e) = 0
  phase_zero {s : Sample} {j tilt} (h : s.ZeroRows j tilt) {a} (ha : a ∈ j.c.arms) :
    s.U (.arm a) (s.gate a.gate) = 0
  phase_grad {s : Sample} {j tilt} (hj : j.Good) (hs : s.Regular j)
      (h : s.ZeroRows j tilt) {a} (ha : a ∈ j.c.arms) :
    (s.frame a.gate)ᵀ *ᵥ grad (s.U (.arm a)) (s.gate a.gate) = j.d.normal a

  link_grad {s : Sample} {j} (hj : j.Good) (hs : s.Regular j) (h : s.ZeroRows j 0)
      {e} (he : e ∈ j.c.links) :
    grad (s.U (.link e .unstable)) (linkEvent s.z e) =
      grad (s.U (.link e .stable)) (linkEvent s.z e)

  -- Through the jets, write and link
  writeError_coeff {s : Sample} {j tilt} (hj : j.Good) (ht : j.tier = .top)
      (hs : s.Regular j) (h : s.ZeroRows j tilt) {a} (ha : a ∈ j.c.writes)
      {m : DKey 4} (hm : m.card ≤ j.d.J) :
    Taylor.coeff (s.writeError j.d a) m = 0
  linkError_coeff {s : Sample} {j tilt} (hj : j.Good) (hs : s.Regular j)
      (h : s.ZeroRows j tilt) {e} (he : e ∈ j.c.links)
      {f : V 3 → ℝ} (hf : ContDiffAt ℝ j.depth f 0)
      (hf' : ∀ m : DKey 3, m.card ≤ j.depth →
        Taylor.coeff f m = Taylor.coeff (j.d.target e) m + tilt (.jet e m))
      {m : DKey 3} (hm : m.card ≤ j.depth) :
    Taylor.coeff (s.linkError j.d e f) m = 0

  -- congruence
  agrees_event {s s' : Sample} {j} (h : s.Agrees s' j) {c} (hc : c ∈ j.c.cords) :
    s.event c = s'.event c
  agrees_symm {s s' : Sample} {j} (h : s.Agrees s' j) : s'.Agrees s j
  agrees_eval {s s' : Sample} {j} (h : s.Agrees s' j) {tilt tilt'}
      (ht : EqOn tilt tilt' ↑j.tilts) {r} (hr : r ∈ j.rows) :
    s.eval j.d tilt r = s'.eval j.d tilt' r
  agrees_margins {s s' : Sample} {j} (h : s.Agrees s' j) (hs : s.Margins j) : s'.Margins j
  agrees_regular {s s' : Sample} {j} (h : s.Agrees s' j) (hs : s.Regular j) : s'.Regular j

  -- convergence
  tends {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {j : Job} {n} {l : Filter ι} {s} {s₀ : E → Sample} {x}
      (h : TendsSampleAt j n l s s₀ x) (hj : j.Good)
      (hs : ∀ a ∈ j.c.gates, (s₀ x).scale a ≠ 0) :
    TendsReadingsAt j n l s s₀ x

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
