module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

/-!
# The functional setup for nonlinear rendering

The compact nonlinear argument of [V] G4–G5 in our formulation,
with abstract inputs (verified for Einstein later). Two main goals:

* `Script.Near.solve` — render the raw solution with smoother settings,
  achieving high regularity after subtracting a cusp packet's singular part.
* `Script.Near.control` — controlled surjectivity in compact form, for
  comparison to the augmented seam Fredholm problem.

Both depend on `Score.Raw.precondition`, our Fredholm upgrade from low test
solutions at raw (cf. [V] G1, G5).

Basic notation:

* Studio: fixed spaces and para apparatus of `Packet`.
* Score at trial g in environment z (e.g. smoothed settings).
  Think equation F(g) = W g - R = 0 (z suppressed), W the para wave at g.
  Variation F'(g) v = W v - D v. We exploit that the maps into coefficients
  and R are smooth at good levels, **not** assuming smoothness of the
  solution map.
* Play message/profile p: cusp S p generates packet K p solving W (K p) = 0.
  Rendered solution: g = Φ p := solve R + K p. This prescribes g modulo a
  high-regularity remainder.
* Smooth residual R - W c (c a third input, a smoother *center*, not a solution).
  We arrange for it to be tiny by linearization at raw. To find p and g solving
  g = Φ p shift unknown and target by c. Since W (Φ p - c) equals this residual,
  we can make Φ p - c itself small: approximate low homogeneous solutions by
  packets. This gives a Schauder argument. The control result is a linear variant.
* Display: compact-equation problem for v, also tracking a readout r v = linearized rates.
  Two such problems: low at raw to construct a preconditioner; at working
  regularity for rendered solutions to show control. See `Formal.identify`
  for replaying augmented linearized solutions into this last display.

No estimates needed here on the size of the chosen messages, no need
to propagate high solution bounds uniformly as settings degenerate to raw.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

noncomputable section
open scoped Price
set_option autoImplicit false
open scoped Accelerate FastAdditive

section
open Wave Torus HScale Band

/-- Spaces and depths. The staircase of spatial depths here anticipates
two small residual arguments. We first construct a preconditioner with
`extra` regularity. Paying losses to estimate the nonlinear residual
and solve yields solutions close through `strong`. Now pay a similar
loss to estimate linear residuals and solve with control at `floor`. -/
structure Studio (ι : Type) [Fintype ι] extends Band ι where
  /-- One less than working time regularity. -/
  k : ℕ
  /-- Working spatial regularity. -/
  floor : ℝ
  /-- Low solver seam, for the control approximation. -/
  ctrl : ℝ
  /-- Strong spatial regularity in the compact argument. -/
  strong : ℝ
  /-- Low solver seam, for the fixed point. -/
  render : ℝ
  /-- Extra spatial regularity available for the raw preconditioner. -/
  extra : ℝ
  /-- Low solver seam for preconditioning. -/
  raw : ℝ
  /-- High base seam. -/
  high : ℝ
  /-- Highest seam. -/
  top : ℝ

  long : 5 ≤ k
  room : 40 ≤ floor
  control : floor ≤ ctrl - (2*k+3)
  ctrl_le : ctrl + 1 ≤ strong
  gain : strong ≤ render - (2*k+3)
  render_le : render + 1 ≤ extra
  before : extra ≤ raw - (2*k+3)
  raw_le : raw ≤ high
  endgame : high + 2 ≤ top

variable {ι : Type} [Fintype ι]

namespace Studio
variable (s : Studio ι)

/-- Working room (periodic displacement with k+1 time derivatives
taking values in spatial H^floor). -/
abbrev X := reel (ι := ι) s.L (s.k+1) s.floor
/-- Much lower working room. -/
abbrev X₀ := reel (ι := ι) s.L 5 20
/-- Where we want convergence of rendered solutions. -/
abbrev Strong := reel (ι := ι) s.L (s.k+2) s.strong
/-- Still more spatial regularity, for corrections at the raw solution. -/
abbrev Extra := reel (ι := ι) s.L (s.k+2) s.extra
/-- Corresponding force room. -/
abbrev F (r : ℝ) := reel (ι := ι) s.L s.k (r-1)
/-- Coefficient room. -/
abbrev tones := Render.tones (ι := ι) s.L s.k

scoped macro &"studioDepth " s:term : tactic =>
  `(tactic| price only [Studio.room $s, Studio.control $s, Studio.ctrl_le $s,
    Studio.gain $s, Studio.render_le $s, Studio.before $s, Studio.raw_le $s,
    Studio.endgame $s])

theorem extra_strong : s.Extra.Lin s.Strong (fun x => x) :=
  (Wave.Acc ι).cycle_lower _ le_rfl (by studioDepth s)

theorem compact : s.Strong.Compact s.X (fun x => x) :=
  compact_reel _ s.pos (Nat.lt_succ_self _) (by studioDepth s)

theorem strong_X : s.Strong.Lin s.X (fun x => x) := s.compact.lin

theorem extra_X : s.Extra.Lin s.X (fun x => x) := s.extra_strong.trans s.strong_X

theorem low_compact : s.X.Compact s.X₀ (fun x => x) :=
  compact_reel _ s.pos (Nat.lt_succ_of_le s.long) (by studioDepth s)

theorem low : s.X.Lin s.X₀ (fun x => x) := s.low_compact.lin

theorem base_low : s.X₀.Lin s.base (fun x => x) :=
  (Wave.Acc ι).cycle_lower _ (by decide) (by norm_num)

theorem base_X : s.X.Lin s.base (fun x => x) := s.low.trans s.base_low

theorem force_lower (r) : (s.F r).Lin (s.forcesAt r) (fun x => x) :=
  (Wave.Acc ι).cycle_lower _ (Nat.zero_le _) le_rfl

theorem extra_trace {u} (hu : s.Extra.Has u) (hc : s.Clear u) {r} (hr : r ≤ s.extra) :
    s.Trace r u :=
  hc.trace (hu.lower (by omega) hr)

end Studio

/-- Data at one trial. V is the finite dimensional space of rate
outputs; P the vector space of allowed profiles. -/
structure Score (s : Studio ι) (V P : Type) where
  /-- Principal operator. -/
  a : LinearEq ι
  /-- Remainder. -/
  R : Reel ι
  /-- Remainder of the linearized operator. -/
  D : Reel ι → Reel ι
  /-- Linearized mark outputs. -/
  read : Reel ι → V
  /-- Cusp signals. -/
  S : P → Reel ι

namespace Score
open scoped Studio

variable {s : Studio ι} {V P : Type}
variable (d : Score s V P)

abbrev W := s.W d.a
abbrev solve := s.solve d.a s.top
abbrev aPath := slice d.a

/-- Control packet. -/
def K (p : P) := s.packet d.a s.top (d.S p)

/-- Rendered update Φ, affine in message p. -/
def phi (p : P) := d.solve d.R + d.K p

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup P] [Module ℝ P]

/-- Basic hypotheses both at the base point and during rendering. -/
structure Live : Prop where
  top : s.High d.a s.top
  coeff : s.tones.Has d.aPath
  seed (p) : s.Seed d.a s.top (d.S p)
  trace (p) : s.Trace s.raw (d.S p)
  column : Column d.S
  high : s.High d.a s.high
  read : s.X₀.Lin (Room.full V) d.read

/-- Rendering is available (requires smooth settings). -/
structure Ready : Prop extends d.Live where
  rem : (s.F s.top).Has d.R
  fixed : s.cut d.R = d.R

namespace Live
variable {d} (h : d.Live)
include h

theorem wave : s.base.Lin s.toBand.forces d.W := h.top.ready.comp.wave

theorem packets : s.Packets d.a s.raw d.K :=
  h.top.split.packets (by studioDepth s) h.column h.seed h.trace

theorem packet_extra (p) : s.Extra.Has (d.K p) :=
  (h.packets.solves p).upgrade (by studioDepth s) s.before h.coeff (Room.has_zero _)

theorem packet_X (p) : s.X.Has (d.K p) := s.extra_X.has (h.packet_extra p)

theorem convex (c : Reel ι) :
    Convex ℝ (Set.range fun p => d.phi p - c) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b _ _ e
  let k := h.packets.toColumn
  refine ⟨a • p + b • q, ?_⟩
  unfold phi
  beta_reduce
  rw [k.map_add, k.map_smul, k.map_smul, show b = 1 - a by price only [e]]
  simp only [sub_smul, smul_sub, smul_add, one_smul]; abel

end Live

namespace Ready
variable {d} (h : d.Ready)
include h

theorem force : (s.forcesAt s.top).Has d.R := (s.force_lower _).has h.rem

theorem solved : s.Solves d.a s.top (d.solve d.R) d.R :=
  (h.top.split.solves h.force).rhs h.fixed

/-- Φ solves the para equation with the remainder as force. -/
theorem solves (p) : s.Solves d.a s.raw (d.phi p) d.R :=
  ((h.solved.lower (by studioDepth s)).add (h.toLive.packets.solves p)).rhs (add_zero _)

theorem tail_solves (p) : s.Solves d.a s.top (d.phi p - d.S p) (d.R - d.W (d.S p)) := by
  rw [phi, K, packet, ← add_sub_assoc, sub_right_comm, add_sub_cancel_right]
  exact h.solved.sub (h.top.split.denoise (h.seed p))

/-- Subtract the prescribed cusp to leave a tail at top spatial regularity. -/
theorem tail (p) : (traj s.L 0 s.top).Has (duo (d.phi p - d.S p)) :=
  (h.tail_solves p).lift (by studioDepth s) (h.force.sub (h.seed p).high)

theorem duo_tail (p) : duo (d.phi p - d.S p) + duo (d.S p) = duo (d.phi p) := by
  rw [(lin_duo ..).map_sub (h.solves p).has (h.seed p).has, sub_add_cancel]

end Ready

section
variable {d} [DecidableEq ι]

/-- Hypotheses for continuity of Φ, along a converging family of
ready scores. (Used at fixed, already smooth settings.) -/
structure Follow (u : ℋ (Score s V P)) (d : Score s V P) : Prop where
  limit : d.Ready
  ev : Ev u.Ready
  decay : s.Decay d.a s.high
  jets : JetsCv 100 Set.univ u.a d.a
  coeff : s.tones.Con u.aPath d.aPath
  R : (s.F s.top).Con u.R d.R
  cusp (p) : (traj s.L 0 s.render).Con (duo (u.S p)) (duo (d.S p))
  wave (p) : (s.forcesAt s.top).Con (u.W (u.S p)) (d.W (d.S p))

namespace Follow
variable {u : ℋ (Score s V P)} (h : Follow u d)
include h

/-- **Continuity of Φ** with fixed message p, into the stronger space.
The top tails converge spatially at a slightly lower level (`High.con`).
After adding back cusps, recover time derivatives by the wave equation. -/
theorem phi (p) : s.Strong.Con (u.phi p) (d.phi p) := by
  have tail := h.limit.high.con h.decay h.jets
    ((s.tones_lower (Nat.zero_le _)).con h.coeff) s.endgame (h.limit.tail_solves p)
    (by evt [h.ev] with h; exact h.tail_solves p)
    (((s.force_lower _).con h.R).sub (h.wave p))
  refine upgrade_con (h.limit.solves p).toClear
    (by evt [h.ev] with h; exact (h.solves p).toClear) (by studioDepth s) s.gain ?_ h.coeff ?_
  · exact ((tail.lower le_rfl (by studioDepth s)).add (h.cusp p)).congr
      (by evt [h.ev] with h; exact h.duo_tail p) (h.limit.duo_tail p)
  · exact (h.R.lower le_rfl (by studioDepth s)).congr
      (by evt [h.ev] with h; exact (h.solves p).wave.symm) (h.limit.solves p).wave.symm

end Follow
end

/-! ## Linearized equation: smoothing gain -/

/-- D is smoothing — through the range of time depths we need — as a
map from low spatial regularity. Used at raw and at rendered solutions;
not required uniformly. -/
structure Gain : Prop extends d.Live where
  Dlin {j : ℕ} (hl : 4 ≤ j) (hj : j ≤ s.k) :
    (reel s.L (j+1) 20).Lin (reel s.L j (s.raw-1)) d.D
  cutD (v) : s.X₀.Has v → s.cut (d.D v) = d.D v

namespace Gain
variable {d} (h : d.Gain)
include h

theorem lowD : s.X₀.Lin (reel s.L 4 (s.raw-1)) d.D :=
  h.Dlin le_rfl ((Nat.le_succ _).trans s.long)

theorem workD : s.X.Lin (s.F s.raw) d.D :=
  ((Wave.Acc ι).cycle_lower _ le_rfl (by studioDepth s)).trans
    (h.Dlin ((Nat.le_succ _).trans s.long) le_rfl)

/-- Bootstrap for linearized solutions u, also allowing an external
input v. Key: it's enough to know the raw seam and X₀ regularity of u;
the equation gains one time derivative and spatial regularity. -/
theorem boost {u v} (hu : s.X₀.Has u) (hv : s.X.Has v)
    (hs : s.Solves d.a s.raw u (d.D (u + v))) :
    s.Extra.Has u := by
  have step {j : ℕ} (hl : 4 ≤ j) (hj : j ≤ s.k)
      (hu : (reel s.L (j+1) 20).Has u) :
      (reel s.L (j+2) s.extra).Has u :=
    hs.upgrade (by studioDepth s)
      (by price only [s.before, hj])
      ((s.tones_lower hj).has h.coeff)
      ((h.Dlin hl hj).has (hu.add (hv.lower (Nat.succ_le_succ hj) (by studioDepth s))))
  have all {j} (hl : 4 ≤ j) (hj : j ≤ s.k) : (reel s.L (j+2) s.extra).Has u := by
    induction j, hl using Nat.le_induction with
    | base => exact step le_rfl hj hu
    | succ _ hl ih =>
      exact step (Nat.le_succ_of_le hl) hj
        ((ih (Nat.le_of_succ_le hj)).lower le_rfl (by studioDepth s))
  exact all ((Nat.le_succ _).trans s.long) le_rfl

end Gain

/-! ## Linearized render map using cusp variations -/

/-- A compact H such that v ↦ H v gives the right wave forcing D v
(thus v = H v solves the homogeneous linearized equation). -/
structure Parametrix (H : Reel ι → Reel ι) : Prop where
  compact : s.X.Compact s.X H
  solves (v) : s.X.Has v → s.Solves d.a s.ctrl (H v) (d.D v)

/-- Inputs for constructing one from the formal variation L of the cusp.
Need the differentiated wave cancellation modulo high, but need *no*
bounds at high and no bounds along the rendering sequence here. -/
structure Formal (L : Reel ι → Reel ι) : Prop extends d.Gain where
  Llin : s.X.Lin s.base L
  traceL (v) : s.X.Has v → s.Trace s.raw (L v)
  highD (v) : s.X.Has v → (s.forcesAt s.high).Has (d.D v - d.W (L v))

/-- Add a high regularity correction to L. -/
def lift (L : Reel ι → Reel ι) (v) :=
  L v + s.solve d.a s.high (d.D v - d.W (L v))

namespace Formal
variable {d} {L} (h : d.Formal L) {v : Reel ι}
include h

private theorem weak : s.X.Lin s.toBand.forces d.D :=
  h.toGain.workD.trans ((Wave.Acc ι).cycle_lower _ (Nat.zero_le _) (by studioDepth s))

theorem solves (hv : s.X.Has v) : s.Solves d.a s.raw (d.lift L v) (d.D v) := by
  have hl : s.Solves d.a s.raw (L v) (d.W (L v)) := ⟨h.traceL _ hv, rfl, h.high.ready⟩
  apply (hl.add ((h.high.split.solves (h.highD _ hv)).lower s.raw_le)).rhs
  rw [(s.cut_lin ..).map_sub (h.weak.has hv) (h.toLive.wave.has hl.has),
    h.cutD _ (s.low.has hv), W, hl.ready.comp.cut_wave hl.has, add_sub_cancel]

/-- `L + solve_high (D - W L)` gives a good linearized render operator.
Closed graph gives continuity into high forces in the formula, then we
bootstrap by wave identity to get compactness. -/
theorem parametrix : d.Parametrix (d.lift L) := by
  refine ⟨?_, fun _ hv => (h.solves hv).lower (by studioDepth s)⟩
  have lin := (h.weak.sub (h.Llin.trans h.toLive.wave)).lift
    ((Wave.Acc ι).cycle_lower _ le_rfl (by studioDepth s)) h.highD
  have base : s.X.Lin s.base (d.lift L) := h.Llin.add (lin.trans h.high.split.base_lin)
  have strong := base.lift (s.strong_X.trans s.base_X)
    (fun _ hv => (h.solves hv).upgrade (by studioDepth s) (by studioDepth s)
      h.coeff (h.toGain.workD.has hv))
  exact strong.post_compact s.compact

/-- Compare a linearized solution v controlled with profile change p.
Given low regularity, the equation, rough trace for the cusp variation and
high trace for the differentiated tail, v must equal the lifted
variation plus the control packet. -/
theorem identify (hv : s.X₀.Has v) (hc : s.Clear v) (p : P) (hw : d.W v = d.D v)
    (hl : s.Trace s.raw (L v))
    (ht : (Ybox s.high).Has (edge (v - L v - d.S p))) :
    s.X.Has v ∧ v - d.lift L v = d.K p := by
  -- Bootstrap v.
  have tail : s.Trace s.high (v - L v - d.S p) :=
    ⟨(hc.sub hl.toClear).sub (h.seed p).toClear, ht⟩
  have tr := ((tail.lower s.raw_le).add (h.trace p)).add hl
  rw [sub_add_cancel, sub_add_cancel] at tr
  have sol : s.Solves d.a s.raw v (d.D v) := ⟨tr, hw, h.high.ready⟩
  have hx := s.extra_X.has (h.toGain.boost hv s.X.has_zero (by rw [add_zero]; exact sol))
  refine ⟨hx, sub_eq_zero.mp ?_⟩
  -- Difference solves homogeneous wave; by cancellation its trace
  -- is high, so it vanishes by uniqueness there.
  have hom := (sol.sub (h.solves hx)).sub (h.toLive.packets.solves p)
  rw [sub_self, sub_self] at hom
  apply Solves.zero _ h.high.split.one h.high.bij.1
  refine ⟨?_, hom.wave, hom.ready⟩
  have e : v - d.lift L v - d.K p = v - L v - d.S p -
      s.solve d.a s.high (d.D v - d.W (L v)) + d.solve (d.W (d.S p)) := by
    unfold lift K packet solve W
    abel
  rw [e]
  exact (tail.sub (h.high.split.solves (h.highD _ hx)).toTrace).add
    (((h.top.split.denoise (h.seed p)).lower (by studioDepth s)).toTrace)

end Score.Formal
end

/-! ## Displays and the raw preconditioner -/

open scoped Studio

section
open Room Function

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup P] [Module ℝ P]

section Fredholm

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The system
`(x - H x - K p, r x) = target`
on a displacement room, with compact perturbation, controls and rates. -/
structure Display (X : Room E) (H : E → E) (r : E → V) (K : P → E) : Prop where
  compact : X.Compact X H
  read : X.Lin (Room.full V) r
  column : Column K
  has p : X.Has (K p)

/-- Hitting: we can solve to error < 1/2 on the unit ball (writing
the displacement unknown x as correction w plus displacement target). -/
def Hits (X : Room E) (H : E → E) (r : E → V) (K : P → E) : Prop :=
  ∀ y : X.B × V, ‖y‖ ≤ 1 → ∃ w p, X.Has w ∧
    let x := w + X.val y.1
    ‖X.pack (H x - w + K p)‖ < 1/2 ∧ ‖r x - y.2‖ < 1/2

variable {X : Room E} {H : E → E} {r : E → V} {K : P → E}
namespace Display
variable (d : Display X H r K)

/-- The uncontrolled Fredholm operator: I − H, with rate readout. -/
def A (d : Display X H r K) : X.B →L[ℝ] X.B × V :=
  (.id ℝ _ + -d.compact.lin.clm : X.B →L[ℝ] X.B).prod d.read.clm

/-- Control columns: packets with zero rate-component. -/
def J (d : Display X H r K) : P →ₗ[ℝ] X.B × V :=
  (d.column.pack d.has).lm.prod 0

theorem A₁ (x) : X.val (d.A x).1 = X.val x - H (X.val x) := by
  change X.val (x + -d.compact.lin.clm x) = _
  rw [← sub_eq_add_neg, map_sub, d.compact.lin.val]

theorem A₂ (x) : (d.A x).2 = r (X.val x) := d.read.val x

theorem J₁ (p) : X.val (d.J p).1 = K p := (d.has p).val

theorem J₂ (p) : (d.J p).2 = 0 := rfl

theorem kernel (x p) : d.A x = d.J p ↔
    X.val x - H (X.val x) = K p ∧ r (X.val x) = 0 := by
  rw [Prod.ext_iff, d.A₂, d.J₂, ← d.A₁, ← d.J₁, X.inj.eq_iff]

variable [CompleteSpace X.B] [FiniteDimensional ℝ V]

theorem fredholm : StableAttractors.Fredholm d.A (0 - Module.finrank ℝ V) :=
  (StableAttractors.Fredholm.id.add_compact d.compact.isCompact.neg).prod _

/-- Hitting gives *exact* controlled surjectivity. -/
theorem controls (hd : Hits X H r K) : Controls d.A d.J := by
  apply Controls.of_hits d.fredholm
  intro y hy
  obtain ⟨_, p, ⟨w, rfl⟩, h₁, h₂⟩ := hd y hy.le
  rw [← map_add] at h₁ h₂
  let x := w + y.1
  refine ⟨x, p, ?_⟩
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub,
    d.A₂, d.J₂, sub_zero]
  refine max_lt ?_ (by rwa [norm_sub_rev])
  have e : X.val (y.1 - ((d.A x).1 - (d.J p).1)) = H (X.val x) - X.val w + K p := by
    rw [map_sub, map_sub, d.A₁, d.J₁]
    unfold x; rw [map_add]
    abel
  rwa [← e, pack_val] at h₁

include d in
/-- Continuous choice of correction as a function of targets
(where we allow displacement target in a more regular room Y). -/
theorem correction (hd : Hits X H r K) {Y : Room E} (hl : Y.Lin X (fun v => v)) :
    ∃ C : Y.B × V → E, (full _).Lin X C ∧ ∀ y : Y.B × V,
      let v := C y + Y.val y.1
      r v = y.2 ∧ ∃ p, C y = H v + K p := by
  obtain ⟨M, h⟩ := (d.controls hd).solve d.fredholm
  let g : Y.B × V →L[ℝ] X.B × V := hl.clm.prodMap (.id ℝ V)
  let N := (M - .fst ℝ X.B V).comp g
  refine ⟨fun y => X.val (N y), ⟨N, fun _ => rfl⟩, fun y => ?_⟩
  obtain ⟨p, hp⟩ := h (g y)
  have h₁ := congrArg X.val (congrArg Prod.fst hp)
  have h₂ := congrArg Prod.snd hp
  rw [Prod.fst_sub, map_sub, d.A₁, d.J₁] at h₁
  rw [Prod.snd_sub, d.A₂, d.J₂, sub_zero] at h₂
  have e : Y.val y.1 = X.val (g y).1 := (hl.val _).symm
  beta_reduce
  rw [e, show N y = M (g y) - (g y).1 by rfl, map_sub, sub_add_cancel]
  exact ⟨h₂, p, by rw [← h₁]; abel⟩

end Display
end Fredholm

namespace Score
open Wave Band
variable {ι : Type} [Fintype ι] {s : Studio ι}
variable (d : Score s V P)

/-- Raw linear inputs. `test` comes from [V] E4 after approximation by smooth
forces. The low level seam used in this step is 40. -/
structure Raw : Prop extends d.Gain where
  full : s.Full d.a 40 d.K
  split : s.Split d.a s.raw
  test (v z) : s.X₀.Has v →
    ∃ w : ℋ (Reel ι), Ev (s.X₀.Has w ∧ s.Trace 40 w ∧ d.read w = z) ∧
      (reel s.L 3 (40-1)).Con (d.W w - d.D w) (d.D v)

/-- The raw compact correction in the Fredholm argument. -/
def rough (w : Reel ι) := s.solve d.a s.raw (d.D w)

/-- Preconditioner. The first input is the target displacement as in
the Fredholm system; the second specifies desired rate output. -/
abbrev Corr (s : Studio ι) (V : Type) := s.X.B × V → Reel ι

/-- Play the preconditioner: input displacement plus correction. -/
def Corr.play (C : Corr s V) (y : s.X.B × V) := C y + s.X.val y.1

/-- Raw preconditioner specification. Think of target y = (v, z);
then u = C y should satisfy W u = D(u + v), i.e. with F' := W - D,
F' u = D v. We can also choose u so as to have r(u + v) = z. -/
structure Pre (C : Corr s V) : Prop where
  lin : (full _).Lin s.Extra C
  solves y : s.Solves d.a s.raw (C y) (d.D (C.play y))
  rate y : d.read (C.play y) = y.2

namespace Raw
variable {d} (h : d.Raw)
include h

/-- Display at low level: solving the para wave for D w gives
a compact operation on w since D is smoothing. -/
theorem display : Display s.X₀ d.rough d.read d.K := by
  refine ⟨?_, h.read, h.toLive.packets.toColumn,
    fun p => s.low.has (h.toLive.packet_X p)⟩
  exact (h.toGain.lowD.trans (h.split.lin
    ((s.tones_lower ((show 4 ≤ 5 by decide).trans s.long)).has h.coeff)
    (show 1 ≤ (21:ℝ) by norm_num) (by studioDepth s))).post_compact
    (compact_reel _ s.pos (by decide) (by norm_num))

theorem force {v} (hv : s.X₀.Has v) : (s.forcesAt s.raw).Has (d.D v) :=
  (h.toGain.lowD.has hv).lower (by decide) le_rfl

theorem solves {v} (hv : s.X₀.Has v) : s.Solves d.a s.raw (d.rough v) (d.D v) :=
  (h.split.solves (h.force hv)).rhs (h.cutD _ hv)

/-- Hitting at low level. The test solutions w for F' w ≈ D v
have small *display* residual, after correcting by packets. -/
theorem hits : Hits s.X₀ d.rough d.read d.K := by
  intro y _
  let v := s.X₀.val y.1
  have hv : s.X₀.Has v := s.X₀.has _
  obtain ⟨w, hw, hc⟩ := h.test v (y.2-d.read v) hv
  -- Wave of residual tends to zero.
  let z : ℋ (Reel ι) := d.rough (w+v) - w
  have hf : Ev (s.Solves d.a 40 z (d.D v - (d.W w - d.D w))) := by
    evt [hw]
    have hw' : s.Solves d.a 40 w (d.W w) := ⟨hw.2.1, rfl, h.top.ready⟩
    apply (((h.solves (hw.1.add hv)).lower (by studioDepth s)).sub hw').rhs
    rw [h.toGain.lowD.map_add hw.1 hv]; abel
  -- Clean it off by packets.
  obtain ⟨p, hp⟩ := h.full.clean hf (show 1 ≤ (20:ℝ) by norm_num) (by norm_num)
    ((s.tones_lower ((show 3 ≤ 5 by decide).trans s.long)).has h.coeff).const
    ((hc.has.const.sub hc).congr (Ev.all rfl) (sub_self _))
  apply Ev.const_iff.mp
  have he : Ev (‖s.X₀.pack (z + d.K p)‖ < 1/2) :=
    NormedAddGroup.tendsto_nhds_zero.mp hp.cv_zero _ (by positivity)
  evt [he, hw]
  refine ⟨w, p, hw.1, he, ?_⟩
  rw [h.read.map_add hw.1 hv, hw.2.2, sub_add_cancel, sub_self, norm_zero]
  norm_num

/-- Construct a preconditioner. In the low room, take a controlled
right inverse of the display. Restrict inputs and upgrade outputs to
Extra (use `Gain.boost` for regularity, closed graph for continuity). -/
theorem precondition [FiniteDimensional ℝ V] : ∃ C, d.Pre C := by
  obtain ⟨C, hl, he⟩ := h.display.correction h.hits s.low
  change Corr s V at C
  have hc y := hl.has (full_has y)
  have hs (y) : s.Solves d.a s.raw (C y) (d.D (C.play y)) := by
    obtain ⟨p, hp⟩ := (he y).2
    rw [hp]
    exact ((h.solves ((hc y).add (s.low.has (s.X.has _)))).add
      (h.toLive.packets.solves p)).rhs (add_zero _)
  exact ⟨C, hl.lift (s.extra_X.trans s.low)
    (fun y _ => h.toGain.boost (hc y) (s.X.has _) (hs y)), hs, fun y => (he y).1⟩

end Score.Raw
end

/-! ## Small residuals

Elementary estimates for a smooth map f, near x₀ where its derivative
vanishes along a subspace (directions j v). Even for varying unit v the
derivative in direction j v goes to zero. If f vanishes at x₀, we can
choose a "slow" shrinking radius δ so that throughout the δ-window
`x + j v` (x near x₀, v of norm at most δ), f is small compared with
δ. Here x → x₀ is a given sequence along our filter and δ is chosen
for this sequence, before choosing v.
-/

open Room Filter
open scoped Topology ContDiff

section
variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem radius {w : ℋ F} (hw : Cv w 0) :
    ∃ δ : ℋ ℝ, Cv δ 0 ∧ Ev (0 < δ) ∧ Cv (δ⁻¹ • w) 0 := by
  obtain ⟨ε, hε, hpos⟩ := exists_follows
    (show ∃ᶠ z in 𝓝 (0:ℝ), 0 < z from frequently_gt_nhds 0)
  let δ : ℋ ℝ := √(‖w‖ + ε)
  have hd : Cv δ 0 := by simpa using (hw.norm.add hε).sqrt
  have hp : Ev (0 < δ) := by evt [hpos]; unfold δ; positivity
  refine ⟨δ, hd, hp, squeeze_zero_norm' ?_ hd⟩
  change Ev (‖δ⁻¹ • w‖ ≤ δ)
  evt [hp, hpos]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp, ← sq]
  exact (le_add_of_nonneg_right hpos.le).trans (Real.sq_sqrt (by positivity)).symm.le

variable {f : E → F} {x₀} {x : ℋ E} {j : V →L[ℝ] E}
  (h : ContDiff ℝ ∞ f) (hx : Cv x x₀)
  (hz : ∀ v, fderiv ℝ f x₀ (j v) = 0)
include h hx hz

private theorem slope_decay {v : ℋ V} (hv : Ev (‖v‖ ≤ 1)) :
    Cv (fderiv ℝ f x (j v)) 0 := by
  have hc := (hx.post ((h.continuous_fderiv (by simp)).clm_comp
    (continuous_const (y := j))).continuousAt).norm
  rw [show (fderiv ℝ f x₀).comp j = 0 from ContinuousLinearMap.ext hz, norm_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [hv] with _ hv
  exact (((fderiv ℝ f _).comp j).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv)

private theorem window (hf : f x₀ = 0) :
    ∃ δ : ℋ ℝ, Cv δ 0 ∧ Ev (0 < δ) ∧
      ∀ v : ℋ V, Ev (‖v‖ ≤ δ) → Cv (δ⁻¹ • f (x + j v)) 0 := by
  -- No excursion in the window yet: choose δ according to f(x).
  obtain ⟨δ, hd, hp, hb⟩ := radius (show Cv (f x) 0 from hf ▸ hx.post h.continuous.continuousAt)
  refine ⟨δ, hd, hp, fun v hv => ?_⟩
  have hy : Cv (x + j v) x₀ := by
    have h0 : Cv v 0 := squeeze_zero_norm' hv hd
    simpa only [map_zero, add_zero] using hx.add (h0.post j.continuous.continuousAt)
  -- Control the excursion by MVT and slope decay along the segment.
  have hv' : Ev (‖δ⁻¹ • v‖ ≤ 1) := by
    evt [hv, hp]
    rwa [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp, mul_one]
  have hd' : Cv (δ⁻¹ • (f (x+j v) - f x)) 0 := by
    refine cv_segment_deriv fun z hseg =>
      ⟨.all (h.differentiable (by simp) _), ?_⟩
    simp only [add_sub_cancel_left, ← map_smul j]
    exact slope_decay h (cv_segment hx hy hseg) hz hv'
  simpa only [smul_sub, sub_add_cancel, add_zero] using hd'.add hb

end

namespace Room.Smooth

variable {E F V : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Room E} {Y : Room F} {f df}
  {x₀} {x : ℋ E} {j : V → E}
  (h : X.Smooth Y f df) (hx : X.Con x x₀)
  (hj : (full V).Lin X j) (hz : ∀ v, df x₀ (j v) = 0)
include h hx hj hz

/-- Derivative estimate (`slope_decay` on rooms). -/
theorem tiny_d {v : ℋ V} (hv : Ev (‖v‖ ≤ 1)) :
    Y.Con (df x (j v)) 0 := by
  obtain ⟨g, hg, _, he⟩ := h
  have h0 (v) : fderiv ℝ g (X.pack x₀) (hj.clm v) = 0 :=
    Y.inj (by rw [he, hx.has.val, hj.val, hz, map_zero])
  exact Y.con_intro (slope_decay hg hx.cv h0 hv)
    (by evt [hx.val] with e; rw [he, e, hj.val]; rfl) (map_zero _)

/-- Small-window estimate on rooms. -/
theorem tiny (hf : f x₀ = 0) :
    ∃ δ : ℋ ℝ, Cv δ 0 ∧ Ev (0 < δ) ∧
      ∀ v : ℋ V, Ev (‖v‖ ≤ δ) → Y.Con (δ⁻¹ • f (x + j v)) 0 := by
  obtain ⟨g, hg, he', he⟩ := h
  have h0 (v) : fderiv ℝ g (X.pack x₀) (hj.clm v) = 0 :=
    Y.inj (by rw [he, hx.has.val, hj.val, hz, map_zero])
  obtain ⟨δ, hd, hp, hv⟩ := window hg hx.cv h0 (Y.inj (by rw [he', hx.has.val, hf, map_zero]))
  exact ⟨δ, hd, hp, fun v hv' => Y.con_intro (hv v hv')
    (by evt [hx.val] with e; rw [map_smul, he', map_add, e, hj.val]; rfl) (map_zero _)⟩

end Room.Smooth

/-! ## Fixed point selection -/

namespace Room

variable {E P : Type} [AddCommGroup E] [Module ℝ E] {X Y : Room E}

/-- Convex outputs and continuity for fixed choices on a ball. -/
structure GoodMap (X Y : Room E) (δ : ℝ) (f : X.B → P → E) : Prop where
  convex (x) : ‖x‖ ≤ δ → Convex ℝ (Set.range (f x))
  con (x) : ‖x‖ ≤ δ → ∀ p (v : ℋ X.B), Cv v x → Ev (‖v‖ ≤ δ) → Y.Con (f v p) (f x p)

namespace GoodMap
variable {δ f} (h : GoodMap (P := P) X Y δ f)
include h

theorem has {x} (hx : ‖x‖ ≤ δ) (p) : Y.Has (f x p) :=
  (h.con _ hx p x tendsto_const_nhds (Ev.all hx)).has

private theorem convex_pack (x) (hx : ‖x‖ ≤ δ) :
    Convex ℝ (Set.range (fun p => Y.pack (f x p))) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb e
  obtain ⟨r, hr⟩ := h.convex _ hx (Set.mem_range_self p) (Set.mem_range_self q) ha hb e
  exact ⟨r, Y.inj (by
    dsimp
    rw [(h.has hx r).val, map_add, map_smul, map_smul, (h.has hx p).val, (h.has hx q).val, hr])⟩

private theorem cont (p) :
    ContinuousOn (fun v => Y.pack (f v p)) (Metric.closedBall 0 δ) :=
  fun _ hx => tendsto_of_follows fun v hv =>
    (h.con _ (mem_closedBall_zero_iff.mp hx) p v (hv.mono_right nhdsWithin_le_nhds)
      (by evt [hv.ev self_mem_nhdsWithin] with h; exact mem_closedBall_zero_iff.mp h)).cv

end GoodMap

/-- Fixed point using `rendering_fixed` with shrinking radius.
If at each point in the ball we can choose an input p to get an
output small (at stronger norm) even relative to the radius,
find a fixed point; it too converges in strong norm. -/
theorem fixed {δ : ℋ ℝ} (hd : Cv δ 0) (hp : Ev (0 < δ))
    {f : ℋ (X.B → P → E)} (ic : Y.Compact X (fun x => x))
    (hf : Ev (GoodMap X Y δ f))
    (hs : ∀ x : ℋ X.B, Ev (‖x‖ ≤ δ) → ∃ p : ℋ P, Y.Con (δ⁻¹ • f x p) 0) :
    ∃ (x : ℋ X.B) (p : ℋ P), Y.Con (X.val x) 0 ∧ Ev (f x p = X.val x) := by
  obtain ⟨i, ic, iv⟩ := ic
  have sm : Ev (∀ x, ‖x‖ ≤ δ → ∃ p, ‖Y.pack (f x p)‖ < δ / (‖i‖ + 1)) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨p, hc⟩ := hs x hx
    have he : Ev (‖Y.pack (δ⁻¹ • f x p)‖ < (‖i‖+1)⁻¹) :=
      NormedAddGroup.tendsto_nhds_zero.mp hc.cv_zero _ (by positivity)
    evt [hp, hx, hf, he]
    rw [(hf.has hx p).pack_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ hp, ← div_eq_mul_inv] at he
    exact ⟨p, he⟩
  have fx : Ev (∃ x, ‖x‖ ≤ δ ∧ ∃ p, ‖Y.pack (f x p)‖ ≤ δ ∧ i (Y.pack (f x p)) = x) := by
    evt [hp, hf, sm]
    exact rendering_fixed i ic hp _ hf.cont hf.convex_pack sm
  obtain ⟨x, hx, he⟩ := Ev.exists_and.mp fx
  obtain ⟨p, hb, he⟩ := Ev.exists_and.mp he
  have hv : Ev (Y.val (Y.pack (f x p)) = X.val x) := by
    evt [he]; exact (iv _).symm.trans (congrArg X.val he)
  exact ⟨x, p, Y.con_intro (squeeze_zero_norm' hb hd) hv (map_zero _),
    by evt [hf, hx, hv]; exact (hf.has hx p).val.symm.trans hv⟩

end Room

/-! ## Assembling the residual estimates -/

namespace Score
variable {ι V P : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {s : Studio ι} {d : Score s V P} {C : Corr s V}

theorem Pre.play_lin (h : d.Pre C) : (full _).Lin s.X C.play :=
  (h.lin.trans s.extra_X).add ⟨.fst ℝ _ _, fun _ => rfl⟩

/-- Center the trial via the preconditioner (no rate target). -/
def center (C : Corr s V) (g₀ : Reel ι) (x : s.X.B) := g₀ + C (x, 0)

theorem Pre.con_center (hc : d.Pre C) {g₀} (h : s.Extra.Has g₀)
    {v : ℋ s.X.B} {x} (hv : Cv v x) : s.Strong.Con (center C g₀ v) (center C g₀ x) :=
  s.extra_strong.con (h.const.add (hc.lin.con ((full _).con (hv.prodMk_nhds tendsto_const_nhds))))

theorem Pre.center (hc : d.Pre C) {g₀} (h : s.Extra.Has g₀)
    {v : ℋ s.X.B} (hv : Cv v 0) : s.Strong.Con (center C g₀ v) g₀ :=
  (hc.con_center h hv).congr (Ev.all rfl) (by
    change g₀ + C 0 = g₀
    rw [hc.lin.zero, add_zero])

end Score

open Wave Band Score

variable {E V P ι : Type} [Fintype ι] {s : Studio ι}

/-- Scores as functions of the environment z and trial metric g. -/
structure Script (s : Studio ι) (V P E : Type) where
  atPoint : E × Reel ι → Score s V P
  da : E × Reel ι → E × Reel ι → Track ι
  dR : E × Reel ι → E × Reel ι → Reel ι

namespace Script

variable (T : Script s V P E) [AddCommGroup E] [Module ℝ E]

/-- The maps which need to be smooth, on environment room Z times
trial room X. Also identifies D formally via the chain rule. -/
structure Smooth (Z : Room E) : Prop where
  coeff : (Z.prod s.X).Smooth s.tones (fun x => (T.atPoint x).aPath) T.da
  rem : (Z.prod s.X).Smooth (s.F s.render) (fun x => (T.atPoint x).R) T.dR
  jac (z g h) : (T.atPoint (z, g)).D h =
    T.dR (z, g) (0, h) + s.cut (s.osc (T.da (z, g) (0, h)) g)

/-- Off-diagonal residual: coefficients and remainder at one trial g,
wave on a (more regular) third input c. -/
def residual (x : (E × Reel ι) × Reel ι) : Reel ι :=
  (T.atPoint x.1).R - (T.atPoint x.1).W x.2

/-- Its derivative. -/
def dres (x v : (E × Reel ι) × Reel ι) : Reel ι :=
  T.dR x.1 v.1 - ((T.atPoint x.1).W v.2 - s.cut (s.osc (T.da x.1 v.1) x.2))

variable {T} {Z : Room E}

theorem Smooth.diag (h : T.Smooth Z) (z g v c) :
    T.dres ((z, g), g) ((0, v), c) = (T.atPoint (z, g)).D v - (T.atPoint (z, g)).W c := by
  rw [dres, h.jac]; abel

/-- Smoothness, paying a loss against the third input. -/
theorem Smooth.res (h : T.Smooth Z) {r b} (hr : r ≤ s.render)
    (hb : 1 ≤ b) (hrb : r + 1 ≤ b) :
    ((Z.prod s.X).prod (reel s.L (s.k+2) b)).Smooth (s.F r) T.residual T.dres :=
  have f := (Z.prod s.X).fst (reel (ι := ι) s.L (s.k+2) b) |>.smooth
  have hr' : (s.F s.render).Lin (s.F r) (fun x => x) :=
    (Wave.Acc ι).cycle_lower _ le_rfl (by price only [hr])
  have hb' : (reel s.L s.k (b-2)).Lin (s.F r) (fun x => x) :=
    (Wave.Acc ι).cycle_lower _ le_rfl (by price only [hrb])
  ((f.trans h.rem).trans hr'.smooth).sub
    ((((f.trans h.coeff).pair (Room.snd _ _).smooth).trans (s.wave_smooth _ hb)).trans hb'.smooth)

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {z₀ : E} {z : ℋ E} {g₀ : Reel ι} {C : Corr s V}

/-- Small fixed-point residual relative to some shrinking radius.
Indeed, vary g by v + a, c by a, where a = C(v, 0). At the raw diagonal
the residual derivative in this direction vanishes by preconditioning. -/
theorem Smooth.small (h : T.Smooth Z) (hz : Z.Con z z₀)
    (hg₀ : s.Extra.Has g₀)
    (he : (T.atPoint (z₀, g₀)).R = (T.atPoint (z₀, g₀)).W g₀)
    (hc : (T.atPoint (z₀, g₀)).Pre C) :
    ∃ δ : ℋ ℝ, Cv δ 0 ∧ Ev (0 < δ) ∧
      ∀ x : ℋ s.X.B, Ev (‖x‖ ≤ δ) →
        (s.F s.render).Con
          (δ⁻¹ • T.residual ((z, center C g₀ x + s.X.val x), center C g₀ x)) 0 := by
  obtain ⟨δ, hd, hp, hw⟩ := (h.res le_rfl (by studioDepth s) s.render_le).tiny
    ((hz.pair (s.extra_X.has hg₀).const).pair hg₀.const)
    (((lin_zero _ Z).pair hc.play_lin).pair hc.lin)
    (fun y => (h.diag ..).trans (sub_eq_zero.mpr (hc.solves y).wave.symm)) (sub_eq_zero.mpr he)
  refine ⟨δ, hd, hp, fun x hx => (hw (x, 0) ?_).congr (Ev.all ?_) rfl⟩
  · evt [hp, hx]
    rw [Prod.norm_def]
    exact max_le hx (by simpa using hp.le)
  · intro
    simp only [Prod.mk_add_mk, add_zero, Corr.play, center, add_assoc]

/-- Small linear residual in the control argument, for unit targets:
vanishing at raw again, so use smooth dependence of the derivative.
Here we are evaluating the derivative on the (perturbed) diagonal, so
as third input we know only Strong rather than Extra convergence.
Hence target depth ctrl rather than render. -/
theorem Smooth.control (h : T.Smooth Z) (hz : Z.Con z z₀)
    (hc : (T.atPoint (z₀, g₀)).Pre C)
    {g : ℋ (Reel ι)} (hg : s.Strong.Con g g₀) {y : ℋ (s.X.B × V)} (hy : Ev (‖y‖ ≤ 1)) :
    (s.F s.ctrl).Con
      ((T.atPoint (z, g)).D (C.play y) - (T.atPoint (z, g)).W (C y)) 0 := by
  have h0 := (h.res (by studioDepth s) (by studioDepth s) s.ctrl_le).tiny_d
    ((hz.pair (s.strong_X.con hg)).pair hg)
    (((lin_zero _ Z).pair hc.play_lin).pair (hc.lin.trans s.extra_strong))
    (fun y => (h.diag ..).trans (sub_eq_zero.mpr (hc.solves y).wave.symm)) hy
  exact h0.congr (Ev.all (h.diag ..)) rfl

end Script

/-! ## Hypotheses around raw -/

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup P] [Module ℝ P]
variable [AddCommGroup E] [Module ℝ E]

namespace Script

abbrev score (T : Script s V P E) (z g) := T.atPoint (z, g)

/-- Rendering conditions in house: for a *fixed* (smoothed) environment
and trial in a zone, readiness and continuity within this zone of Φ per p. -/
structure House (T : Script s V P E) (z : E) (zone : Reel ι → Prop) : Prop where
  ready (g) : zone g → (T.score z g).Ready
  continuous (g) : zone g → ∀ (h : ℋ (Reel ι)), s.X.Con h g → Ev (zone h) →
    ∀ p, s.Strong.Con ((T.score z h).phi p) ((T.score z g).phi p)

/-- Hypotheses on trials near the raw solution. `zone` allows restriction
of the continuity assertion. Rate convergence is for the control step. -/
structure Near (T : Script s V P E) (Z : Room E)
    (z₀ : E) (g₀ : Reel ι) (z : ℋ E) (zone : ℋ (Reel ι → Prop)) : Prop where
  smooth : T.Smooth Z
  star : (T.score z₀ g₀).Raw
  extra : s.Extra.Has g₀
  clear : s.Clear g₀
  solved : (T.score z₀ g₀).R = (T.score z₀ g₀).W g₀
  env : Z.Con z z₀
  trial (g : ℋ (Reel ι)) : s.X.Con g g₀ → Ev (zone g)
  localPhi : Ev (T.House z zone)
  full (g : ℋ (Reel ι)) : s.X.Con g g₀ → ∀ r, 10 ≤ r → r ≤ s.raw →
    s.Full (T.score z g).a r (T.score z g).K
  rates (g : ℋ (Reel ι)) : s.X.Con g g₀ → ∀ (v : ℋ (Reel ι)) w, s.X₀.Con v w →
    Cv ((T.score z g).read v) ((T.score z₀ g₀).read w)

/-! ## Nonlinear solve -/

/-- Fixed point map after centering. -/
def adjust (T : Script s V P E) (z : E) (g₀ : Reel ι) (C : Corr s V) (x) (p) :=
  (T.score z (center C g₀ x + s.X.val x)).phi p - center C g₀ x

variable {T : Script s V P E} {Z : Room E}
  {z₀ : E} {g₀ : Reel ι} {C : Corr s V}

variable {z : ℋ E} {zone : ℋ (Reel ι → Prop)}
namespace Near

variable (h : T.Near Z z₀ g₀ z zone) (hc : (T.score z₀ g₀).Pre C)
include h

theorem ready {g : ℋ (Reel ι)} (hg : s.X.Con g g₀) :
    Ev (T.score z g).Ready := by
  evt [h.localPhi, h.trial g hg] with h hz; exact h.ready _ hz

theorem coeff {g : ℋ (Reel ι)} (hg : s.X.Con g g₀) :
    s.tones.Con (T.score z g).aPath (T.score z₀ g₀).aPath :=
  h.smooth.coeff.con (h.env.pair hg)

include hc

theorem play_con {δ : ℋ ℝ} (hd : Cv δ 0) {x : ℋ s.X.B} (hx : Ev (‖x‖ ≤ δ)) :
    s.X.Con (center C g₀ x + s.X.val x) g₀ := by
  have h0 : Cv x 0 := squeeze_zero_norm' hx hd
  exact ((s.strong_X.con (hc.center h.extra h0)).add (s.X.con h0)).congr (Ev.all rfl)
    (by rw [map_zero, add_zero])

/-- On any balls with shrinking radius we have continuity per p
and convex outputs. -/
theorem maps {δ : ℋ ℝ} (hd : Cv δ 0) :
    Ev (s.X.GoodMap s.Strong δ (T.adjust z g₀ C)) := by
  have hz : Ev (∀ x, ‖x‖ ≤ δ → zone (center C g₀ x + s.X.val x)) :=
    Ev.forall_imp.mpr fun _ hx => h.trial _ (h.play_con hc hd hx)
  evt [hz, h.localPhi] with hz hp
  refine ⟨fun x hx => (hp.ready _ (hz x hx)).toLive.convex _, fun x hx p v hv hd => ?_⟩
  have hc' := hc.con_center h.extra hv
  exact (hp.continuous _ (hz x hx) _ ((s.strong_X.con hc').add (s.X.con hv))
    (by evt [hd]; exact hz _ hd) p).sub hc'

/-- Shrink the radius appropriately. Then by packet density,
even though Φ uses the high solve, at each point in the ball we can
choose p making Φ land close to center. No control of p itself! -/
theorem small :
    ∃ δ : ℋ ℝ, Cv δ 0 ∧ Ev (0 < δ) ∧
      ∀ x : ℋ s.X.B, Ev (‖x‖ ≤ δ) → ∃ p : ℋ P, s.Strong.Con (δ⁻¹ • T.adjust z g₀ C x p) 0 := by
  obtain ⟨δ, hd, hp, hr⟩ := h.smooth.small h.env h.extra h.solved hc
  refine ⟨δ, hd, hp, fun x hx => ?_⟩
  let g : ℋ (Reel ι) := center C g₀ x + s.X.val x
  let c : ℋ (Reel ι) := center C g₀ x
  let d : ℋ (Score s V P) := T.score z g
  let w : ℋ (Reel ι) := δ⁻¹ • (d.solve d.R - c)
  have hg : s.X.Con g g₀ := h.play_con hc hd hx
  have he : Ev d.Ready := h.ready hg
  -- Wave of normalized off-center error is small (`hr`).
  have hw : Ev (s.Solves d.a s.render w (δ⁻¹ • T.residual ((z, g), c))) := by
    evt [he]
    have ht : s.Trace s.render c :=
      (s.extra_trace h.extra h.clear (by studioDepth s)).add
        ((hc.solves _).toTrace.lower (by studioDepth s))
    have hs : s.Solves d.a s.render c (d.W c) := ⟨ht, rfl, he.top.ready⟩
    exact ((he.solved.lower (by studioDepth s)).sub hs).smul _
  -- Add packet for smallness of normalized error itself.
  have full := h.full g hg s.render (by studioDepth s) (by studioDepth s)
  obtain ⟨p, hc⟩ := full.clean hw (by studioDepth s) s.gain (h.coeff hg) (hr x hx)
  -- Unnormalize packet.
  refine ⟨δ • p, hc.congr ?_ rfl⟩
  evt [hp, he]
  change w + d.K p = δ⁻¹ • (d.solve d.R + d.K (δ • p) - c)
  unfold w
  rw [he.toLive.packets.toColumn.map_smul, smul_sub, smul_sub, smul_add, inv_smul_smul₀ hp.ne']
  abel

omit hc

/-- **Rendering**, converging to the raw solution even in Strong,
by Schauder with convex outputs after preconditioning. -/
theorem solve [FiniteDimensional ℝ V] :
    ∃ (g : ℋ (Reel ι)) (p : ℋ P), s.Strong.Con g g₀ ∧ Ev (g = (T.score z g).phi p) := by
  obtain ⟨C, hc⟩ := h.star.precondition
  obtain ⟨δ, hd, hp, hs⟩ := h.small hc
  obtain ⟨x, p, hx, he⟩ := Room.fixed hd hp s.compact (h.maps hc hd) hs
  have h0 : Cv x 0 := (s.strong_X.null hx).cv_zero.congr_ev (Ev.all (Room.pack_val ..))
  refine ⟨center C g₀ x + s.X.val x, p,
    ((hc.center h.extra h0).add hx).congr (Ev.all rfl) (add_zero _), ?_⟩
  evt [he]; exact eq_sub_iff_add_eq'.mp he.symm

/-! ## Control test -/

variable {g : ℋ (Reel ι)} (hg : s.Strong.Con g g₀)
include hc hg

/-- Rate error is small: played responses to unit targets even converge
in X₀ by compactness, so apply joint continuity. -/
private theorem read_cv {y : ℋ (s.X.B × V)} (hy : Ev (‖y‖ ≤ 1)) :
    Cv ((T.score z g).read (C.play y) - y.2) 0 := by
  obtain ⟨v, hv⟩ := (hc.play_lin.post_compact s.low_compact).exists_con y hy
  change s.X₀.Con (C.play y) v at hv
  have h' := (h.star.read.con hv).full.congr_ev (Ev.all (hc.rate _))
  simpa only [sub_self] using (h.rates _ (s.strong_X.con hg) _ _ hv).sub h'

omit hc in
/-- **Control**. Every compact parametrix gives controlled transversality
near raw in this sense: the display hitting condition back at working
regularity (hence `Display.controls`). Indeed, to hit a unit target y
try correction C y as at raw. Rates work. The wave of the displacement
error is small (`Smooth.control`), so again clean by packets. -/
theorem control [FiniteDimensional ℝ V] :
    Ev (∀ H, (T.score z g).Parametrix H →
        Display s.X H (T.score z g).read (T.score z g).K ∧
        Hits s.X H (T.score z g).read (T.score z g).K) := by
  let d : ℋ (Score s V P) := T.score z g
  have hg' := s.strong_X.con hg
  have he : Ev d.Ready := h.ready hg'
  obtain ⟨C, hc⟩ := h.star.precondition
  refine Ev.forall_imp.mpr fun H hm => Ev.and_iff.mpr ⟨?_, ?_⟩
  · evt [hm, he]
    exact ⟨hm.compact, s.low.trans he.read, he.toLive.packets.toColumn, he.toLive.packet_X⟩
  refine Ev.forall_imp.mpr fun y hy => ?_
  let w : ℋ (Reel ι) := H (C.play y) - C y
  have hw : Ev (s.Solves d.a s.ctrl w (d.D (C.play y) - d.W (C y))) := by
    evt [he, hm]
    exact (hm.solves _ (hc.play_lin.has (full_has _))).sub
      ⟨(hc.solves _).toTrace.lower (by studioDepth s), rfl, he.top.ready⟩
  have full := h.full g hg' s.ctrl (by studioDepth s) (by studioDepth s)
  obtain ⟨p, hp⟩ := full.clean hw (by studioDepth s) s.control (h.coeff hg')
    (h.smooth.control h.env hc hg hy)
  have hx : Ev (‖s.X.pack (w + d.K p)‖ < 1/2) :=
    NormedAddGroup.tendsto_nhds_zero.mp (hp.lower (Nat.le_succ _) le_rfl).cv_zero _ (by positivity)
  have hr : Ev (‖d.read (C.play y) - y.2‖ < 1/2) :=
    NormedAddGroup.tendsto_nhds_zero.mp (h.read_cv hc hg hy) _ (by positivity)
  evt [hx, hr]
  exact ⟨C y, p, s.extra_X.has (hc.lin.has (full_has _)), hx, hr⟩

end Script.Near

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
