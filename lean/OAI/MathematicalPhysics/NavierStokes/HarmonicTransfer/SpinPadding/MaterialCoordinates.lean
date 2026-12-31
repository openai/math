module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Widen
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.ConvergenceAndFixedPointDynamics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobi.WideInvSolve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SpinPadding
open Analysis.AsymptoticField Set Filter HamiltonJacobi Packet
open scoped FastPack FastCache

variable [Scale]

/-!
## Pure solver

Unmasked iteration, on narrow packets. Paper II A8–9, A12–15.

The gain comes from writing the nonlinear remainder in differentiated
form. The large retarded-sweep cost is then offset by slow envelope
rates, or near high carriers we have an improved divisor estimate. See
`InverseSweeps`. This applies best when the velocity relative to the sweep
is small. We also need to allow a speed bias (optional taper); it is
only permitted very far out, where improved derivative estimates
again compensate.
-/

section
open scoped Pointwise

section
variable {u : Wind} {f : Qpkt} {a : ℝ}

section Far

private lemma open_inland : IsOpen inland :=
  isOpen_lt Frame.z.continuous.norm continuous_const

private lemma sole (hf : RMacro .narrow f) (h : Agree inland f 0) : Sole f := by
  intro i hi
  apply TrigonometricField.ext
  intro x hx
  by_cases hz : ‖Frame.z x‖ < ‖L0‖
  · exact h i x hx hz
  · have hz' := (show ‖B‖ < ‖L0‖ by tfast).trans_le (not_lt.mp hz)
    exact hf.macro.core.outer hi hx hz'

private lemma far_pale (hf : RMacro .narrow f) (h : Agree inland f 0) :
    Pale .narrow f ‖f‖ :=
  ⟨(sole hf h).wOver le_rfl, hf.macro, hf.real⟩

private lemma far_dz (hf : Pale .narrow f a) (h : Agree inland f 0) :
    Pale .narrow (dz f) (‖B‖ / ‖Ph‖ * a) := by
  refine ⟨?_, hf.dz.macro, hf.dz.real⟩
  intro x hx _ i
  rcases lt_or_ge ‖Frame.z x‖ ‖L0‖ with hz | hz
  · rw [h.dz open_inland i x hx hz, map_zero]
    change ‖(0 : 𝓒)‖ ≤ _
    rw [Cost.eval_const, norm_zero]
    exact mul_nonneg (Wt.nonneg_eval ..) (mul_nonneg (by positivity) hf.nonneg)
  · have hr : zRate .narrow (Frame.z x) ≤ ‖B‖ / ‖Ph‖ := by
      apply min_le_of_right_le
      simp only [Width.zFar, Width.zNum]
      rw [min_eq_left (le_max_of_le_right ((show ‖Ph‖ ≤ ‖L0‖ by tfast).trans hz))]
    have hz' := (show ‖B‖ < ‖L0‖ by tfast).trans_le hz
    exact (hf.bound.restrict (subset_univ _)).dz_rate_far hf.macro hz' hr x hx (.refl ..) i

end Far

namespace Wind.Fair
variable (hu : u.Fair)
include hu

lemma law : InverseSweeps.FlatLaw u.profile := hu.speed.toFlat.law

lemma retPale (hf : Pale .narrow f a) (hs : Silent f) :
    Pale .narrow (u.ret f) (‖emissionTimescale‖ * a) :=
  have g := hu.speed.static.law.good ((rm hf).good hs)
  ⟨hu.speed.static.op_wOver hs hf.bound, g.macro, g.real⟩

lemma sound : u.sweep.Sound where
  p := rm hu.p
  ok := ⟨_, hu.speed.static, rfl⟩
  base := by change u.p • ((1, 0) : V) = (u.p, 0); ext1 <;> simp

lemma paleN (hf : Good .narrow f) (h : ∀ z, On z f a) :
    VPale .narrow (u.N f) (cheap * a) :=
  have g := hu.N_good hf
  have b := pale_of hf.rm h
  have dz := hu.speed.static.pdz_wOver hf.macro hf.silent b.bound
  have da := hu.speed.static.pda_wOver hf.macro hf.silent b.bound
  ⟨⟨dz, g.1.macro, g.1.real⟩, ⟨da, g.2.macro, g.2.real⟩⟩

private lemma farN (hf : Pale .narrow f a) (hs : Silent f) (h : Agree inland f 0) :
    VPale .narrow (u.N f) (Real.exp (-1) * a) := by
  constructor
  · change Pale _ (u.p * dz (InverseSweeps.op u.profile f)) _
    rw [hu.law.dz hs]
    exact (hu.p.mul (hu.retPale (far_dz hf h) hs.dz)).mono (by cost_le [hf.nonneg])
  · change Pale _ (u.p * da (InverseSweeps.op _ f)) _
    rw [InverseSweeps.da_op, (sole (rm hf) h).da_eq, map_zero, mul_zero]
    exact Pale.zero.mono (by cost_le [hf.nonneg])

lemma biasN (hf : Good .narrow f) (hb : ‖f‖ ≤ a) :
    VPale .narrow (u.N (u.bias * f)) (Real.exp (-1) * a) := by
  have g := (rm hu.bias).mul_good hf
  have h : Agree inland (u.bias * f) 0 :=
    (hu.far.mul_right f).trans (.of_eq (zero_mul _))
  exact hu.farN ((far_pale g.rm h).mono
    ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hu.bias.norm).trans hb)))
    g.silent h

lemma biasMult : u.sweep.Mult (axial u.bias) where
  «macro» := ⟨rm hu.bias, .zero⟩
  bound hf := by
    change ‖u.N (_ + 0 * _)‖ ≤ _
    rw [zero_mul, add_zero]
    exact (hu.biasN hf.1 (norm_fst_le _)).norm.trans (by cost_le)

lemma totalN (hf : Good .narrow f) {g b} (hg : Good .narrow g) (hb : ‖g‖ ≤ b)
    (h : ∀ z, On z (f - u.bias * g) a) :
    VPale .narrow (u.N f) (max (cheap * a) (Real.exp (-1) * b)) := by
  rw [← sub_add_cancel f (u.bias * g), map_add]
  exact (hu.paleN (hf.sub ((rm hu.bias).mul_good hg)) h).add (hu.biasN hg hb)

end Wind.Fair
end

/-! ### Closing -/

abbrev coarse := Real.exp (-0.06)

/-- Response scale bounds for a range of input sizes. -/
abbrev hSize (σ : ℝ) := σ * (Real.exp 0.02 * σ)
abbrev mSize (σ : ℝ) := Real.exp 0.03 * σ ^ 2

abbrev Drive (a : Seed) (u : Wind) (σ : ℝ) := VPale .narrow (a.drive u) (σ ^ 2)
abbrev Price (a : Seed) (u : Wind) (σ : ℝ) := Paid a u .narrow 1 (hSize σ) (mSize σ)

section
variable {a : Seed} {u : Wind} {σ : ℝ}

namespace Seed.Sound
variable (h : a.Sound u .narrow) (hu : u.Fair)
include h hu

section
variable (lo : Real.exp (-2.04 * Ex.H) ≤ σ) (hi : σ ≤ coarse)
variable (hx : VPale .narrow (grad a.Z) σ) (ht : Pale .narrow (u.s * dt a.Z) σ)
include lo hi hx ht

private lemma fit (z) : Fit a u z σ (Real.exp 0.02 * σ) := by
  have n : speck ≤ σ := by cost_le [lo]
  have l : σ ≤ Real.exp 0.02 * σ := by cost_le [lo]
  exact ⟨by cost_le [lo], l, by cost_le [lo, hi],
    ⟨on (h.calm.slopes.1.mono n) z, on (h.calm.slopes.2.mono (n.trans l)) z,
      on (h.calm.time.mono n) z⟩,
    ((h.calm.k_err hu).mono (by cost_le [lo])).on z,
    on hx.1 z, on (hx.2.mono l) z, on ht z⟩

lemma price (hd : Drive a u σ) : Price a u σ := by
  unfold Drive at hd
  refine (h.settle hu .one (by cost_le [lo])
    (by cost_le [lo, hi]) (h.fit hu lo hi hx ht) (fun _ => le_rfl) ?_).1
  intro x v p m b z
  simp only [Seed.step, one_smul, one_mul]
  constructor
  · have n := hu.totalN (h.energy_good hu v.1) v.1.1 p.1.norm fun i => (b i).energy
    exact ((hd.sub n).mono (by cost_le [lo])).on z
  · have g := h.flux_good hu v.1 v.2
    have ax := hu.totalN g.1 v.2 m.norm fun i => (b i).flux.1
    have ag := hu.paleN (a := hSize σ) g.2 fun i => by
      simpa only [Prod.snd_sub, axial, sub_zero] using (b i).flux.2
    exact on ((ax.1.add ag.2).neg.mono (by cost_le [lo])) z

end

lemma regular (lo : Real.exp (-0.24) ≤ σ) (hi : σ ≤ coarse) : Drive a u σ → Price a u σ :=
  h.price hu (by cost_le [lo]) hi ⟨h.Z.dz.mono (by cost_le [lo]), h.Z.da.mono (by cost_le [lo])⟩
    ((hu.s.mul h.Z.dt).mono (by cost_le [lo]))

end Seed.Sound

/-- A run of the pure iteration under good hypotheses. -/
structure PureRun (a : Seed) (u : Wind) : Prop extends a.Sound u .narrow where
  fair : u.Fair
  drive : Drive a u coarse

namespace PureRun
variable (h : PureRun a u)
include h

lemma converges : Price a u coarse := h.regular h.fair (by tfast) le_rfl h.drive

lemma settled : Settled a u .narrow 1 := h.converges.toSettled

end PureRun
end

/-! ### Pure scalar inversion -/

namespace Wind
variable {u : Wind} {v : V}

/-- Pure inverse in deviations from the constant sweep. -/
def fix (u : Wind) (v : V) (f : Qpkt) :=
  u.sweep.potential (u.s • v) 0 f

structure Close (u : Wind) (v : V) : Prop where
  fair : u.Fair
  near : VPale .narrow (u.s • v - axial (1 + u.bias)) (Real.exp (-0.09))

namespace Close
variable (h : u.Close v)
include h

lemma mult : u.sweep.Mult (u.s • v - axial 1) := by
  have : axial 1 = axial (1 + u.bias) - axial u.bias :=
    Prod.ext (add_sub_cancel_right _ _).symm (sub_self _).symm
  rw [this, sub_sub_eq_add_sub, add_sub_right_comm]
  refine (h.fair.sound.mult h.near.rm ?_).add h.fair.biasMult
  cost_le [h.near.norm]

lemma ready {f} (hf : Good .narrow f) :
    u.sweep.Ready (u.s • v) 0 f (cheap * ‖f‖) :=
  h.mult.ready hf (h.fair.sound.bound hf)

lemma specs {f} (hf : Good .narrow f) :
    Good .narrow (u.fix v f) ∧ along v (u.fix v f) = f ∧
      ‖pgrad u.p (u.fix v f)‖ ≤ cheap * ‖f‖ := by
  obtain ⟨g, b, e⟩ := (h.ready hf).result h.fair.sound
  refine ⟨g, ?_, b⟩
  change dt (u.fix v f) + quad (u.s • v) 0 (u.p • grad (u.fix v f)) = f at e
  rw [quad_zero, smul_dot, dot_smul, smul_eq_mul, smul_eq_mul, h.fair.cancel, dot_comm] at e
  rw [along_apply]
  exact e

lemma onto : Onto .narrow v := fun _ hf => ⟨_, (h.specs hf).1, (h.specs hf).2.1⟩

end Close
variable {Vf : 𝓡 → V} {F : 𝓡 → Qpkt}

lemma disc_fix (hv : ∀ x, ‖x‖ < 1 → u.Close (Vf x)) (hd : Disc Vf)
    (hg : ∀ x, ‖x‖ < 1 → Good .narrow (F x)) (hf : Disc F) :
    Disc (fun x => u.fix (Vf x) (F x)) := by
  exact Sweep.disc (hv 0 (by simp)).fair.sound (scale_disc _ hd)
    (.const _) hf (fun z hz => ⟨_, (hv z hz).ready (hg z hz)⟩)

lemma stable
    (hv : ∀ x, ‖x‖ < 1 → u.Close (Vf x)) (hd : Disc Vf)
    (hc : ∀ x, ‖x‖ < 1 → Charted (Vf x))
    (hm : ∀ x, ‖x‖ < 1 → VMacro .narrow (Vf x)) :
    Stable .narrow Vf := by
  intro g hg ha
  have gf : ∀ x, ‖x‖ < 1 → Good .narrow (along (Vf x) (g x)) :=
    fun x hx => (hg x hx).dt.add ((hm x hx).dot_good (hg x hx).grad)
  refine (disc_fix hv hd gf ha).congr ?_
  intro x hx
  have h := (hv x hx).specs (gf x hx)
  exact (hc x hx).uniqueness h.1.silent (hg x hx).silent h.2.1

end Wind

end

/-!
## The nominal fast lane

Material coordinates at a pure run; setup for further (wet)
perturbation.
-/

section

def Root.offset (r : Root) := axial r.shift

namespace Seed
variable (a : Seed) (u : Wind)

def base := a.state u 1
def vel' := u.s • (a.base u).v

/-- Correction needed for material coordinates, divided by p
to keep the estimate small. -/
def source := mv (Jac a.root.offset) (a.root.v' u - a.vel' u)

def adjust :=
  let v := (a.base u).v
  (u.fix v (a.source u).1, u.fix v (a.source u).2)

/-- The baseline solution with material coordinates. -/
def orbit : PacketPerturbation where
  Y := a.Y
  k := (a.base u).k
  δ := a.root.offset + u.p • a.adjust u

end Seed

/-- Size parameter for polynomial estimates on an orbit. -/
abbrev ceiling := ‖P‖

/-- An elementary envelope for pure or masked slices when
normalized momentum is small. -/
structure Envelope (w : Width) (z : Slice) : Prop where
  graph : Graph w z.Y
  k : VPale w z.k ‖P‖
  v : VPale w z.v ‖P‖
  m : Pale w z.m 1

variable {a : Seed} {u : Wind}

lemma Paid.envelope {w c t m} (h : Paid a u w c t m)
    (hu : u.Fair) (ht : t ≤ 1) (hm : m ≤ 1) : Envelope w (a.state u c) :=
  have mass := h.sound.calm.mass.widen.add (h.mass.mono hm)
  have mom := (h.sound.calm.k hu).widen.add ((h.momentum.mono ht).mul hu.p.widen)
  have drift := (h.drift.mono ht).add (.axial hu.target.widen)
  have v := sub_add_cancel (a.v' u (a.vertex u c).1) u.aim ▸ drift
  ⟨h.sound.graph, mom.mono (by simp), hu.cancelV (a.state u c).v ▸
    (v.mul hu.p.widen).mono (by simp), mass.mono (by simp)⟩

namespace Root.Calm
variable {r : Root} (hr : r.Calm u)
include hr

lemma offset : VMacro .narrow r.offset := ⟨rm hr.shift, .zero⟩

lemma offset_grad : ‖Jac r.offset - idMat‖ ≤ speck := by
  rw [Jac, add_sub_cancel_left]
  refine max_le (max_le hr.dz_shift.norm ?_) ?_
  · change ‖da r.shift‖ ≤ _
    rw [hr.sole_shift.da_eq, norm_zero]
    tfast
  · change ‖grad 0‖ ≤ _
    rw [map_zero, norm_zero]
    tfast

end Root.Calm

lemma Paid.density {w c t m} (h : Paid a u w c t m) :
    Pale w ((a.state u c).m - a.root.m) m := by
  change Pale _ (a.root.m + _ - _) _
  rw [add_sub_cancel_left]
  exact h.mass

namespace PureRun
variable (h : PureRun a u)
include h

lemma envelope : Envelope .narrow (a.base u) :=
  h.converges.envelope h.fair (by tfast) (by tfast)

lemma velocity : VPale .narrow (a.vel' u - axial (1 + u.bias)) (hSize coarse) :=
  h.converges.drift

lemma close : u.Close (a.base u).v :=
  ⟨h.fair, h.velocity.mono (by tfast)⟩

lemma answers : Answers a .narrow univ (a.base u) := h.settled.answers h.fair isOpen_univ same

lemma res : (a.orbit u).res = a.target := h.answers.res.eq

lemma closed_k : Closed (a.orbit u).k := by
  change Closed (a.state u 1).k
  rw [Seed.state, ← h.settled.fixed]
  exact h.k_closed h.fair _

lemma source : VGood .narrow (a.source u) :=
  h.calm.offset.jac.mv_good (by
    rw [Seed.vel', Root.v', ← smul_sub, ← neg_sub (a.base u).v]
    exact (rm h.fair.s).vmul_good h.answers.v.neg)

lemma tiny : ‖a.source u‖ ≤ hSize coarse := by
  have j : NearId (Jac a.root.offset) := h.calm.offset_grad.trans_lt (by tfast)
  refine (norm_mv_le j.norm ?_).trans (one_mul _).le
  rw [← sub_sub_sub_cancel_right _ _ (axial (1 + u.bias))]
  exact ((h.calm.v_err h.fair).sub h.velocity).norm.trans (by tfast)

lemma δ_good : VGood .narrow ((a.orbit u).δ - a.root.offset) := by
  rw [Seed.orbit, add_sub_cancel_left]
  exact (rm h.fair.p).vmul_good
    ⟨(h.close.specs h.source.1).1, (h.close.specs h.source.2).1⟩

lemma δ_rm : VMacro .narrow (a.orbit u).δ :=
  sub_add_cancel (a.orbit u).δ a.root.offset ▸ h.δ_good.rm.add h.calm.offset

lemma material : Material (a.orbit u).v (a.orbit u).δ := by
  change Material (a.base u).v (a.root.offset + _)
  have hr : Material a.root.v a.root.offset := h.calm.material
  have he : valong (a.base u).v (a.adjust u) = a.source u :=
    valong_of_eq (h.close.specs h.source.1).2.1 (h.close.specs h.source.2).2.1
  rw [hr.change, valong_smul, h.fair.along_p, zero_smul, zero_add,
    he, Seed.source, ← mv_smul, Seed.vel', Root.v', ← smul_sub, h.fair.cancelV]

lemma dg : ‖vgrad (u.p • a.adjust u)‖ ≤ cheap * hSize coarse := by
  rw [vgrad_const h.fair.grad_p]
  refine max_le ((h.close.specs h.source.1).2.2.trans ?_) ((h.close.specs h.source.2).2.2.trans ?_)
  · exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans h.tiny) (by tfast)
  · exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans h.tiny) (by tfast)

lemma jac : ‖Jac (a.orbit u).δ - idMat‖ < 1 := by
  simp only [Jac_sub, Seed.orbit, map_add]
  rw [← Jac_sub a.root.offset]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
    (max_lt (h.calm.offset_grad.trans_lt (by tfast))
      (h.dg.trans_lt (by tfast)))

lemma nice : (a.orbit u).Nice .narrow ceiling :=
  ⟨by tfast, h.envelope.k.norm, h.near, rm h.graph.pale, h.envelope.k.rm, h.δ_rm,
    h.material, h.jac, h.close.onto⟩

lemma charted : Charted (a.orbit u).v := h.nice.charted

end PureRun

/-! ### Pure solves along a disc -/

structure PureArc (u : Wind) (r : 𝓡 → Seed) : Prop where
  disc : Disc r
  run (x) : ‖x‖ < 1 → PureRun (r x) u

namespace PureArc
variable {r : 𝓡 → Seed} (hr : PureArc u r)
include hr

lemma arc : Arc u .narrow r :=
  ⟨hr.disc, fun x hx => (hr.run x hx).toSound⟩

lemma offset : Disc (fun x => (r x).root.offset) :=
  Disc.prodMk hr.arc.shift (Disc.const _)

lemma state : Disc (fun x => (r x).base u) :=
  hr.arc.state fun x hx => (hr.run x hx).settled

lemma velocity : Disc (fun x => ((r x).base u).v) :=
  hr.arc.velocity fun x hx => (hr.run x hx).settled

lemma vel' : Disc (fun x => (r x).vel' u) := scale_disc _ hr.velocity

lemma source : Disc (fun x => (r x).source u) :=
  Asymptotic.Disc.mv (Asymptotic.Disc.Jac hr.offset) (Disc.sub (scale_disc _ hr.arc.bed_v) hr.vel')

lemma close (x) (hx : ‖x‖ < 1) : u.Close ((r x).base u).v := (hr.run x hx).close

lemma δ : Disc (fun x => ((r x).orbit u).δ) :=
  Disc.add hr.offset (scale_disc _ (Disc.prodMk
    (Wind.disc_fix hr.close hr.velocity (fun x hx => (hr.run x hx).source.1) (Disc.fst hr.source))
    (Wind.disc_fix hr.close hr.velocity (fun x hx => (hr.run x hx).source.2) (Disc.snd hr.source))))

lemma orbit : PacketPerturbation.Arc .narrow (fun x => (r x).orbit u) :=
  ⟨hr.arc.Y, hr.state.snd.fst, hr.δ, hr.velocity,
    Wind.stable hr.close hr.velocity (fun x hx => (hr.run x hx).charted)
      (fun x hx => (hr.run x hx).nice.vm)⟩

end PureArc

end

/-!
## Passage to broad solves at pure fast lanes

We only need to verify sweep geometry at a fixed narrow anchor.
Other narrow solves have to be sufficiently close, which we will
verify using discs.
-/

section
variable {u : Wind} {a : Seed}

/-- Data for an anchor. In particular we are in a setting without
speed bias. -/
structure Anchor (u : Wind) (a : Seed) : Prop extends PureRun a u where
  unbiased : u.bias = 0
  area : CapSmall a.Y (‖P‖⁻¹ ^ 5)
  res_cap : CapSmallV a.target (Real.exp (-5))
  k_cap : CapSmallV a.root.k (Real.exp (-5))
  shift_cap : CapSmallV a.root.offset (Real.exp (-5))

def Wind.speed (u : Wind) (x : StripPoint) : 𝓡 := cre (u.profile x)

/-- `v` is close enough for transfer from a velocity. -/
def Tracks (u : Wind) (v v₀ : V) : Prop :=
  ‖u.s • (v - v₀)‖ ≤ Real.exp (-20)

namespace Wind.Fair

variable (hu : u.Fair) {x y : StripPoint}
include hu

lemma norm_speed (x) : ‖u.speed x‖ = ‖u.profile x‖ :=
  InverseSweeps.norm_cre_eq hu.speed.real x

lemma speed_pos (hx : x ∈ qSlab.dom) : 0 < u.speed x :=
  (hu.speed.nonneg x hx).lt_of_ne' (norm_pos_iff.mp (by
    change 0 < ‖u.speed x‖
    rw [hu.norm_speed]
    exact zero_lt_one.trans_le (hu.fast x hx)))

lemma speed_le (x) : ‖u.speed x‖ ≤ ‖P‖ := by
  have h := hu.p.norm
  rw [Wind.p, Pack.norm_single] at h
  rw [hu.norm_speed]
  exact (TrigonometricField.norm_apply_le ..).trans h

lemma behind (hx : x ∈ qSlab.dom) (hy : Behind x y) : u.speed y = u.speed x := by
  rw [Wind.speed, hu.static y hy.mem x hx hy.q_same]
  rfl

lemma scalar (x) : ev x (u.speed x • (1 : Qpkt)) = ev x u.p := by
  have e : ev x (u.speed x • (1 : Qpkt)) = u.speed x • ev x (1 : Qpkt) := Pack.ext (fun _ => rfl)
  rw [e, map_one, Wind.p, ev_single, Wind.speed,
    ← Pack.single_zero_one, ← Pack.single_smul, Algebra.smul_def, mul_one,
    TrigonometricField.ofReal_cre_apply hu.speed.real]

lemma at_norm {f} {c : ℝ} (h : ‖u.s * f‖ ≤ c) (x) :
    ‖ev x f‖ ≤ c * ‖u.profile x‖ := by
  rw [← hu.cancel f, map_mul, mul_comm c]
  refine (norm_mul_le ..).trans (mul_le_mul ?_ ((norm_ev_le ..).trans h)
    (norm_nonneg _) (norm_nonneg _))
  rw [Wind.p, ev_single, Pack.norm_single]

lemma at_pair {v : V} {c : ℝ} (h : ‖u.s • v‖ ≤ c) (x) :
    ‖(ev x v.1, ev x v.2)‖ ≤ c * ‖u.profile x‖ :=
  max_le (hu.at_norm ((norm_fst_le (u.s • v)).trans h) x)
    (hu.at_norm ((norm_snd_le (u.s • v)).trans h) x)

end Wind.Fair

private lemma swap (x) (f) {g k : Qpkt} (e : ev x g = ev x k) :
    ev x (f - g) = ev x (f - k) :=
  Pack.ext fun i => congrArg (f i x - ·) (congrArg (fun v => v i) e)

namespace Tracks
variable {v v' v₀ : V}

lemma refl : Tracks u v v := by
  rw [Tracks, sub_self, smul_zero, norm_zero]
  tfast

lemma trans (h : Tracks u v v') (h' : Tracks u v' v₀) : Tracks u v v₀ := by
  rw [Tracks, ← sub_add_sub_cancel v v' v₀, smul_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')

lemma absolute (hu : u.Fair) (h : ‖v - v₀‖ ≤ Real.exp (-20)) : Tracks u v v₀ :=
  (norm_smul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hu.s.norm).trans h)

end Tracks

namespace PureRun
variable (h : PureRun a u)
include h

lemma one : VPale .narrow (a.vel' u) 1 :=
  sub_add_cancel (a.vel' u) (axial (1 + u.bias)) ▸
    (h.velocity.add (.axial (Pale.one.add h.fair.bias))).mono (by tfast)

lemma speed_rel (hu : u.bias = 0) :
    ‖u.s • ((a.orbit u).v - axial u.p)‖ ≤ Real.exp (-0.09) := by
  have g := h.close.near.norm
  rw [hu, add_zero] at g
  have : u.s • axial u.p = axial 1 := Prod.ext h.fair.inv' (mul_zero _)
  rw [smul_sub, this]
  exact g

lemma pair (hu : u.bias = 0) (x) :
    ‖(ev x ((a.orbit u).v.1 - u.p), ev x (a.orbit u).v.2)‖ ≤
      Real.exp (-0.09) * ‖u.profile x‖ := by
  simpa only [Prod.fst_sub, Prod.snd_sub, axial, sub_zero] using h.fair.at_pair (h.speed_rel hu) x

lemma axial_close (hu : u.bias = 0) (x) (hx : x ∈ qSlab.dom) :
    ‖ev x ((a.orbit u).v.1 - u.p)‖ < ‖u.profile x‖ :=
  (le_of_max_le_left (h.pair hu x)).trans_lt
    (mul_lt_of_lt_one_left (zero_lt_one.trans_le (h.fair.fast x hx)) (by tfast))

lemma forward (hu : u.bias = 0) (x) (hx : x ∈ qSlab.dom) :
    ‖ev x ((a.orbit u).v.1 - u.speed x • 1)‖ < ‖u.speed x‖ := by
  rw [h.fair.norm_speed, swap _ _ (h.fair.scalar x)]
  exact h.axial_close hu x hx

end PureRun

lemma PureArc.tracks {r : 𝓡 → Seed} (hr : PureArc u r)
    {z : 𝓡} (hz : ‖z‖ ≤ Real.exp (-20)) :
    Tracks u ((r z).orbit u).v ((r 0).orbit u).v := by
  have h := (hr.vel'.bdisc fun x hx => (hr.run x hx).one.norm).norm_sub_le
    (hx := hz.trans_lt (by tfast)) (y := 0) (by simp)
  rw [sub_zero] at h
  rw [Tracks, smul_sub]
  exact h.trans (by simpa)

lemma PureRun.swirl (h : PureRun a u) :
    ∀ x ∈ qSlab.dom, ‖B‖ < ‖Frame.z x‖ → ev x (a.orbit u).v.2 = 0 := by
  refine Horizon.swirl h.near rfl (rm h.graph.pale) h.envelope.k.rm
    (h.answers.k.silent.angular h.calm.snd) ?_
  rw [← h.closed_k.mean_resid (a.orbit u).Y, ← PacketPerturbation.res, h.res, Seed.target, Root.res,
    Prod.snd_add, map_add, h.calm.closed.mean_resid, h.calm.snd, map_zero, map_zero,
    zero_add, h.force.mean]

namespace Anchor
variable (h : Anchor u a)
include h

lemma transverse : CapSmallV (a.orbit u).δ 1 :=
  Horizon.transverse h.near rfl h.nice.vm.star_eq (h.nice.norm_v.trans (by tfast))
    h.material h.δ_rm.star_eq h.jac h.closed_k h.area
    (by change CapSmallV (a.orbit u).res _; rw [h.res]; exact h.res_cap)
    h.answers.k.silent h.k_cap h.δ_good.silent h.shift_cap

lemma data : SweepData (a.orbit u).v (a.orbit u).δ u.profile where
  vel := h.nice.vm
  shift := h.δ_rm
  material := h.material
  jac := h.jac
  transverse := h.transverse
  start := starts_at_zero (h.δ_good.silent.angular rfl)
  speed := h.fair.speed
  core := ⟨Real.exp (-0.09), by tfast, fun x hx _ => by
    rw [max_eq_right (h.fair.fast x hx)]
    exact h.pair h.unbiased x⟩
  exterior x hx _ := (h.axial_close h.unbiased x hx).trans_le (le_max_left ..)
  swirl := h.swirl

end Anchor

/-! ### Challenge-enabled nominal runs -/

variable [Challenge]

structure Licensed (u : Wind) (a : Seed) (a₀ : Seed) : Prop extends PureRun a u where
  pass : Challenge.goal = .wide →
    Anchor u a₀ ∧ Tracks u (a.orbit u).v (a₀.orbit u).v

lemma Anchor.licensed (h : Anchor u a) :
    Licensed u a a :=
  ⟨h.toPureRun, fun _ => ⟨h, .refl⟩⟩

namespace Licensed

variable {a₀ : Seed} (h : Licensed u a a₀)
include h

lemma transfer {b} (hc : PureRun b u)
    (ht : Tracks u (b.orbit u).v (a.orbit u).v) :
    Licensed u b a₀ :=
  ⟨hc, fun hw => ⟨(h.pass hw).1, ht.trans (h.pass hw).2⟩⟩

lemma robust (hw : Challenge.goal = .wide) {v : V}
    (hv : VMacro .wide v) (hd : ‖v - (a.orbit u).v‖ ≤ Real.exp (-20)) :
    SweepChange .wide (a₀.orbit u).v v := by
  obtain ⟨r, track⟩ := h.pass hw
  have close := (Tracks.absolute h.fair hd).trans track
  refine ⟨r.nice.vm.widen, hv, .inr fun x hx => ⟨u.speed x, h.fair.speed_pos hx,
    h.fair.speed_le x, fun y hy => ?_⟩⟩
  rw [← h.fair.behind hx hy]
  refine ⟨r.forward r.unbiased y hy.mem, ?_, ?_⟩
  · rw [h.fair.norm_speed]
    exact h.fair.at_pair close y
  · intro hz
    rw [swap _ _ ((r.swirl y hy.mem hz).trans (h.swirl y hy.mem hz).symm)]
    exact (norm_ev_le ..).trans (((norm_snd_le (v - (a.orbit u).v)).trans hd).trans (by tfast))

lemma change (hw : Challenge.goal = .wide) : SweepChange .wide (a₀.orbit u).v (a.orbit u).v :=
  h.robust hw h.nice.vm.widen (by rw [sub_self, norm_zero]; tfast)

lemma nice_at (i : World) : (a.orbit u).Nice i.width ceiling :=
  h.nice.world i fun hw =>
    have hr := (h.pass hw).1
    hr.data.onto.transfer hr.charted (h.change hw)

end Licensed

lemma arc_licensed {r : 𝓡 → Seed} {a₀ : Seed}
    (hd : Disc r) (h : ∀ x, ‖x‖ < 1 → Licensed u (r x) a₀) (i : World) :
    PacketPerturbation.Arc i.width (fun x => (r x).orbit u) := by
  have p : PureArc u r := ⟨hd, fun x hx => (h x hx).toPureRun⟩
  cases hi : i.width with
  | narrow => exact p.orbit
  | wide =>
    have hw := World.goal_wide hi
    have hr := ((h 0 (by simp)).pass hw).1
    exact { p.orbit with
      stable := hr.data.onto.stable hr.charted p.velocity fun x hx => (h x hx).change hw }

end

/-!
## Shifting from a pure run

A robustness property used to run many pure solves around the same
anchor. Whenever a second seed has small differences in
force (normalized) and Z, and the beds allow interpolation, we get
a licensed solve there too.
-/

variable {u : Wind} {a b : Seed}

lemma Wind.Fair.drive (hu : u.Fair)
    (hg : VGood .narrow a.force)
    {k} (hf : VPale .narrow (u.s • a.force) k) :
    VPale .narrow (a.drive u) (‖emissionTimescale‖ * k) :=
  have h := ((rm hu.s).vmul_good hg).silent
  ⟨hu.retPale hf.1 h.1, hu.retPale hf.2 h.2⟩

namespace Conservative
variable {w : Width} {F G : V}

lemma zero : Conservative w 0 :=
  ⟨.zero, (map_zero _).trans (map_zero _).symm, map_zero _⟩

lemma add (h : Conservative w F) (g : Conservative w G) : Conservative w (F + G) :=
  ⟨h.good.add g.good, h.closed.add g.closed,
    by rw [Prod.snd_add, map_add, h.mean, g.mean, zero_add]⟩

lemma sub (h : Conservative w F) (g : Conservative w G) : Conservative w (F - G) :=
  ⟨h.good.sub g.good, h.closed.sub g.closed,
    by rw [Prod.snd_sub, map_sub, h.mean, g.mean, sub_self]⟩

lemma smul (h : Conservative w F) (x : 𝓡) : Conservative w (x • F) := by
  refine ⟨h.good.smul _, ?_, ?_⟩
  · rw [Closed, Prod.smul_fst, Prod.smul_snd,
      ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, h.closed]
  · rw [Prod.smul_snd, ContinuousLinearMap.map_smul_of_tower, h.mean, smul_zero]

end Conservative

structure Shift (u : Wind) (a b : Seed) : Prop where
  calm (x : 𝓡) (hx : ‖x‖ ≤ Real.exp 21) :
    Root.Calm (a.root + x • (b.root - a.root)) u
  silent : Silent b.Z
  force : Conservative .narrow b.force
  area : Pale .narrow (b.Z - a.Z) (Real.exp (-30))
  diff : VPale .narrow (u.s • (b.force - a.force)) (Real.exp (-30))

lemma Shift.run_at (h : Shift u a b) (ha : PureRun a u)
    {x : 𝓡} (hx : ‖x‖ ≤ Real.exp 21) :
    PureRun (a + x • (b - a)) u := by
  have g := ha.force.add ((h.force.sub ha.force).smul x)
  have e : Seed.Sound (a + x • (b - a)) u .narrow :=
    ⟨h.calm x hx, (ha.Z.add (h.area.smul _)).mono (by cost_le [hx]),
      ha.silent.add ((h.silent.sub ha.silent).smul _), g⟩
  refine ⟨e, ha.fair, ?_⟩
  have d := ha.fair.drive (a := x • (b - a)) ((h.force.good.sub ha.force.good).smul x)
    (by change VPale _ (u.s • (x • (b.force - a.force))) _
        rw [smul_comm]; exact h.diff.smul x)
  change VPale _ (u.retV (u.s • (a.force + _))) _
  rw [smul_add, map_add]
  exact (ha.drive.add d).mono (by cost_le [hx])

lemma Shift.run (h : Shift u a b) (ha : PureRun a u) :
    PureRun b u := by
  simpa using h.run_at ha (x := 1) (by rw [norm_one]; tfast)

/-- To get the closeness for license transfer, interpolate along
a large-radius disc. -/
lemma Shift.licensed [Challenge] {a₀}
    (h : Shift u a b) (ha : Licensed u a a₀) :
    Licensed u b a₀ := by
  apply ha.transfer (h.run ha.toPureRun)
  let z := cpowN 21
  have g : PureArc u (fun x => a + x • z • (b - a)) := by
    refine ⟨.line _ _, fun x hx => ?_⟩
    rw [smul_smul]
    exact h.run_at ha.toPureRun (by dsimp [z]; rw [norm_mul]; cost_le [hx])
  have t := g.tracks (z := z⁻¹) (by dsimp [z]; tfast)
  rwa [inv_smul_smul₀ (cpowN_pos _).ne', add_sub_cancel, zero_smul, add_zero] at t

end HarmonicTransfer.SpinPadding

end

end OAI.MathematicalPhysics.NavierStokes
