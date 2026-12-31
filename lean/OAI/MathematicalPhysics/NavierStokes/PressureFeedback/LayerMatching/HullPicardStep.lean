module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ShellVector
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.AwakeAPI
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Estate.Couple
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Estate.GeometryAtDepth
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Near
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Sailing
import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.Analysis.AsymptoticField.InducedField
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField AnalyticDisc
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LayerMatching

open Analysis.AsymptoticField MovingDomain Set
open PressureFeedback NonlinearStack
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Estate

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "Pot" => AsymptoticVector3 → 𝓡
local notation "Vec" => ST → AsymptoticVector3
local notation "Ten" => ST → AsymptoticMatrix3

open Real (exp exp_pos exp_le_exp)
open Matrix
open PressureFeedback.Geo (rod scale)

open Motor

variable [Scale]
variable (E : Estate)

/-- Hull built from a pre-velocity. -/
def drive (w : Vec) : Hull where
  w := w
  Q := Motor.drift E.start (Motor.wind E.S (E.selfAlong w))
  rev := Motor.back E.start (Motor.wind E.S (E.selfAlong w))

def loadRun (π : Pot) (r : Vec) : Hull := E.drive (E.drift π + r)

/-! ## Exterior velocity and price -/

/-- Associated dynamic laws, even on a trial. -/
structure Issued (w : Vec) : Prop where
  current : MovingDomain.Current E.dom E.core E.S (E.selfAlong w) 0
  glow : MovingDomain.glow E.dom E.S (E.selfAlong w) = E.selfField w
  curl : EqOn (MovingDomain.curlY E.S (E.selfAlong w)) (MovingDomain.curlY E.S w) E.dom

namespace OK

variable {E} (e : E.OK)
include e

theorem open_margin : IsOpen (E.dom \ E.core) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hp, hn⟩
  have c : Continuous (fun q : 𝓡 × AsymptoticVector3 => ‖E.dx * (p.2 - q.2)‖) := by fun_prop
  filter_upwards [e.region.isOpen.mem_nhds hp,
    c.continuousAt.eventually_lt continuousAt_const (x₀ := p) (g := fun _ => 1) (by simp)]
    with q hq close
  refine ⟨hq, fun k => hn ⟨hp.1, ?_⟩⟩
  rw [← add_sub_cancel q.2 p.2]
  exact e.stable_K k.2 close

variable {w : Vec} {A : ℝ}

theorem issued [NearlyInternal.ColKernelTheory]
    (r : RegularOn w E.dom) (i : MovingDomain.Inside E.dom E.core w) :
    E.Issued w := by
  have h := e.move.of_impulse e.inlage.slice (e.inlage.lading r i) (i.curlY e.open_margin)
  unfold MovingDomain.pullOp MovingDomain.emitOp at h
  rw [e.move.denPush_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem regular_put (h : E.Ball w A) (t) :
    Regular (MovingDomain.freeze (MovingDomain.put2 E.dom E.S w) t) :=
  (e.move.slice t).regular_put (e.inlage.slice t)
    ((h.1.reg e.ledger.sheet).freeze t) (h.2.slice t)

theorem price_selfField [NearlyInternal.ColKernelTheory]
    (h : E.Ball w A) (p) : ‖E.selfField w p‖ ≤ A := by
  refine (NearlyInternal.cLeray_op.norm (e.regular_put h p.1) zero_lt_one (c := 0) (A := A) ?_ ?_ p.2
    (.inl (by norm_num))).trans (by simp)
  · intro y hy
    rw [mem_closedBall_zero_iff]
    obtain ⟨x, hx, rfl⟩ : y ∈ MovingDomain.freeze E.S p.1 '' MovingDomain.fibre E.dom p.1 :=
      by_contra fun n => hy (MovingDomain.put_off n)
    exact (e.jet _ hx).norm
  · exact MovingDomain.put_norm_le (f := MovingDomain.freeze w p.1)
      (Y := MovingDomain.freeze E.S p.1) (S := MovingDomain.fibre E.dom p.1)
      h.1.nonneg (fun _ hx => h.1.bound hx)

theorem translation (u : AsymptoticVector3) : MovingDomain.Place E.Ω (fun x => x + u) := by
  refine Place.build (Y := fun x => x + u) e.open_Ω (RegularOn.id.add (.const u))
    (add_left_injective u).injOn
    (fun x _ => ?_)
  change (jacobianWithin univ (fun y => id y + u) x).det = _
  rw [jacobianWithin_add_const, jacobianWithin_id, det_one]

variable [NearlyInternal.ColKernelTheory]

/-- Moving through discs: charting by the same label shift at
every label. Pair bounds are exactly the clearance hypothesis. -/
theorem disc_selfAlong {w : 𝓡 → Vec} (h : ∀ z, ‖z‖ < 1 → E.Ball (w z) A)
    (d : Pulse E.dom w) {p} (hp : p ∈ E.dom) {v} (hv : v ∈ E.dirs) :
    Disc (fun z => E.selfAlong (w z) (p + z • v)) := by
  let q (x : AsymptoticVector3) (z : 𝓡) := (p.1, x) + z • v
  let T z := (q p.2 z).1
  let f z := MovingDomain.freeze (MovingDomain.put2 E.dom E.S (w z)) (T z)
  let χ z x := E.S (q x z)
  have speed (z : 𝓡) (hz : ‖z‖ < 1) : E.speed (z • v) < 1 := by
    rw [E.speed_smul]
    trop [hz, (E.mem_dirs _).mp hv]
  have mem z hz x hx : q x z ∈ E.dom :=
    e.stable ⟨hp.1, hx⟩ (speed z hz)
  have place z hz : MovingDomain.Place E.Ω (χ z) :=
    (e.move.place (T z)).comp (e.translation (z • v.2)) (fun x hx => mem z hz x hx)
  suffices chart : NearlyInternal.KernelChart E.Ω χ f by
    refine chart.disc_cLeray (x := fun z => χ z p.2) ?_ []
    intro x hx _
    have pair := e.pair_disc hp.1 hp.2 hx hv
    exact ⟨fun _ => pair.tate, fun z hz => (pair.norm_le hz).trans (by simp [χ, q])⟩

  refine {
    change := fun z hz => (place z hz).toIsChange
    reg := fun z hz => e.regular_put (h z hz) (T z)
    det := fun x hx => (Disc.const 1).congr fun z hz => by
      rw [(place z hz).vol x hx, abs_one]
    pull := ?_
    cover := ?_
  }
  · intro z hz
    obtain ⟨K, k, i, j⟩ := e.inset
    refine ⟨K, k, j, fun y hy => ?_⟩
    obtain ⟨u, hu, rfl⟩ := (e.move.slice (T z)).inside_put ((h z hz).2.slice _) trivial hy
    refine ⟨u + -(z • v.2), i (e.stable_K hu.2 ?_), ?_⟩
    · rw [mul_neg, norm_neg]
      exact ((E.speed_lt_one _).mp (speed z hz)).2
    · change E.S (T z, u + -(z • v.2) + z • v.2) = E.S (T z, u)
      rw [neg_add_cancel_right]
  · intro x hx
    have dq : Disc (q x) := (Disc.const _).add (Disc.id.smul (Disc.const v))
    refine (e.disc_substitute (fun z hz => (h z hz).1.filed) d dq
      (p := (p.1, x)) ⟨hp.1, hx⟩ (fun z hz => by simpa [q] using speed z hz)).congr (fun z hz => ?_)
    exact (e.move.put_apply (mem z hz x hx)).symm

theorem lineExtensionBound_selfAlong (h : E.Ball w A) :
    MovingDomain.LineExtensionBound E.L (E.selfAlong w) A := by
  have issued := e.issued (h.1.reg e.ledger.sheet) h.2
  refine e.of_discs h.1.nonneg issued.current.reg.ni fun p hp v hv => ?_
  exact (e.disc_selfAlong (fun _ _ => h) (fun _ _ => Disc.const _) hp hv).bdisc
    (fun _ _ => e.price_selfField h _)

theorem pulse_selfAlong {w : 𝓡 → Vec} (h : ∀ z, ‖z‖ < 1 → E.Ball (w z) A)
    (d : Pulse E.dom w) : Pulse E.dom (E.selfAlong ∘ w) := by
  intro p hp
  simpa only [smul_zero, add_zero, Function.comp_apply] using e.disc_selfAlong h d hp E.dirs_zero

end OK

/-! ## Launch impulse -/

theorem drift_eq (π : Pot) (p : ST) :
    E.drift π p = (E.bar E.S p)⁻¹ᵀ *ᵥ (π p.2 • ((Geo.scale E.d)ᵀ *ᵥ asymptoticUnitVec 2)) := by
  rw [← mulVec_smul, mulVec_mulVec, ← transpose_mul, bar, Geo.scale_inv_bar]
  rfl

abbrev tariff := exp (2 * E.p) / E.d ^ 2

namespace OK

variable {E} (e : E.OK)
include e
variable {π : Pot} {r : Vec}

theorem seed_lineExtensionBound (h : E.Seed π) :
    MovingDomain.LineExtensionBound E.L.sheet (π ∘ Prod.snd) (exp E.p) :=
  e.of_jet (exp_pos _).le
    (h.reg.comp RegularOn.id.snd (fun _ hp => hp.2))
    (fun _ hp => (h.jet _ hp.2).comp_snd (fun _ hv => hv.2))

theorem priced (s : E.TrialRun π r)
    {M} (m : 1 ≤ M) (b : ∀ x ∈ E.Ω, ‖π x‖ ≤ M) :
    E.Ball (E.drift π + r) (exp E.g ^ 2 * M / E.d ^ 2) := by
  let z := (Geo.scale E.d)ᵀ *ᵥ asymptoticUnitVec 2
  have hz : ‖z‖ = (E.d ^ 2)⁻¹ := by
    have f : z = Pi.single 2 ((rod E.d ^ 2)⁻¹) := by
      funext i
      simp only [z, Geo.scale, diagonal_transpose, mulVec_diagonal, asymptoticUnitVec]
      fin_cases i <;> simp
    rw [f, Pi.norm_single, norm_inv, norm_pow, Geo.norm_rod e.d]

  have seed := e.reprice (e.seed_lineExtensionBound s.seed).filed (zero_le_one.trans m)
    (fun _ p => b _ p.2)
  have d := (e.lineExtensionBound_inv.transpose.mulVec (seed.smul (.const _ z))).congr
    (g := E.drift π) (fun p _ => E.drift_eq π p)
  rw [hz] at d
  refine ⟨(d.add s.ball.1).mono (by trop [e.d, e.depth, lin% e.p, lin% e.g, m]),
    Inside.add ?_ s.ball.2⟩
  intro p hp n
  refine ⟨hp.1, s.seed.inside hp.2 (fun z => n ?_)⟩
  rw [Estate.drift, z, zero_smul, mulVec_zero]

theorem base_price (s : E.TrialRun π r) :
    E.Ball (E.drift π + r) E.tariff :=
  let h := e.priced s (M := exp E.p) (by trop [lin% e.p])
    (fun x hx => (s.seed.jet x hx).norm)
  ⟨h.1.mono (by trop [e.d, lin% e.room, lin% e.g]), h.2⟩

end OK

/-! ## Flow and gauge displacement -/

/-- Radius for the flow in cap units. -/
abbrev floatRate := exp (5 * E.p) / E.d

/-- A drive, before using a launch law. -/
structure Run (w : Vec) : Prop extends E.Issued w where
  ball : E.Ball w E.tariff
  price : MovingDomain.LineExtensionBound E.L (E.selfAlong w) E.tariff
  wind : Wind E.L E.start (Motor.wind E.S (E.selfAlong w)) E.floatRate
  drifts : Drifts E.L E.start (Motor.wind E.S (E.selfAlong w)) E.floatRate
  sails : Sails E.start E.S (E.selfAlong w) E.dom

/-- Label displacement in gauge units. -/
def displace (q : Vec) (p : ST) :=
  (Geo.scale E.d)⁻¹ *ᵥ (q p - p.2)

namespace OK

variable {E} (e : E.OK)
include e

theorem glow_pure [NearlyInternal.ColKernelTheory] :
    MovingDomain.glow E.dom E.S (MovingDomain.dot E.S) = 0 :=
  funext fun p => congrFun ((e.move.place p.1).glow_zero
    (v := MovingDomain.freeze (MovingDomain.dot E.S) p.1)
    (fun x hx => e.nocurl (p.1, x) hx)) p.2

theorem current [NearlyInternal.ColKernelTheory] :
    MovingDomain.Current E.dom E.core E.S (MovingDomain.dot E.S) (E.H ∘ MovingDomain.along E.S) where
  move := e.move
  reg := e.move.reg_dot
  inset := e.inlage.slice
  inside := fun _ hp hn => (hn (e.nocurl _ hp)).elim
  div _ := e.move.div_dot
  velo p hp := by rw [e.glow_pure, Pi.zero_apply, add_zero]; exact e.incident p hp

theorem sliceStart : (E.L.slice E.start).dom = E.Ω := MovingDomain.fibre_prod_of_mem e.start _

theorem flow_tiny : E.floatRate < 1 := by trop [e.depth, e.d, lin% e.p]

theorem near_cap {q : Vec} (n : Near E.L E.start q E.floatRate) {p} (hp : p ∈ E.dom) :
    ‖E.dx * (q p - p.2)‖ < 1 :=
  (LineExtensionBound.bound n hp).trans_lt e.flow_tiny

theorem near_core {q : Vec} (n : Near E.L E.start q E.floatRate) :
    MapsTo (MovingDomain.along q) E.core E.core := by
  intro p hp
  refine ⟨hp.1, ?_⟩
  change q p ∈ E.K
  rw [← add_sub_cancel p.2 (q p)]
  exact e.stable_K hp.2 (e.near_cap n (e.inlage.sub hp))

variable {v w : Vec}

theorem holds (r : E.Run w) : Holds E.start E.S (E.selfAlong w) E.core :=
  ⟨e.near_core r.drifts.near, e.near_core r.drifts.nearBack⟩

variable {A : ℝ}

theorem raw_wind (h : MovingDomain.LineExtensionBound E.L v A) :
    MovingDomain.LineExtensionBound E.L
      ((Geo.scale E.d)⁻¹.mulVec ∘ Motor.wind E.S v) (exp E.g ^ 2 * A) :=
  (e.lineExtensionBound_inv.mulVec h).congr (fun p _ => by
    dsimp only
    rw [Function.comp_apply, Motor.wind, mulVec_mulVec, Estate.bar, Geo.bar, Matrix.mul_inv_rev])

theorem input_wind (h : MovingDomain.LineExtensionBound E.L v E.tariff) :
    Wind E.L E.start (Motor.wind E.S v) E.floatRate where
  epoch := ⟨_, _, e.epoch, fun _ a => a.elim⟩
  op := e.move.op
  short := e.span
  lt := e.flow_tiny
  small := by
    have z := e.raw_wind h
    let m := ((e.ledger.linear e.start).mk' _).toContinuousLinearMap
    have f := ((LineExtensionBound.const _ (scale E.d)).mulVec z).clm m
    refine (e.reprice f.filed (by show 0 ≤ E.floatRate; trop [e.d])
      (fun p hp => (e.cap _).trans (by trop [z.bound hp, e.d, lin% e.room, lin% e.g]))).congr
        (fun p _ => ?_)
    dsimp only
    rw [Function.comp_apply, mulVec_inv _ (by simp)]
    rfl

theorem finer (r : E.Run w) (h : MovingDomain.LineExtensionBound E.L (E.selfAlong w) A) :
    MovingDomain.LineExtensionBound E.L (E.displace (E.drive w).Q) (exp E.g ^ 2 * A) ∧
    MovingDomain.LineExtensionBound E.L (E.displace (E.drive w).rev) (exp E.g ^ 2 * A) :=
  r.drifts.finer (M := mulVec (scale E.d)⁻¹)
    ⟨mulVec_add _, fun _ _ => mulVec_smul ..⟩ (e.raw_wind h)

theorem y_drive (r : E.Run w) :
    MovingDomain.LineExtensionBound E.L (E.root (E.drive w) - E.S) (exp (100 * E.p) / E.d ^ 2) := by
  let q := (E.drive w).Q
  have f : MovingDomain.LineExtensionBound E.L (E.root (E.drive w)) 1 :=
    (r.drifts.near.carries e.epoch e.flow_tiny).pull e.lineExtensionBound_S
  refine e.reprice (f.sub e.lineExtensionBound_S).filed (by trop [e.d]) (fun p hp => ?_)
  let u := E.displace q p
  have b : ‖u‖ ≤ exp E.g ^ 2 * E.tariff := (e.finer r r.price).1.bound hp
  have eq : scale E.d *ᵥ u = q p - p.2 := by
    unfold u displace
    rw [mulVec_inv _ (by simp)]
  have d := e.disp hp u (by rw [eq]; exact e.near_cap r.drifts.near hp)
  rw [eq, show p + (0, q p - p.2) = MovingDomain.along q p from Prod.ext
    (add_zero _) (add_sub_cancel ..)] at d
  exact d.trans (by trop [b, e.d, lin% e.room, lin% e.g])

theorem offsetting {q} (h : MovingDomain.LineExtensionBound E.L (E.displace q) A) :
    MovingDomain.LineExtensionBound E.L (E.offset q) (E.d * A) := by
  have g := (LineExtensionBound.const _ (rod E.d)).smul h
  rw [Geo.norm_rod e.d] at g
  exact g.congr fun _ _ => by rw [offset, stretch_eq, smul_mulVec]; rfl

variable [NearlyInternal.ColKernelTheory]

theorem trim (r : E.Run w) (h : E.Ball w A) {B : ℝ}
    (b : exp E.g ^ 2 * E.d ^ 2 * A ≤ B) :
    E.Trim (E.drive w) B := by
  have a : A ≤ B / E.d ^ 2 := by trop [b, e.d, lin% e.g, h.1.nonneg]
  have c : E.d * (exp E.g ^ 2 * A) ≤ B / E.d := by trop [b, e.d, h.1.nonneg]
  have k := e.lineExtensionBound_selfAlong h
  obtain ⟨u, v⟩ := e.finer r k
  exact ⟨e.jet_of (h.1.mono a), e.jet_of (k.mono a),
    e.jet_of ((e.offsetting u).mono c), e.jet_of ((e.offsetting v).mono c)⟩

theorem run [EpochAPI] (h : E.Ball w E.tariff) : E.Run w :=
  let k := e.lineExtensionBound_selfAlong h
  let g := e.input_wind k
  {e.issued (h.1.reg e.ledger.sheet) h.2 with
    ball := h
    price := k
    wind := g
    drifts := Wind.drifts g
    sails := Wind.sails g e.move (k.reg e.ledger.sheet)
  }

theorem dock [Geo.CollarTheory] {π r} (s : E.TrialRun π r) (a : E.Run (E.drift π + r)) :
    E.Docked π (E.loadRun π r) := by
  let h := E.loadRun π r
  have m : MovingDomain.Move E.dom (E.root h) := a.sails.move a.current.div
  have k := a.drifts
  have y := e.y_drive a
  have b := e.charge_bar_diff y
  have g := a.sails.glow e.current a.current
  rw [e.glow_pure, zero_add, a.glow] at g
  have sx : ∀ x ∈ E.Ω, h.Q (E.start, x) = x := fun _ hx => k.start _ ⟨e.start, hx⟩
  refine ⟨?_, m, y, fun x hx => congrArg E.S (Prod.ext rfl (sx x hx)), ?_, fun _ _ => congrFun g _⟩
  · exact {
      inside := a.ball.2
      reg := a.ball.1.reg e.ledger.sheet
      move := a.sails.relabel m
      rev := k.P.reg
      q := k.maps
      back := k.mapsBack
      inv := fun {t} ht =>
        ⟨fun x hx => k.leftInv (t, x) ⟨ht, hx⟩, fun x hx => k.rightInv (t, x) ⟨ht, hx⟩⟩
      start := sx
      ode := k.dot
      trim := fun hm bm => e.trim a (e.priced s hm bm) (by trop [e.d, hm, lin% e.g])
      fee := e.trim a a.ball (by trop [e.d, lin% e.room, lin% e.g])
      drift := by
        rw [show (E.loadRun π r).w = E.drift π + r from rfl, add_sub_cancel_left]
        exact e.jet_of (s.ball.1.mono (by trop [e.d, lin% e.p]))
      y := e.jet_of (y.mono (by trop [e.d, lin% e.p]))
      bar := e.jet_of (b.mono (by trop [e.d, lin% e.p]))
      close := e.close m.reg
        (fun _ p => (y.bound p).trans (by trop [e.d, lin% e.p]))
        (fun _ p => (b.bound p).trans (by trop [e.d, lin% e.p]))
    }
  · intro t ht
    have d : MovingDomain.fibre E.dom t = E.Ω := MovingDomain.fibre_prod_of_mem ht _
    have b := congrArg (fun S => MovingDomain.fibre S t) a.sails.image
    simpa only [MovingDomain.fibre_image, d] using! b

theorem dormant (a : E.Run w) (h : EqOn w 0 E.dom) :
    E.Still (E.drive w) ∧ EqOn (E.selfAlong w) 0 E.dom := by
  have ball : E.Ball w 0 :=
    ⟨(LineExtensionBound.zero _).congr h, a.ball.2⟩
  have p := e.lineExtensionBound_selfAlong ball
  have f := (e.finer a p).1
  rw [mul_zero] at f
  refine ⟨⟨h, fun x hx => congrArg E.S (Prod.ext rfl ?_)⟩,
    fun _ hx => norm_le_zero_iff.mp (p.bound hx)⟩
  have z := norm_le_zero_iff.mp (f.bound hx)
  have z' := congrArg (scale E.d).mulVec z
  rw [displace, mulVec_inv _ (by simp), mulVec_zero] at z'
  exact sub_eq_zero.mp z'

end OK
/-! ## Updating the hull

The next Picard iterate by impulse. Full stress law at a
fixed point and the smallness estimate that gives contraction.
-/

/-- Velocity charge: vortex and (negative) stress divergence.
Everything in pure labels. -/
def charge (h : Hull) (σ : Ten) : Vec :=
  vortex E.S (E.v h) - MovingDomain.sdivY E.S (σ ∘ MovingDomain.along h.rev)

/-- Momentum advance in gauge units. -/
def work (f : Vec) (p : ST) :=
  (E.bar E.S p)ᵀ *ᵥ f p

def tally (f : Vec) (p : ST) :=
  intervalIntegral E.start p.1 (fun t => E.work f (t, p.2))

def advance (f : Vec) (p : ST) :=
  (E.bar E.S p)⁻¹ᵀ *ᵥ E.tally f p

/-- Cabin actuator. -/
def helm : Cabin where
  hull := E.loadRun
  step h σ := E.advance (E.charge h σ)

abbrev burn := exp (10 ^ 35 * E.p) / E.d ^ 3

namespace OK

variable {E} (e : E.OK)
include e

variable {w f : Vec} {σ : Ten}

section Prices
variable {A : ℝ}

theorem jac (h : MovingDomain.LineExtensionBound E.L f A) :
    MovingDomain.LineExtensionBound E.L (MovingDomain.jacY E.S f) (E.d * exp (2 * E.p) * A) :=
  (((e.charge_bar h).matMul e.lineExtensionBound_inv).mono
    (by trop [e.d, lin% e.room, lin% e.g, h.nonneg])).congr
    (fun _ _ => (Geo.bar_ratio ..).symm)

theorem stress (h : E.Ball σ A) :
    E.Ball (MovingDomain.sdivY E.S σ) (E.d * exp (2 * E.p) * A) :=
  ⟨LineExtensionBound.pi
    (by trop [h.1.nonneg, e.d]) (fun i => (e.jac (h.1.rowApply i)).trace),
    h.2.sdivY e.open_margin⟩

theorem curl (h : MovingDomain.LineExtensionBound E.L f A) :
    MovingDomain.LineExtensionBound E.L (MovingDomain.curlY E.S f) (E.d * exp (2 * E.p) * A) := by
  unfold MovingDomain.curlY axial
  jets [e.jac h]
  simp [(e.jac h).nonneg]

theorem carry_stress (a : E.Run w) (h : E.Ball σ E.window) :
    E.Ball (σ ∘ MovingDomain.along (E.drive w).rev) E.window := by
  refine ⟨(a.drifts.nearBack.carries e.epoch e.flow_tiny).pull h.1, ?_⟩
  intro p hp n
  have hq := (e.holds a).there (h.2 (a.drifts.mapsBack hp) n)
  exact ⟨hp.1, (a.drifts.rightInv _ hp) ▸ hq.2⟩

theorem pay_charge (a : E.Run w) (h : E.Ball σ E.window) :
    E.Ball (E.charge (E.drive w) σ) E.burn := by
  have s := e.stress (e.carry_stress a h)
  have v := a.price.cross (e.curl a.price)
  change E.Ball (vortex E.S (E.selfAlong w) - _) _
  refine ⟨(v.sub s.1).mono (by trop [e.d, lin% e.p]), Inside.sub ?_ s.2⟩
  intro p hp n
  exact a.current.inside hp fun z => n (by rw [vortex, z, map_zero])

theorem work_lineExtensionBound (h : MovingDomain.LineExtensionBound E.L f A) :
    MovingDomain.LineExtensionBound E.L (E.work f) (exp E.g * A) :=
  e.lineExtensionBound_bar.transpose.mulVec h

end Prices

theorem advance_off {p} (hp : p ∈ E.dom) (h : ∀ q ∈ E.dom, q.2 = p.2 → f q = 0) :
    E.advance f p = 0 := by
  have z : EqOn (fun t => E.work f (t, p.2)) (fun _ => 0) (uIcc E.start p.1) :=
    fun t ht => by dsimp only; rw [work, h _ (e.star hp t ht) rfl, mulVec_zero]
  rw [advance, tally, intervalIntegral_congr z, intervalIntegral_const, smul_zero, mulVec_zero]

theorem push [EpochAPI] (a : E.Run w) (h : E.Ball σ E.window) :
    E.Ball (E.advance (E.charge (E.drive w) σ)) E.small := by
  have c := e.pay_charge a h
  refine ⟨(e.lineExtensionBound_inv.transpose.mulVec (e.prim (e.work_lineExtensionBound c.1))).mono
    (by trop [e.d, lin% e.room, lin% e.g]), ?_⟩
  intro p hp n
  by_contra k
  exact n (e.advance_off hp fun q hq g => c.2.eq_zero hq fun i => k ⟨hp.1, g ▸ i.2⟩)

end OK

theorem charge_zero (h : Hull) :
    E.charge h 0 = vortex E.S (E.v h) :=
  sub_eq_self.mpr (funext fun _ => MovingDomain.sdivY_const 0)

/-! ## Law at a fixed point -/

namespace OK

variable {E} (e : E.OK)
include e
variable {w f : Vec}

theorem form_advance (r : RegularOn f E.dom) {p} (hp : p ∈ E.dom) :
    MovingDomain.oneForm E.S (E.advance f) p =
      intervalIntegral E.start p.1 (fun t => MovingDomain.oneForm E.S f (t, p.2)) := by
  have ni : NearlyInternalOn (fun t => MovingDomain.oneForm E.S f (t, p.2)) (uIcc E.start p.1) :=
    (e.move.reg_oneForm r).ni.comp (NearlyInternalOn.id.prod (.const _)) (fun t => e.star hp t)
  have eq : E.tally f p = (Geo.scale E.d)ᵀ *ᵥ intervalIntegral E.start p.1
    (fun t => MovingDomain.oneForm E.S f (t, p.2)) := by
    let L := (Geo.scale E.d)ᵀ.toLin'.toContinuousLinearMap
    refine Eq.trans (intervalIntegral_congr (fun t _ => ?_)) (intervalIntegral_clm ni L)
    change E.work f (t, p.2) = (scale E.d)ᵀ *ᵥ _
    rw [work, Estate.bar, Geo.bar, transpose_mul, ← mulVec_mulVec]
    rfl
  rw [MovingDomain.oneForm, advance, eq, mulVec_mulVec (v := intervalIntegral ..), ← transpose_mul,
    Estate.bar, Geo.scale_inv_bar, mulVec_invT _ (e.move.det _ hp).isUnit]

theorem nocurl' : EqOn (MovingDomain.curlY E.S (MovingDomain.dot E.S)) 0 E.dom :=
  fun p hp => e.nocurl p hp

theorem euler_pure [NearlyInternal.ColKernelTheory] :
    MovingDomain.Euler E.dom E.core E.S (E.H ∘ MovingDomain.along E.S) 0 :=
  { e.current with
    reg_force := .const _
    eqn := fun _ hp => (e.move.curl_accel_zero e.nocurl' hp).trans (MovingDomain.curlY_const _).symm }

/-- Pure launch equivalently zero potential. -/
theorem start_pure : MovingDomain.Starts E.dom E.S (MovingDomain.dot E.S) E.start 0 := by
  refine (e.move.starts_iff e.move.reg_dot (.const _)).mpr (fun x hx => ?_)
  have z := (e.move.swirl_zero_iff (e.move.reg_dot.regAt (e.move.nhds hx)) hx).mpr
    (e.nocurl' hx)
  exact z.trans (ccurl_const ..).symm

variable {π : Pot}

/-- Impulse equation with a regular charge implies linearized Euler. -/
theorem momentum (a : E.Run w)
    (g : RegularOn (fun x => π x • (asymptoticUnitVec 2 : AsymptoticVector3))
      (MovingDomain.fibre E.dom E.start))
    (r : RegularOn f E.dom) (eq : EqOn w (E.drift π + E.advance f) E.dom) :
    MovingDomain.Delta E.dom E.core E.S (E.selfAlong w) 0 f ∧
      MovingDomain.Starts E.dom E.S (E.selfAlong w) E.start (fun x => π x • asymptoticUnitVec 2) := by
  let m x := π x • (asymptoticUnitVec 2 : AsymptoticVector3)
  let k := MovingDomain.momentumPrim E.S f E.start m
  have form : EqOn (MovingDomain.oneForm E.S w) k E.dom := by
    intro p hp
    rw [MovingDomain.oneForm, eq hp, Pi.add_apply, mulVec_add, Estate.drift,
      mulVec_invT _ (e.move.det _ hp).isUnit]
    exact congrArg (m p.2 + ·) (e.form_advance r hp)
  have v := a.current.reg
  have curl : EqOn (MovingDomain.labelCurl k) (MovingDomain.swirl E.S (E.selfAlong w)) E.dom := by
    intro p hp
    have n := e.move.nhds hp
    have rw_ := (a.ball.1.reg e.ledger.sheet).regAt n
    exact (MovingDomain.labelCurl_congr (form.symm.eventuallyEq_of_mem n)).trans
      ((e.move.swirl_eq_iff rw_ (v.regAt n) hp).mpr (a.curl hp).symm)
  have force := e.move.recoil_of_impulse v r e.nocurl' (e.move.reg_momentumPrim e.star g r)
    curl (fun _ => e.move.dot_momentumPrim e.star g r)
  refine ⟨⟨a.current, r, fun _ hp => force hp⟩, (e.move.starts_iff v g).mpr (fun x hx => ?_)⟩
  exact (curl hx).symm.trans (congrArg (fun s => ccurl univ s x) MovingDomain.momentumPrim_init)

variable [NearlyInternal.ColKernelTheory] {σ : Ten}

/-- With the actual velocity charge, this gives stressed Euler for
the root. -/
theorem balance (s : E.Seed π) (a : E.Run w) (h : E.Ball σ E.window)
    (eq : EqOn w (E.drift π + E.advance (E.charge (E.drive w) σ)) E.dom) :
    E.Balance π (E.drive w) σ := by
  have r := h.1.reg e.ledger.sheet
  let m x := π x • (asymptoticUnitVec 2 : AsymptoticVector3)
  have g : RegularOn m (MovingDomain.fibre E.dom E.start) :=
    (s.reg.smul (.const _)).mono (fun _ hx => hx.2)
  have c := e.momentum a g ((e.pay_charge a h).1.reg e.ledger.sheet) eq
  have k := a.sails.with_stress (h := 0) (e.holds a) e.euler_pure e.start_pure r c
  rw [add_zero, zero_add] at k
  exact k

theorem fixed {r} (s : E.TrialRun π r) (a : E.Run (E.drift π + r)) (h : E.Ball σ E.window)
    (eq : EqOn (E.advance (E.charge (E.loadRun π r) σ)) r E.dom) :
    E.Balance π (E.loadRun π r) σ :=
  e.balance s.seed a h fun p hp => congrArg (E.drift π p + ·) (eq hp).symm

theorem quiet
    {r} (a : E.Run (E.drift π + r)) (z : EqOn π 0 E.Ω) (n : EqOn r 0 E.dom) :
    E.Still (E.loadRun π r) ∧ EqOn (E.advance (E.charge (E.loadRun π r) 0)) 0 E.dom := by
  have h := e.dormant a (fun p hp => by
    rw [Pi.add_apply, Estate.drift, z hp.2, n hp, Pi.zero_apply, zero_smul, mulVec_zero, zero_add])
  rw [charge_zero]
  refine ⟨h.1, fun _ hp => e.advance_off hp fun q hq _ => ?_⟩
  have v : E.v (E.loadRun π r) q = 0 := h.2 hq
  simp [vortex, v]

end OK

/-! ## Pulse -/

namespace OK

variable {E} (e : E.OK)
include e
variable {w : 𝓡 → Vec}

variable [EpochAPI] [NearlyInternal.ColKernelTheory]

theorem pulse_drive (a : ∀ z, ‖z‖ < 1 → E.Run (w z)) (h : Pulse E.dom w) :
    E.Plot (E.drive ∘ w) ∧
    ∀ σ : 𝓡 → Ten, (∀ z, ‖z‖ < 1 → E.Ball (σ z) E.window) → Pulse E.dom σ →
      Pulse E.dom (fun z => E.advance (E.charge (E.drive (w z)) (σ z))) := by
  have v := e.pulse_selfAlong (fun z hz => (a z hz).ball) h
  have flows := Wind.pulse (fun z hz => (a z hz).wind)
    (fun p hp => (Disc.const _).mulVec (v p hp))
  constructor
  · exact ⟨h, flows.1, flows.1.near e.epoch e.flow_tiny (fun z hz => (a z hz).drifts.near)
      (fun _ _ => Disc.const _) (fun _ _ => e.lineExtensionBound_S.filed)⟩
  intro σ b d
  let f z := E.charge (E.drive (w z)) (σ z)
  have carried : Pulse E.dom (fun z => σ z ∘ MovingDomain.along (E.drive (w z)).rev) :=
    flows.2.near e.epoch e.flow_tiny (fun z hz => (a z hz).drifts.nearBack) d
      (fun z hz => (b z hz).1.filed)
  have stress := carried.sdivY (Y := E.S) e.move.isOpen fun z hz =>
    (e.carry_stress (a z hz) (b z hz)).1.reg e.ledger.sheet
  have vortex := v.vortex (Y := E.S) e.move.isOpen fun z hz => (a z hz).current.reg
  have charge : Pulse E.dom f := fun p hp => (vortex p hp).sub (stress p hp)
  intro p hp
  unfold advance tally
  exact (Disc.const _).mulVec (Disc.ci
    (fun t ht => (Disc.const _).mulVec (charge _ (e.star hp t ht))) (fun z hz =>
      (e.work_lineExtensionBound (e.pay_charge (a z hz) (b z hz)).1).ni.comp
        (NearlyInternalOn.id.prod (.const _)) (fun t => e.star hp t)))

theorem pulse_test {π r} (h : E.Testing π r) :
    E.Plot (fun z => E.helm.hull (π z) (r z)) ∧
    ∀ σ : 𝓡 → Ten, (∀ z, ‖z‖ < 1 → E.Ball (σ z) E.window) → Pulse E.dom σ →
      Pulse E.dom (fun z => E.helm.step (E.helm.hull (π z) (r z)) (σ z)) :=
  e.pulse_drive (w := fun z => E.drift (π z) + r z)
    (fun z hz => e.run (e.base_price (h.trial z hz)))
    (fun p hp => ((Disc.const (MovingDomain.frame E.S p)⁻¹ᵀ).mulVec
      ((h.potential _ hp.2).smul (Disc.const (asymptoticUnitVec 2 : AsymptoticVector3)))).add
        (h.pulse p hp))

end OK

/-! ## Illumination -/

namespace Light

variable {E} (e : E.OK) {s : Sky AsymptoticVector3} (h : E.Light s)
include e h

theorem period : s.color.period ⊆ E.U :=
  e.ord.out (h.launch.symm ▸ e.start) h.gate

theorem above : Above E.L E.start s :=
  ⟨h.dom.trans e.sliceStart.symm, h.period e, h.launch, h.stable⟩

theorem fit : s.Fit E.L := (h.above e).fit e.epoch

variable [EpochAPI] {v w : Vec}

theorem light_shift {q} (n : Near E.L E.start q E.floatRate) (l : Lit s q)
    (f : MovingDomain.HasLineExtensionBound E.L v) (g : Lit s v) : Lit s (v ∘ MovingDomain.along q) :=
  n.lit e.epoch e.flow_tiny (h.fit e) (l.sub lit_labels) f g

theorem light_frame (f : MovingDomain.HasLineExtensionBound E.L v)
    (g : Lit s v) : Lit s (MovingDomain.frame v) :=
  Lit.of_entry fun i j => (g.dirDerivWithin_slice (h.fit e) f (asymptoticUnitVec j)).apply i

theorem light_inv : Lit s (fun p => (MovingDomain.frame E.S p)⁻¹) :=
  (h.light_frame e e.lineExtensionBound_S.filed h.awake.lit).adjugate.congr h.stable
    (fun p hp => inv_of_det_one (e.move.vol p ((h.fit e).sub hp)))

theorem light_drift {π : Pot} (d : Lit s (π ∘ Prod.snd)) :
    Lit s (E.drift π) :=
  (h.light_inv e).transpose.mulVec (d.smul (Lit.const (asymptoticUnitVec 2 : AsymptoticVector3)))

theorem light_vortex (f : MovingDomain.HasLineExtensionBound E.L v) (g : Lit s v) :
    Lit s (vortex E.S v) := by
  have m : Lit s (MovingDomain.jacY E.S v) := (h.light_frame e f g).matMul (h.light_inv e)
  exact g.vortex m

theorem light_advance (g : Lit s v) :
    Lit s (E.advance v) := by
  have l : Lit s (E.bar E.S) :=
    (h.light_frame e e.lineExtensionBound_S.filed h.awake.lit).matMul (Lit.const _)
  have i : Lit s (fun p => (E.bar E.S p)⁻¹) :=
    l.adjugate.congr h.stable (fun _ hp => inv_of_det_one (e.det_bar ((h.fit e).sub hp)))
  have k : Lit s (E.work v) := l.transpose.mulVec g
  have p : Lit s (E.tally v) := by
    have t := k.prim
    rw [h.launch] at t
    exact t
  exact i.transpose.mulVec p

variable [AwakeAPI]

theorem spread (a : E.Run w) (d : Lit s w) (c : E.Close (E.root (E.drive w))) :
    E.Shines s (E.drive w) ∧ Lit s (E.advance (E.charge (E.drive w) 0)) := by
  have port : Awake.Port s E.dom E.core E.S := {
    awake := h.awake
    stable := h.stable
    support := ⟨_, e.inlage, h.period e⟩
    travel := e.move.toTravel
    domain := fun _ ht => (MovingDomain.fibre_prod_of_mem (h.period e ht) _).trans h.dom.symm
  }
  have v : Lit s (E.selfAlong w) := by
    have k := port.pullLeray (a.ball.1.reg e.ledger.sheet) a.ball.2 d
    rw [e.move.denPush_eq] at k
    exact k
  have q : Lit s (E.drive w).Q :=
    (a.drifts.lit (h.above e) ((h.light_inv e).mulVec v)).1
  rw [charge_zero]
  have z := h.light_shift e a.drifts.near q a.price.filed v
  refine ⟨⟨d, v, ?_, z⟩,
    h.light_advance e (h.light_vortex e a.price.filed v)⟩
  refine h.awake.perturb h.stable
    (h.light_shift e a.drifts.near q e.lineExtensionBound_S.filed h.awake.lit)
    ⟨E.fee / E.d, (div_lt_one e.d).mpr e.cheap, ?_⟩
  rw [h.dom]
  intro t ht x hx y hy
  rw [sub_sub_sub_comm]
  exact c.pair (h.period e ht) hx hy

end Light

omit [Scale]

public theorem cabin [NearlyInternal.ColKernelTheory]
    [Geo.CollarTheory] [EpochAPI] [AwakeAPI] : CabinTheory where
  offer := by
    intro _ E e
    refine ⟨E.helm, ?_, fun h => (e.pulse_test h).1, fun h => (e.pulse_test h).2 _⟩
    intro π r s
    have a := e.run (e.base_price s)
    have d := e.dock s a
    exact {
      dock := d
      impulse := rfl
      step := e.push a
      fixed := e.fixed s a
      quiet := e.quiet a
      lit := fun h t u => h.spread e a ((h.light_drift e t).add u) d.kept.close
    }

end Estate
end PressureFeedback.LayerMatching

end

end OAI.MathematicalPhysics.NavierStokes
