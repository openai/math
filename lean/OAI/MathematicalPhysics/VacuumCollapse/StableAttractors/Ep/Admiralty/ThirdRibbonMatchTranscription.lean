module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutMatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Admiralty.ThirdRibbonMatchGeography
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.ThirdRibbonMatchPolarizations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstHeatDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.Put
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstRound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcFlip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSafeQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafeExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour.CalcComplexChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.Rotate

/-!
# Single-lens launch transcription and Eulerian error

Cast = one trial tape with a reprise. Spot =
one point of its matching rectangle. The launch reading of the packet
predicts the Eulerian `imprint` of the indicial message ansatz; compare
it with the actual ribbon field `gust`. The discrepancy `delta` is measured
after pulling to comoving coordinates.

* `Cast.ink`: admissible ink for the incoming problem.
* `Cast.channel`, `Cast.port`: imprint localized away from longitudinal ends
  (here the left, "port" end suffices).
* `Spot.rough`, `Spot.at_port`, `Spot.launch`: rough bound and the two crucial
  boundary estimates on the discrepancy.
* `Spot.residual`: small Eulerian linear residual, using Taylor remainder
  estimates; derivatives on the small-depth fields cost inverse depth.

Under the ambient `Beacon` tools, uses only `Reel.Breezy` per spot. No
amplification yet. Exponent accounting can be quite generous here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Admiralty

set_option autoImplicit false

open scoped Accelerate

public section
noncomputable section

open scoped Dominance EvRW

open Wharf Packet Stitch ER Ribbon Gauge
open Filter Topology Function

/-- Ambient tools for the one-lens calculation. -/
class Beacon [Epoch] : Prop where
  atlas : Atlas
  invoice {l : ℋ Kit.Lens} : Ev l.Ok → Invoice l (ticket l)
  kiln : Kiln
  blaze : Blaze

attribute [local instance] Beacon.atlas

variable [Epoch]

/-! ## The trial, its ink, its packet -/

/-- All data for a reprise. -/
structure Cast (n : ℕ) where
  r : Reel n
  l : ℋ Kit.Lens
  S : ℋ (X n → Stage)
  m : ℋ (X n → CMsg)
  valid : r.Valid
  ok : Ev l.Ok
  play : r.Reprise l S m

variable {n : ℕ}

namespace Cast
variable (c : Cast n) {t : ℋ ℝ}
variable {x : ℋ (X 4)}

@[expose] section
abbrev k : ℋ Ticket := ticket c.l
abbrev σ : ℋ Seed := c.k.seed
abbrev t₀ : ℋ ℝ := start c.l
abbrev eye : ℋ (X n) := c.r.p
abbrev R : ℋ ℝ := c.r.R
abbrev pc : ℋ (ℝ → X n) := c.r.pc c.l
abbrev inkDot : ℋ (X n → Dot) := fun q => Stitch.dot (c.S q) c.t₀
abbrev power : ℋ (X n → ℝ) := fun q => (c.S q).amp c.t₀
abbrev P : ℋ Parcel := c.k.parcel

abbrev lab : ℋ (X n → X 4 → X 4) := fun q => (c.S q).lab c.l.t
abbrev back : ℋ (X n → X 4 → X 4) := fun q => (c.S q).labInv c.l.t
abbrev imprint : ℋ (X n → TenF) := Reel.imprint c.l c.S c.m
abbrev gust : ℋ (X n → TenF) := c.r.gust c.l

/-- Discrepancy in the lab. -/
def delta : ℋ (X n → TenF) :=
  fun q => (c.gust q - c.imprint q) ∘ c.lab q

end

lemma tape : Tape c.r c.l := ⟨c.valid, c.ok⟩

lemma zero : Ev (c.eye = 0) := c.play.zero

lemma lit (ht : Early c.l t) : Lit c.S c.eye t c.R (c.pc t) :=
  c.play.lit _ ht

lemma coded : Ev (c.r.inc c.l = fun q => c.k.code (c.inkDot q) (c.power q) (c.m q)) :=
  c.play.inc.mono fun h => funext h

lemma lab_eq : Ev ((fun q => Wharf.lab c.l (c.r.L c.l q)) = c.lab) := by
  evt [c.play.pose] with h
  funext q
  unfold Wharf.lab Loom.chart
  rw [h]
  rfl

lemma round (hx : Early c.l (x 0)) :
    Ev (∀ᶠ z in 𝓝 (c.eye, x),
      c.back z.1 (c.lab z.1 z.2) = z.2 ∧ c.lab z.1 (c.back z.1 z.2) = z.2) :=
  (c.lit hx).round _

lemma round_point (hx : Early c.l (x 0)) :
    Ev (c.back c.eye (c.lab c.eye x) = x ∧ c.lab c.eye (c.back c.eye x) = x) :=
  (c.round hx).mono fun h => h.self_of_nhds

variable [Beacon]

lemma hot (ht : Early c.l t) : Hot c.S c.eye t c.R (c.pc t) :=
  Beacon.kiln.hot (c.lit ht)

lemma invoice : Invoice c.l c.k := Beacon.invoice c.ok

lemma shape : Shape c.P := c.invoice.roll.shape

lemma reading : Reading c.l c.k (c.pc c.t₀) c.m c.inkDot c.power := by
  have h := c.hot start_early
  refine ⟨c.invoice, ?_, ?_, ?_, fun i => ?_, c.play.funded⟩
  · evt [c.zero, (c.lit start_early).anchor] with he ha
    rw [← he]
    change Stitch.dot (c.S _) _ = _
    rw [ha]
    rfl
  · evrw [← c.zero]
    exact ((h.axis.prodMk (h.slots.sym [] (Nat.zero_le _))).mask le_top).onBase
  · evrw [← c.zero]
    exact (h.amp.mask le_top).onBase
  · exact (c.tape.step i).pos.mono fun hp => hp _

variable [Ladder]

/-- Incoming ribbon data made from the message are admissible. -/
theorem ink : (c.r.test c.l).IncomingOK c.eye (c.r.inc c.l) := by
  evrw [c.coded, c.zero]
  exact c.reading.ink_code (d := c.r.reed c.l) (Ev.all rfl) (c.valid.cap.mono fun h => h.1)

/-- The funded combination is a legitimate affine family of messages,
even at the current plot costs (which dominate those at launch). -/
lemma affixed (ht : Early c.l t) : Affixed c.P c.m c.eye (c.pc t) freight := by
  obtain ⟨a, b, h, hb⟩ := c.play.funded
  have L := c.invoice.letter
  have e : Ev (c.m c.eye = c.k.letter) := by
    evt [h, c.zero] with h he
    simp [h, he]
  unfold Affixed
  evrw [e, c.zero]
  refine ⟨L, fun i => a i • c.k.letter + b i, ?_, fun i => ?_⟩
  · simpa only [Pi.zero_apply, sub_zero] using h
  · obtain ⟨ha, B⟩ := hb i
    have pc : K.g.Dom (c.pc c.t₀ i) (c.pc t i) := (c.tape.step i).past ht.left
    refine (L.scale_real (ha.trans pc)).plus (B.widen ?_)
    change K.g.Dom (margin * c.pc c.t₀ i) _
    unfold margin freight
    dominance only [pc]

/-- An imprint can only be heard strictly away from the longitudinal ends. -/
lemma channel (hx : Early c.l (x 0)) :
    Ev (uncurry c.imprint =ᶠ[𝓝 (c.eye, x)] 0) ∨
    (Boxed c.l c.σ (c.back c.eye x) ∧ Ev (c.σ.z - 3 * shutter < c.back c.eye x 1)) := by
  by_cases h : Ev (Aisle c.P c.l.t ((c.S c.eye).back x))
  swap
  · left
    evt [Beacon.blaze.off (c.affixed hx) (c.lit hx) (Ev.not_iff.mpr h)] with he
    filter_upwards [he] with z hz
    exact (congrArg Pour.pairCLM hz).trans (map_zero _)
  right
  have win : Ev (c.P.win ≤ breadth ^ 2 / 4) := by
    have wt := (c.shape.ribbon (.all rfl)).2
    unfold Parcel.win
    have low : Ev (H.val⁻¹ ≤ c.P.waist) := wt.mono fun h => h.1
    have high : Ev (c.P.waist ≤ H.val ^ (-0.7 : ℝ)) := wt.mono fun h => h.2.1
    dominance only [low, high, breadth_mag, breadth_pos]
  apply Ev.and_iff.mp
  unfold Early at hx
  evt [h, hx, win, shutter_pos] with h hx w s
  have hc : X.tail (c.back c.eye x) ∈ c.P.cage := h.2
  obtain ⟨hl, hw⟩ := hc.2.2 rfl
  have lbl : c.P.label = X.cons c.σ.z c.σ.y := by
    exact congrArg (fun t => X.cons t c.σ.y) (add_zero c.σ.z)
  rw [lbl] at hl hw
  refine ⟨⟨hx, hl.trans (by linarith only [s]), hw.trans w⟩, ?_⟩
  change |c.back c.eye x 1 - c.σ.z| ≤ _ at hl
  linarith only [(abs_le.mp hl).1, s]

lemma port (hx : Early c.l (x 0))
    (hp : Ev (x 1 = c.σ.z - 3 * shutter)) :
    Ev (uncurry c.imprint =ᶠ[𝓝 (c.eye, c.lab c.eye x)] 0) := by
  rcases c.channel (x := c.lab c.eye x) hx with h | ⟨-, h⟩
  · exact h
  · evt [c.round_point hx, h, hp] with r h hp
    rw [r.1, hp] at h
    exact False.elim (lt_irrefl _ h)

end Cast

/-! ## Which frame is used at launch?

The trial stage evolves its pose by the exact modulation equations,
so column zero of the ribbon loom's central moving chart is precisely
the axial null ray.
-/

section
open StableAttractors.Extensions
open Cyl Source

private lemma center_velocity {s : Packet.Stage} {t : ℝ}
    (h : s.conductor.Plays t) :
    HasDerivAt (fun u => (s.slots u).pose.center)
      (X.tail (Stitch.dot s t).raySeed) t := by
  have kn : (cfg.N : ℕ∞) + 2 ≤ cfg.arity + 1 := by
    norm_cast
    have deep := h.usable.good.deep
    have many := h.usable.good.many
    unfold Config.arity
    omega
  have ht := tensor_temporalAt (h.usable.reg.lower kn) h.usable.temporal
  have hz := h.usable.valid
  have ray := ray_sol (v := rates) (z := fun u => (s.slots u).1) hz ht h.slots.fst_val
  have gr : Ray.Good (tensor s.g) 0 t (s.slots t).pose.ray := by
    refine ⟨⟨ht.smooth.lower le_add_self, ht.eventually_temporal⟩,
      CAt.const _, (Ray.radicand_zero_pos h.usable.temporal).2 ?_⟩
    intro e
    exact hz.ray_neg.ne (congrFun e 0)
  have r := ray.fst_val
  change HasDerivAt _ ((Ray.rhs (tensor s.g) 0 t (s.slots t).pose.ray).1 + 0) t at r
  rw [add_zero, gr.rhs_fst] at r
  exact r

private lemma columns {s : Packet.Stage} {b c : ℝ} {L : Loom}
    (h : s.conductor.Plays (b + c))
    (hp : L.pose = fun t => (s.slots t).pose)
    (hc : CAt 1 s.slots (b + c)) :
    let W := (jac (L.center c).chart (X.cons b focus)).tp
    let d := Stitch.dot s (b + c)
    W 0 = d.raySeed ∧ ∀ i : Fin 2, W i.succ.succ = d.screenSeed i := by
  have hz := h.usable.valid
  have solid : (Stitch.dot s (b + c)).Solid := ⟨h.usable.temporal, hz⟩
  have cg := hc.fst.fst.comp b (contDiffAt_id.add contDiffAt_const)
  have ce : (L.center c).chart = Source.chart (fun t => L.pose (t + c)) := rfl
  rw [ce, hp]
  have dc := (chart_reg (x := X.cons b focus) cg hz).diff1
  constructor
  -- Compare temporal then spatial derivatives.
  · have v := dc.along_time.unique ((hasDerivAt_id b).xcons
      ((center_velocity h).comp_add_const b c))
    exact v.trans ((congrArg (fun j => X.cons j _) solid.ray_time.symm).trans (X.cons_tail _))
  · intro i
    refine (pd_slice i.succ dc).symm.trans ?_
    refine (X.fderiv_cons (differentiableAt_const b) ((hz.fwd_reg focus).diff le_top) _).trans ?_
    rw [fderiv_const_apply]
    rfl

end

/-! ## Estimates at one point of the comparison rectangle

`u` in comoving coordinates -> aligned `align` -> Eulerian `v`.
Basic depth `d`; `D` the signal's depth weight.
For plot derivatives the supplied cost is typically `w`
(or the smaller cost frozen at launch); pay `F` (`w` times `speed`).
With spacetime derivatives too, these costs are `low` (spacetime cost `R`)
and `C` (spacetime cost `speed`).
-/

structure Spot (n : ℕ) extends Cast n where
  u : ℋ (X 4)
  hu : Boxed l (ticket l).seed u

namespace Spot
open scoped Price
variable (x : Spot n)

abbrev t : ℋ ℝ := x.u 0
abbrev d : ℋ ℝ := depth x.l x.t
abbrev D : ℋ ℝ := x.d ^ Source.m rates
abbrev w : ℋ (X n) := x.pc x.t
abbrev F : ℋ (X n) := fare x.r x.l x.u
abbrev C : ℋ (Fin n ⊕ Fin 4 → ℝ) := cap x.r x.l x.u
abbrev low : ℋ (Fin n ⊕ Fin 4 → ℝ) := Sum.elim x.w (fun _ => x.R)
abbrev z : ℋ (X n × X 4) := (x.eye, x.u)
abbrev v : ℋ (X 4) := x.lab x.eye x.u
abbrev align : ℋ (X 4) := Wedge.com Cyl.focus rates x.l.t x.u

lemma early : Early x.l x.t := x.hu.early

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jet at the plot and comoving coordinates (multi-affine plot mask). -/
abbrev jet (f : ℋ (X n × X 4 → E)) (a : ℋ ℝ) :=
  K.g.Sym ⊤ f x.z x.C a Mask.simple.left

/-- Jet after pulling a laboratory-frame (Eulerian) field to comoving coordinates. -/
abbrev flow (f : ℋ (X n → X 4 → E)) :=
  x.jet (uncurry fun q => f q ∘ x.lab q)

abbrev breeze := x.r.Breezy x.l x.σ x.u
abbrev first := Ev (x.t = x.t₀)

lemma dpos : Ev (0 < x.d) := .all (Real.exp_pos _)
lemma Dpos : Ev (0 < x.D) := x.dpos.mono fun h => Real.rpow_pos_of_pos h _

lemma d_bd : K.Bd 0 x.d :=
  x.early.bound.mono
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Epoch.tiny_pos _).le)

lemma RI_le : Ev (RI ≤ x.R) := x.valid.cap.mono And.left

variable [Ladder]

/-- Even this modest depth gain more than covers theta-losses. -/
lemma spare : K.Bd (-100000 * theta) (x.d ^ (α * srcDepth / 20)) :=
  (x.early.pow (by price only : 0 ≤ α * srcDepth / 20)).mono (by price only)

lemma R_speed : K.g.Dom x.R speed := by
  have h : Ev (x.R ≤ RSolver) := x.valid.cap.mono And.right
  unfold RSolver at h
  dominance only [h, x.RI_le, speed_mag]

lemma wF (i : Fin n) : K.g.Dom (x.w i) (x.F i) := by
  change K.g.Dom _ (speed * x.w i)
  dominance only [speed_mag]

lemma start_cost (i : Fin n) : K.g.Dom (x.pc x.t₀ i) (x.F i) :=
  ((x.tape.step i).past x.early.left).trans (x.wF i)

lemma low_le : ∀ i, K.g.Dom (x.low i) (x.C i)
  | .inl i => x.wF i
  | .inr _ => x.R_speed

lemma widen {f : ℋ (X n → TenF)} {a : ℋ ℝ}
    (h : x.r.Docked x.l f x.u (H.val ^ 4) a) : x.flow f a := by
  unfold flow jet
  evrw [← x.lab_eq]
  unfold Reel.Docked at h
  have m : K.g.Dom (H.val ^ 4) speed := by dominance only [speed_mag]
  exact h.cost (into_cap x.r x.l x.u m)

lemma gap : x.flow (fun q => (x.r.L x.l q).G - (x.S q).g) (x.D ^ (0.4 : ℝ)) :=
  x.widen (x.play.gap _ x.hu)

lemma pcost : K.g.Dom (x.P.cost x.R) speed :=
  x.R_speed.max (by change K.g.Dom (H.val ^ 6) _; dominance only [speed_mag])

private lemma pcap :
    ∀ i, K.g.Dom ((Sum.elim x.w (X.cons x.R (fun _ => x.P.cost x.R))) i) (x.C i)
  | .inl i => x.wF i
  | .inr i => by cases i using Fin.cases; exact x.R_speed; exact x.pcost

lemma jet_of_shell {f : ℋ (X n × X 4 → E)} {a : ℋ ℝ}
    (h : K.g.Sym ⊤ f x.z (braise x.eye x.w x.l.t x.u).costs a) : x.jet f a :=
  (h.cost (into_cap x.r x.l x.u H_speed)).mask le_top

variable [Beacon]

/-! ### Bounds at comoving and Eulerian points -/

section
open scoped VDom
omit [Ladder]

lemma bounded : K.Bd 0 (X.tail x.u) := by vdom [x.hu.bounded x.ok x.invoice.seed]

lemma heat : Hot x.S x.eye x.t x.R x.w := x.hot x.early

lemma shell : Braised x.S x.eye x.R x.w x.l.t x.u :=
  Beacon.kiln.braised (x.lit x.early) x.bounded x.early.tiny

lemma warm : WarmSpot x.S x.eye x.R x.w x.align :=
  x.heat.spot (.all rfl) x.shell.near

abbrev path : ℋ (X n × X 4 → X n × X 4) := fun z => (z.1, x.lab z.1 z.2)

private lemma flips : Flip x.eye x.u x.lab x.back :=
  ⟨x.shell.drift.uc, x.shell.driftInv.uc,
    (x.round x.early).mono fun h => h.mono fun _ => And.left,
    (x.round (x := x.v) x.early).mono fun h => h.mono fun _ => And.right⟩

lemma fiber {f : ℋ (X n → X 4 → E)}
    (hf : UCAt ⊤ (uncurry f) (x.eye, x.v)) (k : ℕ) :
    Ev (∀ᶠ z in 𝓝 x.z, CAt k (f z.1) (x.lab z.1 z.2)) := by
  evt [x.flips.limit, slices hf k] with go h
  exact go.eventually h

lemma flow_uc {f : ℋ (X n → X 4 → E)} {a : ℋ ℝ} (hf : x.flow f a) :
    UCAt ⊤ (uncurry f) (x.eye, x.v) :=
  x.flips.undo hf.uc

lemma g_uc : UCAt ⊤ (uncurry fun q => (x.S q).g) (x.eye, x.v) :=
  (x.warm.g.sym [] (Nat.zero_le _)).uc

end

lemma blazing : Blazing x.S x.eye x.R x.w x.P x.m freight x.l.t x.u :=
  Beacon.blaze.blazing x.shape (x.affixed x.early) (x.lit x.early) x.d_bd x.bounded

lemma stage_input : x.flow (fun q => (x.S q).input) 1 := by
  have ff : K.g.Fits ⊤ x.path x.z x.low x.low :=
    Fits.id.fst.prodMk (x.shell.drift.fits fun _ => by dominance only)
  exact ((x.warm.input.comp (f := x.path) ff).cost x.low_le).mask le_top

/-! ### Rough and side match; precision of the imprint -/

lemma rough_imprint : x.flow x.imprint (x.D * K.val ^ (1 : ℝ)) := by
  refine (((x.blazing.size.clm Pour.pairCLM).cost x.pcap).mask le_top).mono ?_
  change K.g.Dom (x.D * H.val ^ Epoch.big 44_500_000 * freight) _
  unfold freight
  dominance only

abbrev precision : ℋ ℝ := x.D / x.d * K.val ^ (-9000 * theta)

lemma quiet_imprint :
    x.flow (fun q => (x.S q).fr.linF (x.S q).g (x.imprint q)) x.precision := by
  have h := ((x.blazing.quiet x.early.tiny).clm Pour.pairCLM).cost
    (c' := x.C) (fun | .inl i => x.wF i | .inr _ => x.pcost)
  refine ((h.mask le_top).mono ?_).congr ?_
  · change K.g.Dom
      (x.d ^ (Source.m rates + α * srcDepth / 20) *
        H.val ^ Epoch.big 44_500_000 * H.val ^ (1e-9 : ℝ) * freight) _
    unfold freight precision D
    dominance only [x.dpos, x.spare, x.d_bd]
  · evt []
    filter_upwards with z
    exact (Stage.pair_L (x.S z.1) _ _).symm

lemma rough (h : x.breeze) : Charted x.r x.l x.u x.delta 1 :=
  ((x.widen h.gust).mono (by
    change K.g.Dom x.D (x.D * K.val ^ (1 : ℝ))
    dominance only)).sub x.rough_imprint

lemma at_port (h : x.breeze) (hp : Ev (x.u 1 = x.σ.z - 3 * shutter)) (b : ℝ) :
    Charted x.r x.l x.u x.delta b := by
  refine (x.widen (h.port hp b)).congr ?_
  evt [x.flips.limit, x.port x.early hp] with go h
  filter_upwards [go.eventually h] with z hz
  change x.gust z.1 _ - uncurry x.imprint (x.path z) = _
  rw [hz, Pi.zero_apply, sub_zero]
  rfl

/-! ## Negligibility at launch

Modulo dust throughout (through-plot negligible; `mist`):
* The metric at the plane point is the axial metric of
  the initial stage: `axial_real`.
* Hence its frame is the initial axial frame: `frame`.
* So decoding works: `read`.
* Thus, after normalization, gust equals imprint:
  both give the real polarization of `leading`. See `send`, `launch`.
-/

abbrev mist (f g : ℋ (X n → E)) := Mist x.eye x.F Mask.simple f g

omit [Ladder] in
private lemma dust (hf : x.first) : K.Negl x.d := by
  unfold d
  unfold first at hf
  evrw [hf]
  exact depth_negl

abbrev realG : ℋ (X n → Ten ℝ) := fun q => (x.r.L x.l q).G (x.lab q x.u)

private lemma axial_real (hf : x.first) :
    x.mist x.realG (fun q => (x.inkDot q).1) := by
  refine Mist.trans (v := fun q => (x.S q).g (x.lab q x.u)) ?_ ?_
  · intro b
    refine x.gap.onBase.mono ?_
    unfold D
    dominance only [x.dpos, x.dust hf, Atlas.good.m_positive]
  · change x.mist _ (fun q => (x.S q).axis x.t₀)
    intro b
    unfold first at hf
    evrw [← hf]
    refine (x.jet_of_shell x.shell.metric_axis).onBase.mono ?_
    change K.g.Dom (1 * x.d ^ (rates.α 0)) (K.val ^ b)
    dominance only [x.dpos, x.dust hf, α_low 0]

open Ribbon.ScaleGeom

private lemma frame0 (hf : x.first) :
    x.mist (fun q => Dot.frameFor (x.inkDot q, x.realG q)) (fun q => (x.inkDot q).frame) := by
  obtain ⟨b, hb, cv⟩ := x.reading.limiting
  have cd : Cv (x.inkDot x.eye) b := by
    refine cv.congr_ev ?_
    evrw [x.zero]
    exact .all rfl
  have sd : K.g.Sym ⊤ x.inkDot x.eye x.F 1 Mask.simple := by
    evrw [x.zero]
    exact x.reading.axis.cost x.start_cost
  exact ((Mist.refl x.inkDot).prod (x.axial_real hf)).smooth (sd.prodMk sd.fst)
    ((continuousAt_id.prodMk continuousAt_fst).tendsto.comp cd) hb.smooth_frameFor

abbrev lo : ℋ ℝ := (album x.l).s.lo
abbrev planePt : ℋ (X 3 → X 4) := fun y => Fin.snoc y x.lo

variable {y : ℋ (X 3)}

abbrev cross (y : ℋ (X 3)) := Ev ((album x.l).s.Cross (x.planePt y))
abbrev landed (y : ℋ (X 3)) :=
  Ev (∀ᶠ q in 𝓝 x.eye, album.place (x.r.tubes q) x.l (x.planePt y) = x.lab q x.u)

/-- The incoming frame agrees with the stage's axial frame, modulo dust.
Indeed the workshop frame approximation uses exactly the stage columns,
except the metric in that approximation: there we use `axial_real`. -/
private lemma frame (hf : x.first) (hc : x.cross y) (hl : x.landed y) :
    x.mist (fun q => (x.r.tube x.l q).frm (x.planePt y)) (fun q => (x.inkDot q).frame) := by
  refine Mist.trans ?_ (x.frame0 hf)
  intro b
  obtain ⟨i, hi⟩ := exists_nat_gt (-b)
  have hy : (x.r.test x.l).In (x.planePt y) :=
    ⟨hc, (Atlas.shop.test x.ok (x.valid.inner x.ok).toValid).1.lo⟩
  have f := x.tape.product.approx _ hy (.all rfl) i
  refine ((f.onBase.cost x.start_cost).mono ?_).congr ?_
  · change K.g.Dom (K.val ^ (-(i : ℤ))) (K.val ^ b)
    dominance only [hi]
  · have h := x.hot start_early
    have slots := slices (f := fun q => (x.S q).slots) (h.slots.sym [] (Nat.zero_le _)).uc 1
    evt [h.plays, slots, x.play.pose, hl] with h r pose hl
    have go : ContinuousAt (fun q => (q, x.t₀)) x.eye :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [go.eventually h, go.eventually r, hl] with q play r e
    symm
    obtain ⟨ray, screens⟩ := columns (b := x.lo) (c := x.l.t) play (pose q) r
    have g : gOf (x.r.tube x.l q) (x.planePt y) = unpack (x.realG q) :=
      congrArg (fun v => unpack ((x.r.L x.l q).G v)) e
    exact congrArg (Sub.sub _) (congr (congr (congr (congrArg axFrame g)
      ray) (screens 0)) (screens 1))

open Stitch.Harmonic

omit [Ladder] [Beacon] in
private lemma real_tip (s : Stage) (c t ψ : ℝ) (z : Pair) :
    Source.liftColumn (s.axis t) (s.slots t)
      (s.amp t • Source.rot (2 * rates.ω * (t - c)) (realWave (ph ψ • z) ψ)) =
    realPair (s.tipC c t z) := by
  have w : realWave (ph ψ • z) ψ = (2 : ℝ) • (fun i => (z i).re) := by
    funext i
    change 2 * (ph (-ψ) * (ph ψ * z i)).re = 2 * (z i).re
    simp [← mul_assoc, ph, ← Complex.exp_add]
  rw [w, ← Source.Radio.rotate_eq, map_smul, Source.Radio.rotate_eq, smul_comm]
  change _ = (2 : ℝ) • s.tip c t (fun i => (z i).re)
  simp [Source.liftColumn, Stage.tip, smul_smul, mul_assoc]

abbrev phase : ℋ (X 3 → ℝ) := fun y => y 0 / x.k.s.lam

abbrev lead : ℋ (X n → Ten ℝ) :=
  fun q => realPair ((x.S q).leading x.l.t (x.m q) x.u)

/-- The wave prescribed as incoming data (`inc`), translated from
ribbon frame at the launch plane. -/
abbrev sing : ℋ (X 3 → X n → Ten ℝ) := fun y q =>
  inBase ((x.r.tube x.l q).frm (x.planePt y))
    ((x.r.inc x.l q).field (y, x.phase y))

private lemma read (hf : x.first) (hc : x.cross y) (hl : x.landed y)
    (hp : Ev (plane (x.σ.label (y 0)) (X.tail y) = X.tail x.u)) :
    x.mist (x.sing y) x.lead := by
  have f := x.frame hf hc hl
  unfold mist Mist at f ⊢
  unfold sing
  evrw [x.zero] at f
  evrw [x.zero, x.coded]
  refine Mist.trans (x.reading.reconstruct (y := y) hc (x.phase y) x.start_cost f)
    (Mist.of_germ ?_)
  unfold first t at hf
  evt [hf, hp]
  filter_upwards with q
  unfold Cast.σ at hp
  unfold lead Stage.leading unwrap
  have r : x.k.spin = 2 * rates.ω * (x.t₀ - x.l.t) := by
    unfold Cast.t₀ start
    rw [add_sub_cancel_right]
    rfl
  rw [hf, hp, r]
  exact real_tip ..

private lemma send (hf : x.first) :
    x.mist (fun q => x.D⁻¹ • x.imprint q (x.lab q x.u)) x.lead := by
  have h := ((x.blazing.lead x.early.tiny).clm Pour.pairCLM).cost x.pcap
  intro b
  refine ((h.mask le_top).onBase.mono ?_).congr ?_
  · change K.g.Dom (x.d ^ (0.3 * α) * H.val ^ Epoch.big 44_500_000 * freight) _
    unfold freight
    dominance only [x.dust hf, x.dpos]
  · evt []
    filter_upwards with q
    symm
    rw [map_sub, map_smul]
    rfl

/-- At launch the normalized discrepancy is plot-negligible. -/
lemma launch (h : x.breeze) (hf : x.first) (b : ℝ) :
    Slice x.r x.l x.u x.delta b := by
  obtain ⟨y, hy, hl, mist⟩ := h.initial hf
  have landed : x.landed y := by
    unfold Spot.landed
    evrw [← x.lab_eq]
    exact hl
  obtain ⟨hc, hp⟩ := Ev.and_iff.mp hy
  have rd := x.read hf hc landed hp
  have a : x.mist (fun q => x.D⁻¹ • x.gust q (x.lab q x.u)) (x.sing y) := by
    intro i
    evrw [← x.lab_eq]
    exact (mist i).cost x.wF
  have m := ((a.trans rd).trans (x.send hf).symm) b
  refine ((Sym.const (Dom.refl (a := x.D))).smul m).congr ?_
  evt [x.Dpos] with hd
  filter_upwards with q
  rw [← smul_sub, smul_inv_smul₀ hd.ne']
  rfl

/-! ## Eulerian residual -/

/-- Raw charge for two derivatives. -/
abbrev bill : ℋ ℝ := (speed * x.d⁻¹) ^ 2

lemma flow_input {f : ℋ (X n → TenF)} {a : ℋ ℝ} (h : x.flow f a) :
    x.flow (fun q => (0 : Frozen).input (f q)) (a * x.bill) := by
  have reg (w : List (Fin 4)) (hw : w.length ≤ 2) :
      x.flow (fun q => pds w (f q)) (a * x.bill) := by
    refine (x.flips.cross (s := a) (b₀ := x.d⁻¹) (c₀ := speed) h
      (fun j => ?_) (fun _ => Dom.refl) w).mono ?_
    · refine Sym.pi fun i => ?_
      exact (((x.shell.jacInv.cost x.low_le).mask le_top).apply i).apply j
    · unfold bill
      dominance only [hw, x.dpos, x.d_bd, speed_mag]
  apply Sym.pi
  intro j
  cases j with
  | g i => exact (reg [] (by decide)).apply i
  | p j i => exact (reg [j] (by simp)).apply i
  | q j k i => exact (reg [j, k] (by simp)).apply i
  | data i =>
    change x.flow (fun _ => fun y => (0 : Frozen).data y i) _
    rw [Frozen.data_zero]
    exact Sym.zero

/-! ### Nonlinear Taylor error

Apply the Eulerian linear operator to gust minus imprint:
* Gust satisfies the nonlinear equation of variations to high precision
  (`surge`). But this is based at the loom metric, not at the ideal stage
  metric. The gap is small (depth power), and the gust itself is small.
  Thus replacing by the linearized equation at stage metric is affordable:
  quadratic error, either gust × gust or gap × gust. Importantly, only
  one factor needs the full gust precision. See `tangent`, `paid`.
* Imprint has small linear residual by the formal expansion: `quiet_imprint`.
* Subtract: `split_error`, `residual`.
-/

/-- Both gust and gap measures enjoy room for a few derivatives. -/
private lemma buffer :
    K.g.Dom (x.D ^ (0.4 : ℝ)) (x.d ^ 4 * K.val ^ (-100000 * theta)) := by
  unfold D
  let a := α * srcDepth / 20
  have h : K.Bd (-100000 * theta) (x.d ^ a) := x.spare
  have room : 4 + a ≤ Source.m rates * 0.4 := by
    have hm : 100 + 800 * ((1000 * srcDepth : ℕ) : ℝ) < Source.m rates := Atlas.good.m_high
    unfold a
    price only [hm]
  dominance only [x.dpos, x.d_bd, h, room]

private abbrev small : ℋ ℝ := x.D * x.bill
private abbrev large : ℋ ℝ := x.D ^ (0.4 : ℝ) * x.bill

omit [Ladder] in
private lemma sl : K.g.Dom x.small x.large := by
  unfold small large D
  dominance only [x.dpos, x.d_bd, Atlas.good.m_positive]

private lemma vanishes : ¬ K.g.Dom (1 : ℋ ℝ) x.large := by
  unfold large bill
  dominance only [x.buffer, x.dpos, x.d_bd, speed_mag]

private lemma paid : K.g.Dom (x.large * x.small) x.precision := by
  unfold large small bill precision
  dominance only [x.buffer, x.dpos, x.d_bd, speed_mag]

private lemma tangent {f g h : ℋ (X n × X 4 → Inp ℝ)}
    (hf : x.jet f 1) (hs : K.g.Safe {j | j.Good} (f x.z))
    (hg : x.jet g x.large) (hh : x.jet h x.small) :
    x.jet (fun z =>
      Inp.localF (f z + g z + h z) - Inp.localF (f z + g z) -
        fderiv ℝ Inp.localF (f z) (h z)) x.precision := by
  let U : Set (Inp ℝ) := {j | j.Good}
  have op : IsOpen U := isOpen_iff_mem_nhds.2 fun _ => Inp.good_eventually
  let p : ℋ (X n × X 4 → Inp ℝ) := fun z => f z + g z
  let w : ℋ (X n × X 4 → Inp ℝ) := fun z => p z + h z
  have bump {u v : ℋ (X n × X 4 → Inp ℝ)} (hu : x.jet u 1) (hs : K.g.Safe U (u x.z))
      (hd : x.jet (fun z => v z - u z) x.large) :
      x.jet v 1 ∧ K.g.Safe U (v x.z) := by
    have hm := (Dom.total _ _).resolve_right x.vanishes
    constructor
    · simpa using (hd.mono hm).add hu
    · refine hs.perturb op (fun h => x.vanishes (h.trans ?_))
      simpa [dist_eq_norm] using hd.val.norm
  have d₁ : x.jet (fun z => p z - f z) x.large := by simpa [p] using hg
  have d₂ : x.jet (fun z => w z - p z) x.small := by simpa [w] using hh
  obtain ⟨jp, sp⟩ := bump hf hs d₁
  obtain ⟨jw, sw⟩ := bump jp sp (d₂.mono x.sl)
  have smooth : COn ⊤ Inp.localF U := fun _ => Inp.localF_cAt
  have diff : COn ⊤ (fderiv ℝ Inp.localF) U := fun j hj => (smooth j hj).fderiv_right (by simp)
  have slope := d₁.diff_post jp hf sp hs op diff
  have quad := d₂.quad_post jw jp sw sp op smooth
  refine (((quad.mono ?_).add (slope.eval hh)).mono x.paid).congr ?_
  · simpa only [pow_two] using x.sl.mul (Dom.refl (a := x.small))
  · evt []
    filter_upwards with z
    rw [show w z - p z = _ from add_sub_cancel_left .., _root_.sub_apply, sub_add_sub_cancel]

abbrev diff : ℋ (X n → TenF) := fun q => x.gust q - x.imprint q

lemma diff_uc (h : x.breeze) : UCAt ⊤ (uncurry x.diff) (x.eye, x.v) :=
  x.flow_uc (x.rough h)

omit [Epoch] [Ladder] [Beacon] in
private lemma split_error {g b w i : TenF} {z : X 4} (s : Frozen)
    (ht : (s.input g z).Good)
    (hg : CAt 2 g z) (hb : CAt 2 (b - g) z)
    (hw : CAt 2 w z) (hi : CAt 2 i z) :
    let j := s.input g z
    let p := j + (0 : Frozen).input (b - g) z
    let δ := (0 : Frozen).input w z
    s.linF g (w - i) z = (s.F (b + w) z - s.F b z) -
        (Inp.localF (p + δ) - Inp.localF p - (fderiv ℝ Inp.localF j) δ) - s.linF g i z := by
  intro j p δ
  have ep : p = s.input b z := by simpa [p, j] using (s.input_add hg hb).symm
  have cb : CAt 2 b z := by simpa using! hb.add hg
  have ef (v : TenF) : (s.input v z).localF = s.F v z := rfl
  rw [ep, ← s.input_add cb hw, ef, ef, sub_sub_cancel,
    Inp.fderiv_localF ht, s.linF_apply_sub g hw hi]
  rfl

/-- Eulerian residual, measured after pulling to comoving coordinates. -/
lemma residual (h : x.breeze) :
    x.flow (fun q => (x.S q).fr.linF (x.S q).g (x.diff q)) x.precision := by
  have sur : x.flow (x.r.surge x.l) x.precision := x.widen h.surge
  have safe := x.warm.safe.liftFromOrdinary (G := K.g)
  have hs := safe.mono (s' := {j : Inp ℝ | j.Good}) (fun _ => Inp.good_of_temporal)
  have gust := x.widen h.gust
  have err := x.tangent x.stage_input hs (x.flow_input x.gap) (x.flow_input gust)
  refine ((sur.sub err).sub x.quiet_imprint).congr ?_
  evt [hs.mem, x.stage_input.uc.continuous,
    x.fiber x.g_uc 2, x.fiber (x.flow_uc x.gap) 2, x.fiber (x.flow_uc gust) 2,
    x.fiber (x.flow_uc x.rough_imprint) 2, x.play.frozen] with t go g b w i fr
  filter_upwards [go.eventually (Inp.good_eventually t), g, b, w, i] with z t g b w i
  simp only [uncurry, comp_apply, Reel.surge, Pi.sub_apply, fr]
  exact split_error _ t g b w i

end Spot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Admiralty
