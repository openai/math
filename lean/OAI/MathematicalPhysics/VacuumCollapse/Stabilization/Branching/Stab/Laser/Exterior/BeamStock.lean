module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamPrism
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailAdapter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamStamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Tail supply and ray transport

Transport on the incoming sleeves (Hl; [V] K2): bring in the retarded
solvers and exact positive-intensity amplitude from the tail theory.
This gives the leading seam message used in choosing seeds and controller
devices (`Wick`).

Use a width-12 sleeve (label-time coordinates, over an interval for
each label). Convert Eulerian source to unit-speed (`descale`);
the resulting transport problems on the sleeves are solved here,
with echo-weighted jet estimates:

* `prismPrim`: time primitive (phase equation).
* `brush`: wave transport (for real amplitudes); outgoing data
  supplied at seam, incoming retarded.

For the outgoing sleeves (finite flights), compactness uses the
larger wedge.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped Topology Real ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genInjectivity false
set_option genSizeOf false
attribute [local irreducible] AllJetAt

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
variable {θ : Turf}

namespace Board

/-! ## Supply at a fixed solver board -/

section
variable (B : Board θ)

def deck (i : Fin B.count) : TailDeck θ B.count where
  τ := B.τ
  f := B.fleet
  i := i
  shape := id
  P := B.key.param
  ν := 0
  song := 0
  dP := (B.τ.scene.denv B.τ.u (0 : Song θ).u).uncurry

def reserve (i : Fin B.count) : ℝ :=
  B.fleet.clock i (-B.fleet.L/2) - B.fleet.cut i .back

def outerKey : Key :=
  { B.key with zone := B.M.D B.tag 1.5 1.5 }

/-- Solver supply, including a ready tail deck. -/
structure Stock : Prop extends B.Globe where
  turf : θ.Valid
  slots_per : Function.Periodic B.τ.slots B.P
  base_per : Function.Periodic B.key.base (tx B.P 0)
  param_per : Function.Periodic B.key.param (tx B.P 0)
  outer : B.outerKey.Core
  nested {x} : x ∈ closure B.D → B.tag.coord x ≠ 0 → x ∈ B.outerKey.zone
  works (i) : (B.deck i).Works 12 (B.reserve i)

/-- Supply for a specified campaign. -/
structure Portico (v : Show θ) (j : Next.Beam) : Prop extends B.Stock where
  wears : Wears B.fleet j
  per : BeamPer j B.fleet.P
  take : B.τ = v.toTake

end

variable {B : Board θ}

namespace Globe

variable (G : B.Globe)
include G

lemma reserve_pos (i) : 0 < B.reserve i := by
  have h := G.fleet_core.L_pos
  unfold reserve Fleet.cut Half.sign
  apply sub_pos.mpr
  apply G.fleet_core.clock_mono
  · constructor <;> dsimp [Fleet.maxT] <;> linarith
  · constructor <;> dsimp [Fleet.maxT] <;> linarith
  · dsimp; linarith

lemma tray {i} : B.sleeve i .back 12 ⊆ (B.deck i).tray 12 (B.reserve i) := by
  intro y hy
  obtain ⟨hl, ht⟩ := (G.sleeve_back (by norm_num)).mp hy
  refine ⟨hl, ?_⟩
  have h := G.fleet_core.L_pos
  have hs : - (B.fleet.L/100) < y 1 ∧ y 1 < B.fleet.L/100 :=
    abs_lt.mp (G.fleet_core.short (hl.trans (by norm_num)))
  have hc : B.fleet.clock i (-B.fleet.L/2) < B.fleet.clock i (y 1) := by
    apply G.fleet_core.clock_mono
    · constructor <;> dsimp [Fleet.maxT] <;> linarith
    · constructor <;> dsimp [Fleet.maxT] <;> linarith
    · linarith
  change y 0 + _ < B.fleet.clock i (y 1)
  unfold reserve
  linarith

omit G in
private lemma per {R : Type} {f : Ground R} {p : ℝ} (hp : Function.Periodic f p) :
    Function.Periodic f.uncurry (tx p 0) := by
  intro x
  simp [Ground.uncurry, sp_add, hp _]

variable [Cusp.Engine] [Gear.Climate] [Tracks]

theorem stock [MoldAPI] [TailAdapterAPI] {v : Show θ} (voc : Vocal v v.toTake B.M)
    (match_take : B.τ = v.toTake) (metric : B.fleet.g = v.site.i)
    (outer : B.outerKey.Core) : B.Stock := by
  have on := match_take.symm ▸ voc.base_on
  refine ⟨G, on.valid, on.periodic.q, per on.period, per (on.studio.periodic.env Ha.orthodox on.period),
    outer, ?_, fun i => TailAdapterAPI.works (s := v) (M := B.M) ?_ (G.reserve_pos i)⟩
  · obtain ⟨_, _, _, b⟩ := G.ref
    obtain ⟨_, -, f⟩ := b.fit
    exact fun hx => f.nested (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
  refine {
    vocal := voc
    take := match_take
    metric := metric
    core := ⟨_, G.fleet_core.toBaseCore, ?_⟩
    tail := G.tail
    width := by norm_num
    shape := fun _ _ => by simp [deck, contDiffAt_id]
    exponent := by
      change -(0.4 * θ.α) < 0
      unfold Turf.α
      rw [neg_neg_iff_pos]; positivity
    rates := rfl
    input := Or.inl ⟨rfl, rfl⟩
    param := Or.inr (Or.inl ⟨rfl, rfl⟩) }
  rw [show v.view = B.tag by rw [← match_take]; rfl]
  exact B.M.D_subset G.sector_valid.weights (by norm_num) (by norm_num)

end Globe

end Board

section

open Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Ray.Layout Optics Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK

variable [Requested] [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount] [Suit]

class GlobeAPI : Prop where
  portico {e} : Requested.valid e → (board e).Portico (Base.show0 e) (Suit.beam e)

variable [Plan.API] [Mount.API] [Layout.Wedges] [TableAPI]
variable [Stage] [RenderBaseAPI] [Cusp.Engine] [Gear.Climate] [Wedge.StageAPI]

theorem provideGlobeAPI [MoldAPI] [Tracks] [TailAdapterAPI] [Threats] [Layout.World] : GlobeAPI where
  portico he := ⟨
    (globe he).stock
      ((RenderBaseAPI.rendered he).vocal (Plan.good he).built (Plan.good he).clears)
      rfl rfl (larger he),
    (Layout.World.valid he).safe.jacket.toWears,
    (Layout.World.valid he).safe.jacket.toBeamPer,
    rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.provideGlobeAPI

end

/-! ## Incoming lift -/

namespace Board

variable (B : Board θ)

abbrev line (i : Fin B.count) := (B.deck i).run

namespace Stock

variable {B} (G : B.Stock) {i : Fin B.count} {y : Sp} (hy : y ∈ B.sleeve i .back 12)
include G

lemma good (i) : (B.line i).Good ((B.deck i).tray 12 (B.reserve i)) :=
  (G.works i).good

lemma crystal (hy : y ∈ B.sleeve i .back 12) :
    (B.deck i).Point y (B.fleet.map i y) :=
  (G.works i).point (G.tray hy) rfl

lemma k : (B.deck i).k 0 = B.fleet.k := by
  rw [TailDeck.k, (G.works i).phase_zero]; rfl

include hy

lemma L : (B.deck i).L 0 (B.fleet.map i y) = (B.line i).L 0 y := by
  rw [TailDeck.L, Function.comp_apply, (G.crystal hy).preimage]

lemma rechart : Rechart ((B.deck i).ζ 0) (B.fleet.map i y) y (B.rayD y)
    (B.key.lc (B.fleet.map i y)) ((B.line i).l 0 y) := by
  have h := (G.crystal hy).rechart
  rw [TailDeck.euler_zero] at h
  exact h

omit G hy in
private lemma line_cd : ContDiffAt ℝ 2 ((B.line i).phase 0) y := by
  rw [TailRun.phase_zero]
  exact contDiffAt_pi.mp contDiffAt_id 1

lemma tc : (B.line i).tc 0 y = B.rayD y * B.key.tc (B.fleet.map i y) := by
  have h := (G.rechart hy).tc (line_cd (i := i) (B := B))
  rw [show (B.line i).phase 0 ∘ (B.deck i).ζ 0 = _ from (G.works i).phase_zero] at h
  exact h

lemma rate : (B.line i).rate 0 y = B.key.rate (B.fleet.map i y) := by
  have h := (G.rechart hy).rate (line_cd (i := i) (B := B))
  rw [show (B.line i).phase 0 ∘ (B.deck i).ζ 0 = _ from (G.works i).phase_zero] at h
  exact h

lemma L_lor : Reduced.sC (B.key.base (B.fleet.map i y)) (B.fleet.k (B.fleet.map i y)) *
    (B.line i).L 0 y = 0 := by
  have h := (G.crystal hy).lor_sC.eq
  rw [G.k, G.L hy, TailDeck.u_zero] at h
  exact h

lemma L_tt : ∃ c : ℝ, 0 < c ∧
    ((B.line i).L 0 y)ᵀ * Reduced.tt (B.key.base (B.fleet.map i y)) *
      (B.line i).L 0 y = c • 1 := by
  have h := (G.crystal hy).tt.eq
  refine ⟨_, (G.crystal hy).tt_pos, ?_⟩
  conv_lhs at h => rw [TailDeck.gram, G.L hy, TailDeck.u_zero]
  exact h

variable [RetAPI]

lemma L_eq :
    pd 0 ((B.line i).L 0) y = B.key.rate (B.fleet.map i y) * (B.line i).L 0 y := by
  have h := ((G.good i).L_eq (G.tray hy)).eq
  rw [(G.good i).vel_zero (G.tray hy), G.rate hy] at h
  exact h

lemma L_cd : ContDiffAt ℝ ∞ ((B.line i).L 0) y := by
  have j := ((G.good i).jet_L (.of_forall (G.tray hy))).base
  unfold AllJetAt at j
  exact contDiffAt_infty.mpr fun k => ev_const.mp (j k).cd

end Stock

def circlePair : Fin 2 → ℂ := ![1, Complex.I]

def wickOn (i) (y) := cmul ((B.line i).L 0 y) circlePair

def wick (i : Fin B.count) : Polar.SeamAmp :=
  fun l => B.wickOn i (l.pack (B.fleet.seam i .back))

namespace Stock

private lemma wick_algebra {u : Ten ℝ} {k : Sp} {L : Matrix SymIx (Fin 2) ℝ}
    {c : ℝ} (hc : 0 < c) (lor : Reduced.sC u k * L = 0)
    (tt : Lᵀ * Reduced.tt u * L = c • 1) :
    circular u k (cmul L circlePair) ∧
      0 < intensity u (cmul L circlePair) (cmul L circlePair) := by
  have pair (v) : pairTT u (cmul L circlePair) (cmul L v) =
      2 * (c • (circlePair ⬝ᵥ v)) := by
    rw [pairTT, cmul_dot, ← cmul_mul, ← cmul_mul, tt, cmul_smul,
      _root_.smul_apply, cmul_one, dotProduct_smul]
  have sq : circlePair ⬝ᵥ circlePair = 0 := by
    simp [circlePair, dotProduct, Fin.sum_univ_two]
  have sq' : circlePair ⬝ᵥ star circlePair = 2 := by
    norm_num [circlePair, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨?_, by simp [pair, sq]⟩, ?_⟩
  · rw [lorOK, ← cmul_mul, lor, cmul_zero, _root_.zero_apply]
  · rw [intensity, ← cmul_star, pair, sq']
    simp
    positivity

variable {B} (G : B.Stock) {i : Fin B.count} {y : Sp}

include G

lemma wickOn_spec (hy : y ∈ B.sleeve i .back 12) :
    circular (B.key.base (B.fleet.map i y)) (B.fleet.k (B.fleet.map i y)) (B.wickOn i y) ∧
    0 < intensity (B.key.base (B.fleet.map i y)) (B.wickOn i y) (B.wickOn i y) := by
  obtain ⟨c, hc, tt⟩ := G.L_tt hy
  exact wick_algebra hc (G.L_lor hy) tt

theorem wick_ready [RetAPI] : Polar.SeamReady B.key i (B.wick i) := by
  have c := (B.fleet.cd_size (m := ∞)).continuous
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds
    (show B.fleet.size 0 < 12 by simp [Fleet.size]))] with l hl
  have hy := G.sleeve_seam (i := i) (s := Half.back) (by norm_num) hl
  refine ⟨(cmul_cd (G.L_cd hy) contDiffAt_const).comp l
    ((Label.cd_pack.comp (contDiff_id.prodMk contDiff_const)).contDiffAt), ?_⟩
  have q := G.wickOn_spec hy
  rw [Fleet.map_pack] at q
  exact q

end Stock

end Board

section
open Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Ray.Layout

variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount]

@[instance_reducible] def makeWick : Wick where
  seam e := (board e).wick

class Ignite [Wick] : Prop where
  match_wick (e) : Wick.seam e = (board e).wick

theorem makeIgnite : @Ignite _ _ _ _ _ _ makeWick := by
  let := makeWick
  exact ⟨fun _ => rfl⟩

theorem makeWickAPI [Requested] [Suit] [GlobeAPI] [RetAPI] :
    @WickAPI _ _ _ _ makeWick := by
  let := makeWick
  exact ⟨fun he _ => (GlobeAPI.portico he).wick_ready⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Exterior.makeWick
  Stabilization.Branching.Stab.Laser.Exterior.makeIgnite
  Stabilization.Branching.Stab.Laser.Exterior.makeWickAPI

end

/-! ## Solver coefficients -/

namespace Board
open scoped SmoothBranching.Ultra.Grow

variable {B : Board θ} {i : Fin B.count} {s : Half} {y : Hy Sp}

namespace Globe

variable (G : B.Globe)
include G

lemma rayD_large (hy : Ev (y ∈ B.sleeve i .out 12)) : ¬ B.rayD y ≺ 1 :=
  fun h => Half.noConfusion (G.rayD_side hy h)

lemma rayD_out (hy : Ev (y ∈ B.sleeve i .out 12)) : B.rayD y ≐ 1 :=
  ⟨G.rayD_bound hy, not_not.mp (G.rayD_large hy)⟩

lemma out_bounded (hy : Ev (y ∈ B.sleeve i .out 12)) : ‖y‖ ≲ 1 := by
  obtain ⟨_, _, _, n, _⟩ := G.near_sleeve hy (by norm_num) (G.rayD_large hy)
  exact .of_big (n.tendsto.norm.isBigO_one _)

end Globe

lemma rayD_jet (B : Board θ) (y : Hy Sp) : AllJetAt .base (B.rayD y) B.rayD y := by
  have cd : ContDiffAt ℝ ∞ B.rayD 0 := by
    rw [funext B.rayD_eq]
    exact ((contDiffAt_pi.mp contDiffAt_id 0).mul contDiffAt_const).exp
  have j : AllJetAt .base 1 (fun z => B.rayD (-y + z)) y :=
    AllJetAt.comp_add_left _ (.of_near cd (by simp only [neg_add_cancel]; exact .const _))
  have c : AllJetAt .base (B.rayD y) (fun _ => B.rayD y) y :=
    .const (by ugrow [])
  simpa only [mul_one, funext B.rayD_eq, Pi.add_apply, Pi.neg_apply, ← Real.exp_add, ← add_mul,
    add_neg_cancel_left] using c.mul j

namespace Stock

variable (G : B.Stock)
include G

lemma outer_near (hy : Ev (y ∈ B.sleeve i .out 12)) :
    ∃ p, B.fleet.Pass i .out (Label.unpack p) (p 0) ∧
      B.fleet.map i p ∈ B.outerKey.zone ∧ Near (𝓝 p) y := by
  obtain ⟨p, hp, d, ny, nx⟩ := G.near_sleeve hy (by norm_num) (G.rayD_large hy)
  refine ⟨p, hp, G.nested d (fun e => ?_), ny⟩
  have n := nx.map G.coord_cd.continuous.continuousAt
  rw [e] at n
  exact G.rayD_large hy ((G.rayD_iff_coord hy (.of_forall (B.deploy_zero _ _))).mpr
    (near_zero_iff.mp (by simpa using n.map continuous_norm.continuousAt)))

lemma outer_map_cd {p : Sp} (hp : B.fleet.Pass i .out (Label.unpack p) (p 0))
    (d : B.fleet.map i p ∈ B.outerKey.zone) :
    ContDiffAt ℝ ∞ (B.fleet.map i) p := by
  have h := G.outer.geometry.smoothD.map hp.on d
  rwa [Fleet.place_time, Label.pack_unpack] at h

lemma inv_tc_jet [RetAPI] (hy : Ev (y ∈ B.sleeve i s 12)) :
    AllJetAt .base (B.rayD y) (fun y => (B.key.tc (B.fleet.map i y))⁻¹) y := by
  cases s
  case out =>
    obtain ⟨p, hp, d, n⟩ := G.outer_near hy
    refine AllJetAt.mono (.of_near ?_ n) (Budget.bound_base.mpr (G.rayD_out hy).2)
    exact ((G.outer.tc_cd d hp.on.lanes).comp p (G.outer_map_cd hp d)).inv
      (G.outer.tc_pos d hp.on.lanes).ne'
  case back =>
    have t := hy.mono fun h => G.tray h
    have j := (((G.good i).jet_tc t).inv_one ((G.good i).charge t)).base
    refine (((B.rayD_jet y).mul j).mono (by ugrow [])).congr ?_
    filter_upwards [hy] with _ h
    filter_upwards [G.isOpen_sleeve.eventually_mem h] with z hz
    rw [G.tc hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ (B.rayD_pos z).ne', one_mul]

end Stock

/-! ## Falling fees -/

def payment (B : Board θ) (z : ℂ) (p : ℝ) (t : ℝ) :=
  Real.exp ((p * B.tag.r.κ + rate B.P z) * t)

lemma rayFee_eq (B : Board θ) (z p y) :
    B.rayFee z p y = B.payment z p (y 0) := by
  rw [payment, rayFee, fee, fare, rayD_eq, ← Real.exp_mul, ← Real.exp_add]; ring_nf

variable {z : Hy ℂ} {pin : Bool}

/-- Ordinary lower bound on frequency. -/
def PaidFreq (B : Board θ) (z : ℂ) : Prop :=
  Real.exp (-2 * B.τ.γ * B.P) ≤ ‖z‖

lemma Allowed.diffraction (hz : B.Allowed pin z) : ‖z‖ ≐ 1 := by
  refine ⟨hz.limited, ?_⟩
  have h := Bound.of_le (.of_forall (Real.exp_pos _).le) hz.lower
  ugrow [h, Real.exp_pos (-2 * B.τ.γ * B.P)]

lemma Allowed.freezeFreq (hz : B.Allowed pin z) :
    Ev ((fun z : ℂ => B.Allowed pin z) z) := by
  have h : Ev (pin = false → ‖z‖ = 1) :=
    ev_imp.mpr fun e => hz.unit (ev_const.mp e)
  filter_upwards [hz.lower, h] with _ p q
  exact ⟨fun e => .of_forall (q e), .const _, .of_forall p⟩

namespace Stock
open scoped SmoothBranching.Ultra.UPar

variable (G : B.Stock)
include G

lemma gap :
    0 < B.beamGain * B.tag.r.κ - 2 * B.τ.γ := by
  rw [Take.γ, ← mul_assoc, show B.τ.rates = B.tag.r from rfl, ← sub_mul]
  apply mul_pos _ G.κ_pos
  unfold beamGain
  upar at G.turf.tower

lemma paid_rate {v} (h : B.PaidFreq v) : -2 * B.τ.γ ≤ Exterior.rate B.P v :=
  (le_div_iff₀ G.P_pos).mpr (by simpa using Real.log_le_log (Real.exp_pos _) h)

lemma payment_falls (hz : B.Allowed pin z) (β : Budget) (m : ℝ) :
    Falls β (m * B.tag.r.κ) (B.payment z (m+B.beamGain)) := by
  unfold payment
  refine Falls.of_exp (by ugrow [rate_bound B.P hz.diffraction])
    (lt_add_of_pos_right _ G.gap) ?_
  exact hz.lower.mono fun h => by linarith [G.paid_rate h]

lemma phase_falls (hz : B.Allowed pin z) (β : Budget) :
    Falls β 0 (B.payment z B.beamGain) := by simpa using G.payment_falls hz β 0

lemma wave_falls (hz : B.Allowed pin z) (β : Budget) (i) :
    Falls β (B.line i).μ (B.payment z B.beamRemainder) :=
  G.payment_falls hz β _

lemma payment_atBot {v} (h : B.PaidFreq v) :
    Tendsto (B.payment v B.beamGain) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith [G.paid_rate h, G.gap]))

end Stock

lemma rayFee_shift (p : ℝ) (z : ℂ) (y : Sp) :
    B.rayD y * B.rayFee z (p-1) y = B.rayFee z p y := by
  rw [rayD_eq, rayFee_eq, rayFee_eq, payment, payment, ← Real.exp_add]
  congr 1; ring

lemma rayFee_finite (h : ‖z‖ ≐ 1) (p) (ht : y 0 ≲ 1) :
    B.rayFee z p y ≐ 1 := by
  have a : (p * B.tag.r.κ + rate B.P z) * y 0 ≲ 1 := by ugrow [rate_bound B.P h, ht]
  simp only [rayFee_eq, payment]
  obtain ⟨c, hc⟩ := bound_one_iff.mp a
  constructor
  · exact Bound.trans
      (.of_le (.of_forall (Real.exp_pos _).le)
        (hc.mono fun h => Real.exp_le_exp.mpr (le_trans (le_abs_self _) h))) (.const _)
  · refine Bound.trans ?_ (.of_le (.of_forall (Real.exp_pos (-c)).le)
      (hc.mono fun h => Real.exp_le_exp.mpr (abs_le.mp h).1))
    ugrow [Real.exp_pos (-c)]

lemma Globe.rayFee_out (G : B.Globe) (h : ‖z‖ ≐ 1) (p)
    (hy : Ev (y ∈ B.sleeve i .out 12)) :
    B.rayFee z p y ≐ 1 :=
  rayFee_finite h p (Bound.trans (.of_abs_le (.of_forall (by
    intro; simpa using norm_le_pi_norm y 0))) (G.out_bounded hy))

/-! ## Transport on sleeves -/

abbrev arc (B : Board θ) i s l :=
  {t | Label.pack l t ∈ B.sleeve i s 12}

lemma arc_self {y : Sp} (hy : y ∈ B.sleeve i s 12) :
    y 0 ∈ B.arc i s (Label.unpack y) := by simpa [arc]

lemma arc_label {l : Label} {t} (ht : t ∈ B.arc i s l) : B.fleet.size l < 12 := by
  simpa using ht.1

namespace Globe

variable (G : B.Globe) {l : Label}
include G

lemma open_arc : IsOpen (B.arc i s l) :=
  G.isOpen_sleeve.preimage
    ((Label.cd_pack (m := ∞)).continuous.comp (continuous_const.prodMk continuous_id))

lemma arc_seam (hl : B.fleet.size l < 12) : B.fleet.seam i s ∈ B.arc i s l :=
  G.sleeve_seam (by norm_num) hl

lemma arc_conn : IsPreconnected (B.arc i s l) := by
  apply Set.OrdConnected.isPreconnected
  constructor
  intro t ht r hr u hu
  simp only [arc, sleeve, mem_ofPred_eq, Label.unpack_pack, Label.pack_time, Fleet.map_pack] at ht hr ⊢
  have h := Icc_subset_uIcc hu
  exact ⟨ht.1, G.fleet_core.segment ht.2.1 hr.2.1 h,
    G.fleet_core.through ht.2.1.on hr.2.1.on h ht.2.2.1 hr.2.2.1,
    G.fleet_core.through_exterior ht.2.1.on hr.2.1.on h ht.2.2.2 hr.2.2.2⟩

lemma past_open : PastOpen (B.sleeve i .back 12) where
  isOpen := G.isOpen_sleeve
  past ht h := by
    rw [G.sleeve_back (by norm_num)] at ht ⊢
    exact ⟨ht.1, h.trans_lt ht.2⟩

end Globe

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def march (a : ℝ) (f : Sp → F) (y : Sp) :=
  ∫ t in a..y 0, f ((Label.unpack y).pack t)

lemma march_zero (a : ℝ) (f : Sp → F) (l : Label) : march a f (l.pack a) = 0 := by
  simp [march]

open MeasureTheory in
private lemma march_eq (a) (f : Sp → F) (y) : march a f y =
    (y 0 - a) • ∫ t in Icc (0 : ℝ) 1, f ((Label.unpack y).pack ((y 0 - a)*t+a)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.smul_integral_comp_mul_add (fun t => f ((Label.unpack y).pack t))]
  simp [march]

namespace Globe
open SmoothBranching.Ultra.Extensions

variable (G : B.Globe) {β : Budget}
include G

lemma march_runs {f : Hy (Sp → F)} (hf : Runs β (B.sleeve i .out 12) 1 f) :
    Runs β (B.sleeve i .out 12) 1 (march (B.fleet.seam i .out) f) := by
  intro y hy
  obtain ⟨p, _, _, ny, _⟩ := G.near_sleeve hy (by norm_num) (G.rayD_large hy)
  let a := B.fleet.seam i .out
  let j (v : Sp × ℝ) := (Label.unpack v.1).pack ((v.1 0 - a) * v.2 + a)
  have cd : ContDiff ℝ ∞ j := Label.cd_pack.comp
    ((Label.cd_unpack.comp contDiff_fst).prodMk
      ((((contDiff_pi.mp contDiff_fst) 0).sub contDiff_const).mul contDiff_snd |>.add contDiff_const))
  have k : AllJetAt β 1 (fun z : Sp => z 0 - a) y := .of_near
    ((contDiffAt_pi.mp contDiffAt_id 0).sub contDiffAt_const) ny
  change AllJetAt β 1 (fun y => march a f y) y
  simp only [march_eq]
  refine (k.smul (.setIntegral_compact (K := Icc (0 : ℝ) 1)
    (f := fun y t => f (j (y, t))) (A := 1)
    (ev_const.mpr isCompact_Icc) ?_)).mono ?_
  · intro t ht
    obtain ⟨q, _, nt⟩ := isCompact_Icc.exists_near ht
    refine (AllJetAt.of_near cd.contDiffAt (ny.prodMk nt)).comp_left (hf _ ?_)
    filter_upwards [hy, ht] with _ hy ht
    apply G.sleeve_between (by norm_num) hy
    change (y 0 - a) * t + a ∈ uIcc (y 0) a
    rcases ht with ⟨ht, ht'⟩
    rcases le_total (y 0) a with l|l
    · rw [uIcc_of_le l]; constructor <;> nlinarith
    · rw [uIcc_of_ge l]; constructor <;> nlinarith
  · change _ ≲[β] 1; ugrow []

lemma march_eqn [CompleteSpace F] {l : Label} {f : Sp → F}
    (hf : ContinuousOn f (B.sleeve i .out 12))
    {t} (ht : t ∈ B.arc i .out l) :
    HasDerivAt (fun t => march (B.fleet.seam i .out) f (l.pack t)) (f (l.pack t)) t := by
  have hs := G.arc_conn.ordConnected.uIcc_subset (G.arc_seam (arc_label ht)) ht
  have c : ContinuousOn (fun t => f (l.pack t)) (B.arc i .out l) :=
    hf.comp ((Label.cd_pack (m := ∞)).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn (fun _ => id)
  have n := G.open_arc.mem_nhds ht
  simp only [march, Label.unpack_pack, Label.pack_time]
  exact intervalIntegral.integral_hasDerivAt_right (c.mono hs).intervalIntegrable
    (c.stronglyMeasurableAtFilter G.open_arc t ht) (c.continuousAt n)

end Globe
end

def rop (B : Board θ) (i : Fin B.count) (l : Label) (t : ℝ) :=
  B.key.rate (B.fleet.place i l t)

def reelF (B : Board θ) (i) (y : Sp) :=
  Micro.ampAlong (B.rop i (Label.unpack y)) (B.fleet.seam i .out) (y 0)

def reelB (B : Board θ) (i) (y : Sp) :=
  Micro.ampAlong (B.rop i (Label.unpack y)) (y 0) (B.fleet.seam i .out)

namespace Globe

variable (G : B.Globe) {l : Label} {t : ℝ}
include G

lemma rop_cont : ContinuousOn (B.rop i l) (B.arc i s l) := by
  intro t ht
  have h := (G.core.rate_cd ht.2.2.1 ht.2.1.on.lanes).comp (l.pack t) (G.map_cd ht)
  have h' := h.continuousAt.comp
    ((Label.cd_pack (m := ∞)).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
  simp only [Function.comp_def, Fleet.map_pack] at h'
  exact h'.continuousWithinAt

lemma reel_deriv (ht : t ∈ B.arc i .out l) :
    HasDerivAt (fun u => B.reelF i (l.pack u))
      (B.rop i l t * B.reelF i (l.pack t)) t := by
  simp only [reelF, Label.unpack_pack, Label.pack_time]
  exact (Micro.ampAlong_hasDerivWithinAt G.arc_conn G.rop_cont
    (G.arc_seam (arc_label ht)) ht).hasDerivAt (G.open_arc.mem_nhds ht)

lemma reel_mul (ht : t ∈ B.arc i .out l) :
    B.reelF i (l.pack t) * B.reelB i (l.pack t) = 1 := by
  simp only [reelF, reelB, Label.unpack_pack, Label.pack_time]
  rw [Micro.ampAlong_cocycle G.arc_conn G.rop_cont ht (G.arc_seam (arc_label ht)) ht,
    Micro.ampAlong_self]

end Globe

namespace Stock

variable (G : B.Stock)
include G

lemma rop_cd {p : Sp} (hp : B.fleet.Pass i .out (Label.unpack p) (p 0))
    (d : B.fleet.map i p ∈ B.outerKey.zone)
    (u : ℝ) (hu : u ∈ uIcc (p 0) (B.fleet.seam i .out)) :
    ContDiffAt ℝ ∞ (Function.uncurry fun (y : Sp) => B.rop i (Label.unpack y)) (p, u) := by
  have k : B.fleet.Core B.outerKey.zone := G.outer.geometry
  have s := k.seam_pass i .out hp.small
  have pass : B.fleet.Pass i .out (Label.unpack ((Label.unpack p).pack u))
      ((Label.unpack p).pack u 0) := by simpa using k.segment hp s hu
  have d' : B.fleet.map i ((Label.unpack p).pack u) ∈ B.outerKey.zone := by
    rw [Fleet.map_pack]
    apply k.through hp.on s.on hu d
    exact k.diamond i (B.fleet.diamond_mono i k.eight (k.seam_diamond i .out hp.small))
  have h := ((G.outer.rate_cd d' pass.on.lanes).comp _ (G.outer_map_cd pass d')).comp
    (p, u) ((Label.cd_pack.comp
      ((Label.cd_unpack.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt)
  simp only [Function.comp_def, Fleet.map_pack] at h
  exact h

lemma reelF_runs {β} : Runs β (B.sleeve i .out 12) 1 (B.reelF i) := by
  intro y hy
  obtain ⟨p, hp, d, n⟩ := G.outer_near hy
  exact .of_near (Micro.contDiffAt_ampAlong (by decide) (by decide) contDiffAt_const
    (contDiffAt_pi.mp contDiffAt_id 0)
    (fun u hu => G.rop_cd hp d u (by rwa [uIcc_comm]))) n

lemma reelB_runs {β} : Runs β (B.sleeve i .out 12) 1 (B.reelB i) := by
  intro y hy
  obtain ⟨p, hp, d, n⟩ := G.outer_near hy
  exact .of_near (Micro.contDiffAt_ampAlong (by decide) (by decide)
    (contDiffAt_pi.mp contDiffAt_id 0) contDiffAt_const (G.rop_cd hp d)) n

end Stock

abbrev trayLabels (B : Board θ) := {l | B.fleet.size l < 12}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : Budget}

abbrev Rail (B : Board θ) (β : Budget) (z : Hy ℂ) (p : ℝ) i s (f : Hy (Sp → F)) :=
  Runs β (B.sleeve i s 12) (B.rayFee z p) f

def descale (B : Board θ) (i : Fin B.count) (f : Sp → F) : Sp → F :=
  fun y => (B.key.tc (B.fleet.map i y))⁻¹ • f y

lemma Stock.descale_rail [RetAPI] (G : B.Stock)
    {p : ℝ} {f : Hy (Sp → F)} (h : B.Rail β z (p - 1) i s f) :
    B.Rail β z p i s (B.descale i f) :=
  fun y hy => ((G.inv_tc_jet hy).mono_budget β.base_le |>.smul (h y hy)).mono
    (.of_ev_eq (.of_forall (rayFee_shift ..)))

lemma Globe.rail_out (G : B.Globe) (hz : B.Allowed pin z) {p : ℝ} {f : Hy (Sp → F)} :
    B.Rail β z p i .out f ↔ Runs β (B.sleeve i .out 12) 1 f := by
  refine forall_congr' fun y => forall_congr' fun hy => ?_
  have c := G.rayFee_out hz.diffraction p hy
  exact ⟨fun h => h.mono (by change _ ≲[β] 1; ugrow [c]),
    fun h => h.mono (by change 1 ≲[β] _; ugrow [c])⟩

lemma Runs.continuousOn {f : Hy (Sp → F)} {U w} (h : Runs β U w f) : Ev (ContinuousOn f U) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    (h x hx).oneDiff.mono fun h => h.continuousAt.continuousWithinAt

end

def prismPrim (B : Board θ) (i : Fin B.count) (s : Half) (f : PhaseFn) : PhaseFn :=
  match s with
  | .back => rayPrim f
  | .out => march (B.fleet.seam i .out) f

variable {β : Budget}

theorem Stock.prismPrim_spec [RetAPI] (G : B.Stock) (hz : B.Allowed pin z)
    {f : Hy PhaseFn} (h : B.Rail β z B.beamGain i s f) :
    B.Rail β z B.beamGain i s (B.prismPrim i s f) ∧
      Ev (∀ l, ∀ t ∈ B.arc i s l,
        HasDerivAt (fun t => B.prismPrim i s f (l.pack t)) (f (l.pack t)) t) := by
  cases s
  case back =>
    simp only [Rail, Runs, rayFee_eq, prismPrim] at h ⊢
    have sp := fun y hy => rayPrim.spec (z := y) (.of_forall G.past_open) (G.phase_falls hz β) h hy
    refine ⟨fun y hy => (sp y hy).1,
      ev_forall.mpr fun l => ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_⟩
    have k := sp (l.pack t) ht
    filter_upwards [k.1.oneDiff, k.2] with _ d e
    rw [← e]; exact hasDerivAt_tx_left d
  case out =>
    exact ⟨(G.rail_out hz).mpr (G.march_runs ((G.rail_out hz).mp h)),
      h.continuousOn.mono fun c l t ht => G.march_eqn c ht⟩

def brushInk (B : Board θ) i (f : MeanFn) (y) :=
  B.reelB i y *ᵥ f y

def brush (B : Board θ) (i : Fin B.count) (s : Half) (f : MeanFn)
    (g : Label → Ten ℝ) : MeanFn :=
  match s with
  | .back => (B.line i).ret f
  | .out => fun y => B.reelF i y *ᵥ (g (Label.unpack y) +
      march (B.fleet.seam i .out) (B.brushInk i f) y)

lemma brush_seam (B : Board θ) (i f g l) :
    B.brush i .out f g (l.pack (B.fleet.seam i .out)) = g l := by
  simp only [brush, march_zero, reelF, Label.pack_time, Label.unpack_pack,
    Micro.ampAlong_self, Matrix.one_mulVec, add_zero]

namespace Globe
open SmoothBranching.Micro.Extensions

variable (G : B.Globe)
include G

lemma brush_out_eqn {f} (hc : ContinuousOn (B.brushInk i f) (B.sleeve i .out 12))
    (g) {l : Label} {t} (ht : t ∈ B.arc i .out l) :
    HasDerivAt (fun t => B.brush i .out f g (l.pack t))
      (B.rop i l t *ᵥ B.brush i .out f g (l.pack t) + f (l.pack t)) t := by
  simp only [brush, Label.unpack_pack, Matrix.mulVec_mulVec]
  have d := (G.reel_deriv ht).cmat_vec ((G.march_eqn hc ht).const_add (g l))
  have e : B.reelF i (l.pack t) *ᵥ B.brushInk i f (l.pack t) = f (l.pack t) := by
    rw [brushInk, Matrix.mulVec_mulVec, G.reel_mul ht, Matrix.one_mulVec]
  rwa [e] at d

lemma brush_zero {l : Label} {f} {g}
    (he : ∀ t ∈ B.arc i s l, f (l.pack t) = 0) (hg : g l = 0)
    {t} (ht : t ∈ B.arc i s l) :
    B.brush i s f g (l.pack t) = 0 := by
  cases s with
  | out =>
    simp only [brush, march, Label.pack_time, Label.unpack_pack, hg, zero_add]
    rw [intervalIntegral.integral_congr (g := fun _ => 0),
      intervalIntegral.integral_zero, Matrix.mulVec_zero]
    intro u hu
    change B.brushInk i f (l.pack u) = 0
    rw [brushInk, he, Matrix.mulVec_zero]
    exact G.arc_conn.ordConnected.uIcc_subset (G.arc_seam (arc_label ht)) ht hu
  | back =>
    rw [brush, TailRun.ret]
    apply rayRet_zero
    intro u hu
    simp only [Label.pack, sp_tx]
    apply he
    exact G.past_open.past ht hu

end Globe

theorem Stock.brush_spec [RetAPI] (G : B.Stock) (hz : B.Allowed pin z)
    {f : Hy MeanFn} {g : Hy (Label → Ten ℝ)} (h : B.Rail β z B.beamRemainder i s f)
    (hg : Runs β B.trayLabels 1 g) :
    B.Rail β z B.beamRemainder i s (B.brush i s f g) ∧
      Ev (∀ l, ∀ t ∈ B.arc i s l,
        HasDerivAt (fun t => B.brush i s f g (l.pack t))
          (B.rop i l t *ᵥ B.brush i s f g (l.pack t) + f (l.pack t)) t) := by
  cases s
  case back =>
    simp only [Rail, Runs, rayFee_eq, brush] at h ⊢
    have sp := fun y hy => (G.good i).ret_sub (z := y) (.of_forall G.past_open)
      (ev_const.mpr G.tray) (G.wave_falls hz β i) h hy
    refine ⟨fun y hy => (sp y hy).1,
      ev_forall.mpr fun l => ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_⟩
    have k := sp (l.pack t) ht
    filter_upwards [k.1.oneDiff, k.2, ht] with _ d e ht
    rw [G.rate ht, Fleet.map_pack] at e
    rw [rop, ← e]; exact hasDerivAt_tx_left d
  case out =>
    have f' := (G.rail_out hz).mp h
    have m : Runs β (B.sleeve i .out 12) 1 (B.brushInk i f) :=
      fun y hy => ((G.reelB_runs y hy).bilinear mulVecB (f' y hy)).mono
        (by simp only [Pi.one_apply, mul_one]; exact .refl _)
    refine ⟨(G.rail_out hz).mpr ?_,
      m.continuousOn.mono fun c l t ht => G.brush_out_eqn c g ht⟩
    intro y hy
    obtain ⟨_, _, _, n⟩ := G.outer_near hy
    have l := (AllJetAt.of_near Label.cd_unpack.contDiffAt n).comp_left
      (hg _ (hy.mono fun hy => hy.1))
    exact ((G.reelF_runs y hy).bilinear mulVecB (l.add (G.march_runs m y hy))).mono
      (by simp only [Pi.one_apply, mul_one]; exact .refl _)

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
