module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Basic
public import OAI.Analysis.AsymptoticField.Flow.Param
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Solve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Flow.Quantitative

/-!
# Passive room in the dip: controlled feedback (Paper III RX.e)

Using the momentum solver, we can also solve for purely passive
trajectories through a ball. This lets us implement a listener
for quieting. We conclude with exact reset on this passive
room through each dip leg.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Flow Hyperfinite
open SeparatedParameters Signature
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Sloop
open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open VorticityClearance NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

-- Keep the fixed setting (including play, scale and yard laws)
-- for groups of helpers, even if some don't need it all.

/-!
## The play carrying a quiet room

Geometry for either a single test pulse or an actual step of the
excursion, including its many quiet pulses.

We will solve for small corrections in the play's own coordinates.
Here:

* how through-play discs stay small;
* separation from the B-room sources;
* the variation-of-constants identity.
-/

section

open Quiet (U)
open Metric Filter Topology

variable [p : Params]
wvariable Interlude LaunchLabels.Address

/-- The passive room *as a set of possible inputs to a pulse or leg*. -/
abbrev lee := Quiet.shelter reel.core

/-- One of the special plays at the dock. -/
structure Skiff (v : Voyage) (P : Play) (L : ℝ) : Prop extends Afloat v where
  depth : v.R = splitDepth
  width : v.Z = exitRate
  seats : neckL ≤ L
  play : P.Good encoreW 1 neckT L univ
  cmd : v.c = P.cmd
  start : P.f v.leg.a = id
  dock (t x) : v.S (t, x) = P.f t (reel.dock x)

/-- Pull a vector back to the play coordinates. -/
def inset (P : Play) (t : 𝓡) (x u : AsymptoticVector3) :=
  dirDerivWithin univ u (P.b t) (P.f t x)

namespace Skiff

variable {v : Voyage} {P : Play} {L : ℝ} (s : Skiff v P L)
include s

variable {x : AsymptoticVector3}

lemma pos : 0 < L := s.play.space_pos

lemma high : L ≤ 1 := s.play.space_le

lemma low : L ^ 2 ≤ 1 :=
  pow_le_one₀ s.pos.le s.high

lemma regCmd : Regular v.c := s.cmd.symm ▸ s.play.regular_cmd

lemma tame :
    Tame (univ ×ˢ Quiet.U) (closedBall 0 neckT ×ˢ closedBall 0 L)
      (Function.uncurry P.f) 1 where
  reg := s.play.regular_f.mono (subset_univ _)
  jet hx := s.play.control_f.jet _ hx.2

lemma back :
    Tame (univ ×ˢ Quiet.U) (closedBall 0 (neckT * L) ×ˢ closedBall 0 L)
      (Function.uncurry P.b) 1 where
  reg := s.play.regular_b.mono (subset_univ _)
  jet hx := s.play.control_b.jet _ hx.2

lemma unit (t) (hx : x ∈ Quiet.U) : P.f t x ∈ Quiet.U :=
  s.tame.bound (x := (t, x)) ⟨trivial, hx⟩

lemma back_tame (t) : Tame U (closedBall 0 L) (P.b t) 1 :=
  s.back.right
    ⟨mem_closedBall_self (mul_nonneg (Real.exp_pos _).le s.pos.le), mem_closedBall_self s.pos.le⟩
    (mem_univ t)

lemma inset_bound (t) (hx : x ∈ Quiet.U) (u) : ‖inset P t x u‖ ≤ ‖u‖ * (1 / L) :=
  (((s.back_tame t).jet (s.unit t hx)).dirDerivWithin_ball s.pos u).norm

lemma ni : NearlyInternalOn
    (fun z : (𝓡 × AsymptoticVector3) × AsymptoticVector3 => inset P z.1.1 z.1.2 z.2)
    ((univ ×ˢ Quiet.U) ×ˢ univ) := by
  have b := (RegOn.toNIDiff s.back.reg Quiet.spotUnit.isOpen).ni_deriv
  simp only [inset, dirDerivWithin, fderivWithin_univ]
  exact b.comp (((NearlyInternalOn.id.fst.fst).prod
    (s.tame.reg.ni.comp NearlyInternalOn.id.fst (fun _ m => m.1))).prod NearlyInternalOn.id.snd)
    (fun _ m => ⟨⟨m.1.1, s.unit _ m.1.2⟩, trivial⟩)

/-- Variation of constants. -/
lemma sails {g : 𝓡 → AsymptoticVector3} {t u} (hx : g t ∈ Quiet.U)
    (h : HasDerivAt g (inset P t (g t) u) t) :
    HasDerivAt (fun a => P.f a (g a)) (VJet.ceval (v.c t) (P.f t (g t)) + u) t := by
  have hf := (s.tame.jet (x := (t, g t)) ⟨trivial, hx⟩).reg
  have hz := s.play.atAll t
  have hf' : RegularAt (P.f t) (P.b t (P.f t (g t))) := by
    rw [hz.left]; exact hf.comp ((RegularAt.const t).prod .id)
  have hb := ((s.back_tame t).jet (s.unit t hx)).reg
  have space := hf'.cdr.dirDerivWithin_after hb.cdr u
  rw [show (fun y => P.f t (P.b t y)) = (fun y => y) from funext hz.right, dirDerivWithin_id_univ,
    hz.left] at space
  refine HasRegularDerivAlongAt.comp_hasDerivAt (p := fun t => (t, g t))
    ⟨hf, ?_⟩ ((hasDerivAt_id' t).prodMk h)
  rw [s.cmd, hf.dirDerivWithin_pair]
  exact congrArg₂ (· + ·)
    (dirDerivWithin_of_hasDerivAt (hz.ode (le_trans hx s.play.workspace))) space.symm

variable [HarmonicTransfer.FarApart] {t d : 𝓡}

lemma timeCost (hd : ‖d‖ ≤ spanT) : ‖d‖ ≤ neckT * L :=
  hd.trans (by trop [s.seats])

lemma through (hx : x ∈ Quiet.U) {y} (hy : WDisc x (L ^ 2) y) (hd : ‖d‖ ≤ spanT) :
    WDisc (P.f t x) L (fun z => P.f (t + z * d) (y z)) :=
  (s.play.atAll t).on_f hx s.pos s.high (.affine _ (s.timeCost hd))
    (hy.mono (by rw [sq]))

lemma behind (hx : x ∈ Quiet.U) {y} (hy : WDisc x L y) (hd : ‖d‖ ≤ spanT) :
    WDisc (P.b t x) 1 (fun z => P.b (t + z * d) (y z)) :=
  (s.play.atAll t).on_b hx zero_lt_one le_rfl
    (.affine _ (by rw [mul_one]; exact s.timeCost hd))
    (hy.mono (by rw [mul_one]))

lemma inset_disc (hx : x ∈ Quiet.U) {y} (hy : WDisc x (L ^ 2) y) (hd : ‖d‖ ≤ spanT)
    {u} (hu : Disc u) :
    Disc (fun z => inset P (t + z * d) (y z) (u z)) := by
  let g z := P.f (t + z * d) (y z)
  let f z a := P.b (t + z * d) (g z + a)
  have h := s.through (t := t) hx hy hd
  have a := s.unit t hx
  have d₀ : Disc (fun z => dirDerivWithin univ (u z) (f z) 0) := by
    refine Disc.cds_disc_dirs Quiet.spotUnit.isOpen (f := f) ?_ ?_
      (vs := [u]) (by simpa) (x := 0) (norm_zero.trans_le zero_le_one)
    · intro b hb
      exact (s.behind ((IsUltrametricDist.norm_add_le_max ..).trans (max_le a hb))
        (h.add (.const b s.pos.le)) hd).disc
    · intro z hz
      have q := Quiet.spotUnit.near a ((h.lt s.pos hz).trans_le s.high)
      exact (s.back_tame _).reg.comp ((RegularOn.const _).add .id)
        (fun _ hb => (IsUltrametricDist.norm_add_le_max ..).trans (max_le q hb))
  refine d₀.congr fun z _ => ?_
  simp only [f, g, inset, dirDerivWithin_univ, fderiv_comp_add_left, add_zero]

omit [FarApart] in
lemma lip (t) (hx : x ∈ Quiet.U) {y} (hy : ‖y - x‖ < L) :
    ‖P.f t y - P.f t x‖ ≤ ‖y - x‖ / L := by
  rw [← mul_one (‖_‖ / _)]
  exact WDisc.norm_sub_of_line (fun _ hv =>
    (s.play.atAll t).on_f hx zero_lt_one le_rfl
      (.const t (by rw [mul_one]; exact (Real.exp_pos _).le)) (.line x (by simpa))) hy

omit [FarApart] in
lemma nearby (hx : x ∈ Quiet.U) {y} (hy : ‖P.f t y - P.f t x‖ < L) : ‖y - x‖ < 1 := by
  have a := s.play.atAll t
  have h : ‖P.b t (P.f t y) - P.b t (P.f t x)‖ ≤ ‖P.f t y - P.f t x‖ / L * 1 :=
    WDisc.norm_sub_of_line (fun _ hv =>
      a.on_b (s.unit t hx) zero_lt_one le_rfl
        (.const t (by rw [mul_one]; exact mul_nonneg (Real.exp_pos _).le s.pos.le))
        (.line _ (by simpa))) hy
  rw [a.left, a.left, mul_one] at h
  exact h.trans_lt ((div_lt_one s.pos).mpr hy)

end Skiff

wvariable Recorded

abbrev cabin : Quiet.Room where
  W := encoreW
  ε := 1
  T := neckT
  R := reel.core
  low := le_trans (by norm_num) Recorded.core_ge
  high := Recorded.core_norm.le

lemma lee_spot : Quiet.Spot lee := cabin.spot

lemma lee_region {r} (hr : 0 < r) (h : r ≤ 1) :
    DiscRegion 𝓡 lee (closedBall 0 r) :=
  ⟨closedBall_mem_nhds _ hr,
    fun _ _ hx hd => lee_spot.region.add_smul hx ((mem_closedBall_zero_iff.mp hd).trans h)⟩

variable {j : ℕ}

lemma seaStart (hj : j < reel.m) : (reel.play j).f (reel.cut j) = id :=
  (Recorded.before hj (subset_thicken (Real.exp_pos _) self_mem_Iic)).f

lemma skiffDive (hj : j < reel.m) (d : j ∈ reel.dipSteps) (h : Afloat (atSea j)) :
    Skiff (atSea j) (reel.play j) neckL where
  toAfloat := h
  depth := ite_eq_left ⟨d.1, d.2.le⟩
  width := rfl
  seats := le_rfl
  play := Recorded.play hj
  cmd := rfl
  start := seaStart hj
  dock t x := congrArg ((reel.play j).f t) (congrFun (Recorded.dock ⟨d.1, d.2.le⟩) x)

wvariable HarmonicTransfer.FarApart LaunchLabels.AddressOK ReferenceMotion.Plate.OnScreen

lemma dock_far {y} (hy : y ∈ sparkCore) : 4 * reel.core < clen (reel.dock y) :=
  lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by norm_num) cabin.pos.le)
    (Recorded.right ⟨work_disk (spark_work hy), spark_lanes hy⟩)

lemma dock_out {y} (hy : y ∈ sparkCore) : reel.dock y ∉ lee := by
  intro h
  exact (dock_far hy).not_ge ((cabin.small h).le.trans
    (mul_le_mul_of_nonneg_right (by norm_num) cabin.pos.le))

namespace Skiff

variable {v : Voyage} {P : Play} {L : ℝ} (s : Skiff v P L)
include s

variable {x y : AsymptoticVector3} {t d : 𝓡}

/-- Active/passive separation in current physical space, before the slip. -/
lemma away (hx : x ∈ lee) (hy : y ∈ sparkCore) :
    L ≤ ‖P.f t x - v.S (t, y)‖ := by
  rw [s.dock, norm_sub_rev]
  exact le_of_not_gt fun h =>
    dock_out hy (lee_spot.near hx (s.nearby (lee_spot.sub hx) h))

/-- Queries from the passive room can follow the play through discs:
their separation from sources won't grow. -/
lemma range (hx : x ∈ lee) {f} (hf : WDisc x (L ^ 2) f) (hd : ‖d‖ ≤ spanT)
    {z} (hz : ‖z‖ < 1) (hy : y ∈ sparkCore) :
    ‖P.f (t + z * d) (f z) - v.S (t + z * d, y)‖ ≤ ‖P.f t x - v.S (t, y)‖ := by
  have q := (s.pane.at' s.time.start).size (work_disk (spark_work hy))
  change ‖v.S _‖ ≤ 1 at q
  rw [s.dock, s.start, id_eq] at q
  have hi := s.away (t := t) hx hy
  rw [s.dock] at hi
  rw [s.dock, s.dock]
  have a := (s.through (t := t) (lee_spot.sub hx) hf hd).lt s.pos hz
  have b := (s.through (t := t) q (.const _ (sq_nonneg _)) hd).lt s.pos hz
  exact um_trans' (um_trans (a.le.trans hi) le_rfl) (b.le.trans hi)

omit [FarApart] [LaunchLabels.AddressOK] [JoinedLayer.Page] [Material.Farm]
  [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen] in
lemma region : DiscRegion 𝓡 lee (closedBall 0 (L ^ 2)) :=
  lee_region (pow_pos s.pos _) s.low

end Skiff

end

/-!
## Crossing an interval: incompressible flow tools

Both in the passive-room argument and in assembling the full path,
we want agreement with any other trajectory starting at one of our points.
Rather than doing explicit smallness a second time, we use qualitative
flow uniqueness from stability. As soon as one has solutions on an open
set, volume propagates, thus stability and uniqueness.
-/

section

open Filter

/-- Incompressible background vector field. -/
structure Weather (J : Set 𝓡) (V : Air) : Prop where
  reg : RegularOn (Function.uncurry V) (J ×ˢ univ)
  div : ∀ t ∈ J, ∀ y, cdiv univ (V t) y = 0

structure Crosses (J : Set 𝓡) (V : Air) (Ω : Set AsymptoticVector3) (Y : Path) : Prop where
  weather : Weather J V
  dates : IsOpen J
  ord : J.OrdConnected
  room : IsOpen Ω
  reg : RegularOn Y (J ×ˢ Ω)
  ode {t x} : t ∈ J → x ∈ Ω → HasDerivAt (fun s => Y (s, x)) (V t (Y (t, x))) t

variable {J : Set 𝓡} {V : Air} {Ω : Set AsymptoticVector3} {Y : Path}

namespace Weather

lemma slice (h : Weather J V) {t} (ht : t ∈ J) (x) : RegularAt (V t) x :=
  (h.reg.comp ((RegularOn.const t).prod .id) (fun _ hx => ⟨ht, hx⟩)).regAt univ_mem

lemma add {W} (h : Weather J V) (g : Weather J W) :
    Weather J (fun t x => V t x + W t x) where
  reg := h.reg.add g.reg
  div t ht x := by
    rw [(h.slice ht x).cdiv_add (g.slice ht x), h.div t ht, g.div t ht, add_zero]

lemma smul (h : Weather J V) (a : 𝓡) : Weather J (fun t x => a • V t x) where
  reg := (RegularOn.const a).smul h.reg
  div t ht x := by
    rw [cdiv]
    simp only [(h.slice ht x).cdr.dirDerivWithin_const_smul, Pi.smul_apply, ← Finset.smul_sum]
    change a • cdiv univ (V t) x = _
    rw [h.div t ht, smul_zero]

-- Abstract `ceval` to keep type checking light in the composition lemma.
private lemma field {c : 𝓡 → Col (VJet 2)} (h : RegularOn c J)
    {F : Col (VJet 2) → AsymptoticVector3 → AsymptoticVector3} (hf : Regular (Function.uncurry F))
    (hd : ∀ a x, cdiv univ (F a) x = 0) :
    Weather J (fun t => F (c t)) where
  reg :=
    have rh : RegularOn (fun p : 𝓡 × AsymptoticVector3 => (c p.1, p.2)) (J ×ˢ univ) :=
      (h.comp RegularOn.id.fst (fun _ m => m.1)).prod RegularOn.id.snd
    hf.comp rh (mapsTo_univ ..)
  div t _ x := hd (c t) x

lemma cmd [HarmCol] {c : 𝓡 → Col (VJet 2)} (h : RegularOn c J) :
    Weather J (fun t => VJet.ceval (c t)) :=
  field h (VJet.regular_ceval 2) VJet.cdiv_ceval

end Weather

/-- Slice certificate. -/
structure Bare (Ω : Set AsymptoticVector3) (y : AsymptoticVector3 → AsymptoticVector3) : Prop where
  inj : InjOn y Ω
  vol {x} : x ∈ Ω → (jacobianWithin univ y x).det = 1

lemma Bare.id : Bare Ω id :=
    ⟨Function.injective_id.injOn, fun _ => by rw [jacobianWithin_id, Matrix.det_one]⟩

lemma Bare.congr {f g} (h : Bare Ω f) (he : EqOn f g Ω) (o : IsOpen Ω) :
    Bare Ω g where
  inj _ hx _ hy e := h.inj hx hy (by rw [he hx, he hy, e])
  vol hx := by
    rw [jacobianWithin_congr (he.symm.eventuallyEq_of_mem (o.mem_nhds hx))]
    exact h.vol hx

/-- Propagating a volume-preserving embedding on a crossing. -/
structure Crossing (J : Set 𝓡) (V : Air) (Ω : Set AsymptoticVector3) (Y : Path) : Prop
    extends Crosses J V Ω Y where
  start : ∃ t ∈ J, Bare Ω (slice Y t)

private lemma Crosses.chart (h : Crosses J V Ω Y) :
    CFlowChart V (Function.curry Y) J Ω :=
  RegOn.chart h.weather.reg h.reg h.room (fun _ hx _ ht => (h.ode ht hx).hasDerivWithinAt)

lemma Crosses.traj (h : Crosses J V Ω Y) {x} (hx : x ∈ Ω) :
    CTraj V (fun t => Y (t, x)) J :=
  h.chart.traj hx

namespace Crossing
variable (h : Crossing J V Ω Y)
include h

lemma vol {t x} (ht : t ∈ J) (hx : x ∈ Ω) : (jacobianWithin univ (slice Y t) x).det = 1 := by
  obtain ⟨_, ha, start⟩ := h.start
  exact (h.chart.det_eq h.ord hx (fun _ hs => h.weather.div _ hs _) ha ht).trans (start.vol hx)

/-- Agreement with another trajectory if they meet. -/
lemma agree
    {x} (hx : x ∈ Ω) {I : Set 𝓡} (hi : I.OrdConnected) (s : I ⊆ J)
    {g} (hg : CTraj V g I) {a} (ha : a ∈ I) (he : g a = Y (a, x)) :
    EqOn g (fun t => Y (t, x)) I := by
  intro b hb
  have u := hi.uIcc_subset ha hb
  have j := u.trans s
  have vw := h.weather.reg.mono (prod_mono j Subset.rfl)
  obtain ⟨hs, ep⟩ := StableFlow.of_chart vw (y := Function.curry Y)
    h.room (h.reg.mono (prod_mono j Subset.rfl))
    (fun _ hy _ ht => (h.ode (j ht) hy).hasDerivWithinAt) hx
    (fun _ ht => bijective_fderiv_of_det ((h.vol (j ht) hx).trans_ne one_ne_zero))
  exact ((hs.good vw).eq (hg.mono u) he right_mem_uIcc).trans ep

lemma bare {t} (ht : t ∈ J) : Bare Ω (slice Y t) where
  vol := h.vol ht
  inj _ hx _ hy he := by
    obtain ⟨_, ha, start⟩ := h.start
    exact start.inj hx hy (h.agree hy h.ord Subset.rfl (h.traj hx) ht he ha)

lemma move (oj : OpenRep J) (od : OpenRep Ω) : MovingDomain.Move (J ×ˢ Ω) Y where
  op := oj.prod od
  reg := h.reg
  inj _ _ hx _ hy := (h.bare hx.1).inj hx.2 hy.2
  det _ m := (h.vol m.1 m.2).trans_ne one_ne_zero
  vol _ m := h.vol m.1 m.2

end Crossing
end

/-!
## Feedback solve on the passive ball

Paper III RX.e. For the play in a dip leg (or a hypothetical pulse),
we solve a *second* feedback ODE beside the one for the active labels
(already purchased via the momentum solver). It's entirely passive: no effect back onto
that first ODE. We solve here for **all** inputs in a room, to benefit
from the quiet compiler.

Again the iteration is around the *pure* play.
-/

section

open Metric

variable [p : Params]
  {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
  {b : Banner I J} {v : Voyage} {o : Order I}

wvariable Recorded HarmonicTransfer.FarApart LaunchLabels.AddressOK ReferenceMotion.Plate.OnScreen
wvariable GridOK YardLaws Optics
variable [NearlyInternal.ColKernelTheory]

omit [LaunchDepth.Cabinet] [Interlude] [Recorded] in
lemma Ready.weatherD (h : Ready b v o) (σ : Yaw I) :
    Weather v.leg.J (deviation v o σ) :=
  have g : Weather v.leg.J (fun t => wind v o t σ) :=
    ⟨h.wind_reg σ, fun _ ht x => congrFun (((h.load ht).field σ).div) x⟩
  g.smul o.a

omit [LaunchDepth.Cabinet] [Interlude] [Recorded] in
lemma Ready.weather [HarmCol] (h : Ready b v o) (c : RegularOn v.c v.leg.J) (σ : Yaw I) :
    Weather v.leg.J (current v o σ) :=
  (Weather.cmd c).add (h.weatherD σ)

/-- Feedback in play coordinates. We can use any pitch sample (`σ`) here
by watcher invariance (used for `ode`); choose pitch zero. -/
def tap (v : Voyage) (P : Play) (o : Order I) : Path :=
  fun q => inset P q.1 q.2 (deviation v o 0 q.1 (P.f q.1 q.2))

def rudder (v : Voyage) (P : Play) (o : Order I) : Drive AsymptoticVector3 :=
  fun t r x => tap v P o (t, x + r x)

/-- Drift in play coordinates. -/
def drift (v : Voyage) (P : Play) (o : Order I) : Path :=
  (rudder v P o).solve v.leg 0

/-- The passive ball trajectory. -/
def floatBall (v : Voyage) (P : Play) (o : Order I) : Path :=
  fun q => P.f q.1 (q.2 + drift v P o q)

namespace Cabin

abbrev amp := margin / splitDepth ^ 2

abbrev Wallet (L : ℝ) (r : AsymptoticVector3 → AsymptoticVector3) :=
  Tame lee (closedBall 0 (L ^ 2)) r amp

omit [LaunchLabels.AddressOK] [JoinedLayer.Page] [Material.Farm] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] in
private lemma stay {x u} (hx : x ∈ lee) (hu : ‖u‖ ≤ amp) : x + u ∈ lee :=
  lee_spot.near hx (by simpa using hu.trans_lt (by tfast : amp < 1))

variable {P : Play} {L : ℝ} (s : Skiff v P L)
include s

omit [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet] [Recorded] [LaunchLabels.AddressOK]
  [JoinedLayer.Page] [Material.Farm] [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen]
  [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] in
private lemma low : amp ≤ L ^ 2 := by trop [s.seats]

omit [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet] [Recorded] [LaunchLabels.AddressOK]
  [JoinedLayer.Page] [Material.Farm] [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen]
  [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] in
private lemma diary {x y} (hx : WDisc x (L ^ 2) y) {u : 𝓡 → AsymptoticVector3} (hu : Disc u)
    (b : ∀ z, ‖z‖ < 1 → ‖u z‖ ≤ amp) :
    WDisc (x + u 0) (L ^ 2) (fun z => y z + u z) :=
  hx.add ((WDisc.of_bdisc (hu.bdisc b) rfl).mono (low s))

omit [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] in
private lemma query {x} (hx : x ∈ lee) {t d} (ht : t ∈ v.leg.J) (hd : ‖d‖ ≤ spanT)
    {y} (hy : WDisc x (L ^ 2) y) :
    Query v t d (fun z => P.f (t + z * d) (y z)) :=
  have h := s.through (t := t) (lee_spot.sub hx) hy hd
  ⟨ht, hd, h.disc, fun hz => Quiet.spotUnit.near (s.unit t (lee_spot.sub hx))
     ((h.lt s.pos hz).trans_le s.high),
    fun hz _ hu => by rw [h.center]; exact s.range hx hy hd hz hu⟩

private lemma observe {os} (h : Trial b v os) {x} (hx : x ∈ lee)
    {t d} (ht : t ∈ v.leg.J) (hd : ‖d‖ ≤ spanT) {y} (hy : WDisc x (L ^ 2) y) :
    Disc (fun z => tap v P (os z) (t + z * d, y z)) :=
  s.inset_disc (lee_spot.sub hx) hy hd
    (h.a.smul ((h.reading ht hd).velocity 0 (query s hx ht hd hy)))

private lemma splash {os} (h : Trial b v os) :
    Splash spanT v.leg lee (Wallet L) (fun z => rudder v P (os z)) :=
  fun _ ht _ hd u hu x hx => observe s h (stay hx ((hu.mem (z := 0) (by simp)).bound hx)) ht hd
    (diary s (.const x (sq_nonneg _)) (hu.plot x hx) (fun _ hz => (hu.mem hz).bound hx))

variable (h : Ready b v o)
include h

private lemma reads {t} (ht : t ∈ v.leg.J) {r} (hr : Wallet L r) :
    Reads lee (closedBall 0 (L ^ 2)) (rudder v P o t r) := by
  intro x hx d hd
  have f := hr.reads s.region hx d hd
  have bnd z (hz : ‖z‖ < 1) := hr.bound (s.region.add_smul hx hd hz)
  have hd' := mem_closedBall_zero_iff.mp hd
  have a := observe s h.trial (stay hx (bnd 0 (by simp))) ht
    (d := 0) (norm_zero.trans_le s.time.pos.le) (diary s (.line x hd') f bnd)
  simpa only [mul_zero, add_zero, rudder] using a

private lemma tap_ni : NearlyInternalOn (tap v P o) (v.leg.J ×ˢ lee) := by
  have sb : v.leg.J ×ˢ lee ⊆ univ ×ˢ Quiet.U := prod_mono (subset_univ _) lee_spot.sub
  have move := (h.weatherD 0).reg.ni.comp (NearlyInternalOn.id.fst.prod (s.tame.reg.ni.mono sb))
    (fun _ m => ⟨m.1, trivial⟩)
  exact s.ni.comp (NearlyInternalOn.id.prod move) (fun _ m => ⟨sb m, trivial⟩)

abbrev gain : 𝓡 := cpowN (-0.001 * Cadence.delta)

private lemma lean {t} (ht : t ∈ v.leg.J) {x} (hx : x ∈ lee) :
    ‖gain⁻¹ • tap v P o (t, x)‖ ≤ amp := by
  have vel : ‖deviation v o 0 t (P.f t x)‖ ≤ feedback * (rate 492 / v.R ^ 2) :=
    (norm_smul ..).trans_le (mul_le_mul h.feedback (((h.load ht).field 0).speed _)
      (norm_nonneg _) (Real.exp_pos _).le)
  rw [norm_smul, norm_inv, gain, norm_cpowN]
  apply le_trans (mul_le_mul_of_nonneg_left
    (s.inset_bound t (lee_spot.sub hx) _) (inv_nonneg.mpr (Real.exp_pos _).le))
  rw [s.depth] at vel
  trop [vel, s.seats]

private lemma small {t} (ht : t ∈ v.leg.J) {r} (hr : Wallet L r) :
    Wallet L (gain⁻¹ • rudder v P o t r) :=
  Reads.tame (fun _ hx d hd => (Disc.const gain⁻¹).smul (reads s h ht hr hx d hd))
    s.region ((NearlyInternalOn.const gain⁻¹).smul
      ((tap_ni s h).comp ((NearlyInternalOn.const t).prod (NearlyInternalOn.id.add hr.reg.ni))
        (fun _ hx => ⟨ht, stay hx (hr.bound hx)⟩)))
    (fun _ hx => lean s h ht (stay hx (hr.bound hx)))

private lemma engine : Engine spanT v.leg lee (Wallet L) gain (rudder v P o) where
  time := s.time
  box := tame_box s.region (by tfast)
  gain := ⟨norm_pos_iff.mp (by rw [gain, norm_cpowN]; exact Real.exp_pos _),
           by rw [gain, norm_cpowN]; tfast⟩
  small ht hu := small s h ht hu
  ni hf := (tap_ni s h).comp (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.add hf.ni))
    (fun _ m => ⟨m.1, stay m.2 ((hf.spent m.1).bound m.2)⟩)
  splash := splash s h.trial

private lemma solved : Manifest spanT v.leg lee (Wallet L) (rudder v P o) 0 (drift v P o) :=
  (engine s h).solve (engine s h).box.zero

private lemma joint :
    Tame (v.leg.J ×ˢ lee) (closedBall 0 spanT ×ˢ closedBall 0 (L ^ 2))
      (drift v P o) amp :=
  (solved s h).toFunded.tame s.time s.region (fun _ a => a)

private lemma inside {t x} (ht : t ∈ v.leg.J) (hx : x ∈ lee) :
    x + drift v P o (t, x) ∈ lee :=
  stay hx ((joint s h).bound ⟨ht, hx⟩)

lemma tame :
    Tame (v.leg.J ×ˢ lee) (closedBall 0 spanT ×ˢ closedBall 0 (L ^ 2))
      (floatBall v P o) 1 := by
  have r := joint s h
  have reg := s.time.region.prod s.region
  refine Reads.tame ?_ reg
    (s.tame.reg.ni.comp (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.add r.reg.ni))
      (fun _ m => ⟨trivial, lee_spot.sub (inside s h m.1 m.2)⟩))
    (fun _ m => s.unit _ (lee_spot.sub (inside s h m.1 m.2)))
  rintro ⟨t, x⟩ m ⟨d, u⟩ e
  have bp z hz := r.bound (reg.add_smul m e (t := z) hz)
  have f := r.reads reg m _ e
  exact (s.through (t := t)
    (lee_spot.sub (stay m.2 (bp 0 (by simp))))
    (diary s (.line x (mem_closedBall_zero_iff.mp e.2)) f bp)
    (mem_closedBall_zero_iff.mp e.1)).disc

lemma start : EqOn (slice (floatBall v P o) v.leg.a) id lee := by
  intro x hx
  change P.f _ (x + slice (drift v P o) v.leg.a x) = _
  rw [s.start, (solved s h).launch hx, Pi.zero_apply, add_zero]

lemma close {t x} (ht : t ∈ v.leg.J) (hx : x ∈ lee) :
    ‖floatBall v P o (t, x) - P.f t x‖ ≤ Real.exp (0.02 * Cadence.delta) / splitDepth ^ 2 := by
  have d : ‖x + drift v P o (t, x) - x‖ ≤ amp := by
    simpa using (joint s h).bound (x := (t, x)) ⟨ht, hx⟩
  have a : amp < L := lt_of_lt_of_le (by tfast) s.seats
  refine (s.lip t (lee_spot.sub hx) (d.trans_lt a)).trans
    ((div_le_div_of_nonneg_right d s.pos.le).trans ?_)
  trop [s.seats]

lemma ode (σ) {t x} (ht : t ∈ v.leg.J) (hx : x ∈ lee) :
    HasDerivAt (fun w => floatBall v P o (w, x))
      (current v o σ t (floatBall v P o (t, x))) t := by
  have e := ((solved s h).ode ht hx).const_add x
  have hy := inside s h ht hx
  have k : deviation v o σ t (floatBall v P o (t, x)) =
      deviation v o 0 t (floatBall v P o (t, x)) :=
    congrArg (o.a • ·) ((h.load ht).watcher (fun _ y =>
      le_trans (by tfast) (s.seats.trans (s.away hy y))) σ 0)
  rw [current, k]
  exact s.sails (g := fun w => x + drift v P o (w, x)) (lee_spot.sub hy) e

lemma crossing [HarmCol] (σ) :
    Crossing v.leg.J (current v o σ) lee (floatBall v P o) where
  weather := h.weather s.regCmd.onSet σ
  dates := s.time.op.isOpen
  ord := s.time.ord
  room := lee_spot.isOpen
  reg := (tame s h).reg
  ode := ode s h σ
  start := ⟨_, s.time.start, Bare.id.congr (start s h).symm lee_spot.isOpen⟩

omit h

lemma plot {os} (a : Trial b v os) :
    Sig.Plot (v.leg.J ×ˢ lee) (fun z => floatBall v P (os z)) := by
  have e z hz := engine s (a.ready (z := z) hz)
  have rd : Sig.Plot (v.leg.J ×ˢ lee) (fun z => drift v P (os z)) :=
    Engine.solve_plot e (splash s a)
      ⟨fun hz => (e _ hz).box.zero, fun _ _ => Disc.const _⟩
  rintro ⟨t, x⟩ m
  have r := rd _ m
  have g := s.through (t := t)
    (lee_spot.sub (inside s (a.ready (z := 0) (by simp)) m.1 m.2))
    (diary s (.const x (sq_nonneg _)) r (fun _ hz => (joint s (a.ready hz)).bound m))
    (d := 0) (norm_zero.trans_le s.time.pos.le)
  refine g.disc.congr fun _ _ => ?_
  rw [mul_zero, add_zero]
  rfl

end Cabin

/-! ## Quiet cuts

* test listener
* restart
* step traversals
-/

namespace Test

abbrev dates : Set 𝓡 := thicken neckT (Icc 0 1)

/-- Leg for a test play. -/
def run (P : Play) : Voyage where
  leg := ⟨dates, 0⟩
  S := fun q => P.f q.1 (reel.dock q.2)
  c := P.cmd
  R := splitDepth
  Z := exitRate

abbrev Pulse := Quiet.Sound encoreW 1 neckT

variable {P Q : Play}

omit [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet] [LaunchLabels.Address] [Recorded]
  [FarApart] [LaunchLabels.AddressOK] [JoinedLayer.Page] [Material.Farm] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] in
lemma slots : Icc 0 1 ⊆ (run P).leg.J :=
  subset_thicken (Real.exp_pos _)

omit [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet] [LaunchLabels.Address] [Recorded]
  [FarApart] [LaunchLabels.AddressOK] [JoinedLayer.Page] [Material.Farm] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] in
lemma one : 1 ∈ (run P).leg.J := slots (right_mem_Icc.mpr zero_le_one)

omit [LaunchLabels.AddressOK] [JoinedLayer.Page] [Material.Farm] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] in
lemma skiff (h : Pulse P) : Skiff (run P) P 1 where
  play := h.good
  start := h.start
  dock _ _ := rfl
  depth := rfl
  width := rfl
  cmd := rfl
  seats := by tfast
  toPrices :=
    show Prices splitDepth exitRate from ⟨by tfast, by tfast, by tfast, by tfast⟩
  time := timely (by tfast) (by tfast) zero_le_one (by simp)
  pane :=
    have f := Recorded.listen h
    ⟨f.reg.mono (prod_mono (subset_univ _) .rfl),
     fun _ => f.at' trivial, fun _ hx => f.ode trivial hx⟩

/-- If play Q is occurring inside another leg with this timing
and support, we can restart the outer solution on the test leg. -/
abbrev During (v : Voyage) := Quiet.Plays reel.core v.leg.J

variable {a d : 𝓡} {L : ℝ}

variable [HarmCol]

namespace During
variable (i : During v P Q a d) (s : Skiff v P L) (h : Ready b v o)
include i s h

omit [LaunchDepth.Cabinet] [Recorded] [HarmCol] in
lemma charged : Charged b exitRate splitDepth (slice (history v o) a) := by
  rw [← s.width, ← s.depth]
  exact h.push_manifest.spent i.start

variable {o' : Order I} (g : Ready b (run Q) o')
include g

omit [HarmCol] h in
private lemma launch
    (e : o'.p = o.p) (c : o'.a = d * o.a)
    (m : EqOn o'.m (slice (history v o) a) (stage I)) :
    Restart v (run Q) o o' (Icc 0 1) a d where
  depth := s.depth.ge
  width := s.width.symm
  p := e
  a := c
  ord := ordConnected_Icc
  sub := slots
  maps := i.cover
  pure t ht x hx := by
    change Q.f t (reel.dock x) = v.S _
    rw [s.dock, i.map ht, Function.comp_apply, i.seam.compact (dock_far hx)]
  matchAt := ⟨0, left_mem_Icc.mpr zero_le_one, by
    rw [mul_zero, add_zero]
    exact g.push_manifest.launch.trans m⟩

omit g [HarmCol] in
lemma safe {x} (hx : x ∈ lee) : floatBall v P o (a, x) ∈ lee :=
  lee_spot.near (i.seam.safe hx) ((Cabin.close s h i.start hx).trans_lt (by tfast))

/-- Resume a passive trajectory over a contained pulse, restarting
the momentum solver (thus matching velocities). -/
lemma resume (pulse : Pulse Q)
    (e : o'.p = o.p) (c : o'.a = d * o.a)
    (m : EqOn o'.m (slice (history v o) a) (stage I))
    {x} (hx : x ∈ lee) :
    floatBall v P o (a + d, x) = floatBall (run Q) Q o' (1, floatBall v P o (a, x)) := by
  have k := Cabin.crossing s h 0
  have r := launch i s g e c m
  have traj : CTraj (current (run Q) o' 0)
      (fun t => floatBall v P o (a + d * t, x)) (Icc 0 1) := by
    refine ⟨(k.traj hx).ni.comp (by fun_prop) i.cover, fun t ht => ?_⟩
    have vel : HasDerivAt (fun t => a + d * t) d t := by
      simpa using ((hasDerivAt_id' t).const_mul d).const_add a
    rw [← r.currents h g ht (by rw [s.cmd]; exact i.cmd ht)]
    exact ((k.ode (i.cover ht) hx).scomp t vel).hasDerivWithinAt
  have q := skiff pulse
  have safe := i.safe s h hx
  have z := (Cabin.crossing q g 0).agree safe ordConnected_Icc slots traj
    (left_mem_Icc.mpr zero_le_one) (by rw [mul_zero, add_zero]; exact (Cabin.start q g safe).symm)
    (right_mem_Icc.mpr zero_le_one)
  simpa only [mul_one] using z

end During

/-- Listener state. -/
structure Tape (b : Banner I J) (p : VorticityClearance.Field I 𝓡) where
  m : State I
  wax : LaunchBounds b p
  good : Charged b exitRate splitDepth m

/-- Feedback strength per unit listener disc parameter. Outside the
unit ball so even strength one is in range. -/
def tune : 𝓡 := cpowN (0.005 * Cadence.delta)

omit [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet] [LaunchLabels.Address]
  [Interlude] [Recorded] [FarApart] [LaunchLabels.AddressOK] [JoinedLayer.Page]
  [Material.Farm] [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen]
  [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma rate : ‖tune‖ = feedback := norm_cpowN _
omit [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet] [LaunchLabels.Address]
  [Interlude] [Recorded] [LaunchLabels.AddressOK] [JoinedLayer.Page]
  [Material.Farm] [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen]
  [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma loud : 1 < ‖tune‖ := rate.symm ▸ (by tfast : (1 : ℝ) < feedback)
omit [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet] [LaunchLabels.Address]
  [Interlude] [Recorded] [LaunchLabels.AddressOK] [JoinedLayer.Page]
  [Material.Farm] [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen]
  [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma cancel : tune⁻¹ * tune = 1 :=
  inv_mul_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans loud))

variable {ink : VorticityClearance.Field I 𝓡}

def Tape.order (u : Tape b ink) (z : 𝓡) : Order I :=
  ⟨ink, z * tune, u.m⟩

/-- The passive trajectories implement listening (see `laws`). -/
def listener (b : Banner I J) (ink : VorticityClearance.Field I 𝓡) : Quiet.Listener (Tape b ink) where
  hear P u z t x := floatBall (run P) P (u.order z) (t, x)

omit [HarmCol] in
private lemma hearPlot (h : Pulse P) {r : 𝓡 → Tape b ink} {a : 𝓡 → 𝓡}
    (p : Trial b (run P) (fun z => (r z).order (a z)))
    {t x} (ht : t ∈ (run P).leg.J) (hx : x ∈ lee) :
    BDisc (fun z => (listener b ink).hear P (r z) (a z) t x) 1 :=
  (Cabin.plot (skiff h) p (t, x) ⟨ht, hx⟩).bdisc fun _ hz =>
    (Cabin.tame (skiff h) (p.ready hz)).bound ⟨ht, hx⟩

namespace Tape
variable (u : Tape b ink) (n : Named b) (h : Pulse P)
include n h

omit [LaunchLabels.AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma ready {z} (hz : ‖z‖ < 1) : Ready b (run P) (u.order z) where
  named := n
  afloat := (skiff h).toAfloat
  wax := u.wax
  charged := u.good
  feedback := by
    change ‖z * tune‖ ≤ _
    rw [norm_mul, ← rate]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.le

omit [LaunchLabels.AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma trial : Trial b (run P) u.order where
  ready := u.ready n h
  p _ _ _ := Disc.const _
  m _ _ := Disc.const _
  a := Disc.id.mul (.const _)

private lemma pure {x} (hx : x ∈ lee) {t} (ht : t ∈ (run P).leg.J) :
    (listener b ink).hear P u 0 t x = P.f t x := by
  have q := skiff h
  have g := u.ready n h (z := 0) (by simp)
  have e := Cabin.crossing q g 0
  have traj : CTraj (current (run P) (u.order 0) 0) (fun t => P.f t x) (run P).leg.J := by
    refine ⟨h.good.ni_f.comp (NearlyInternalOn.id.prod (.const _)) (fun _ _ => ⟨trivial, trivial⟩),
      fun t _ => ?_⟩
    unfold current deviation
    rw [show (u.order 0).a = 0 from zero_mul _, zero_smul, add_zero]
    exact ((h.good.atAll t).ode (le_trans (lee_spot.sub hx) h.good.workspace)).hasDerivWithinAt
  exact (e.agree hx e.ord Subset.rfl traj q.time.start
    (by rw [q.start]; exact (Cabin.start q g hx).symm) ht).symm

lemma faithful : Quiet.Faithful reel.core (listener b ink) P u := by
  have s := skiff h
  have k {z} (hz : ‖z‖ < 1) := Cabin.crossing s (u.ready n h hz) 0
  have f {z} (hz : ‖z‖ < 1) := (Cabin.tame s (u.ready n h hz)).right
    ⟨mem_closedBall_self s.time.pos.le, mem_closedBall_self (sq_nonneg _)⟩ one
  exact {
    start := fun _ _ hz hx => Cabin.start s (u.ready n h hz) hx
    time := fun _ _ hz hx => ((k hz).traj hx).ni.mono slots
    reg := fun _ hz => (f hz).reg
    det := fun _ _ hz hx => (k hz).vol one hx
    disc := fun t x ht hx => WDisc.of_bdisc
      (hearPlot h (r := fun _ => u) (a := id) (u.trial n h) (slots ht) hx)
      (pure u n h hx (slots ht))
    space := fun _ _ hz hx =>
      ((f hz).jet hx).mono_set (fun _ hv => mem_closedBall_zero_iff.mpr (by simpa)) }

omit [HarmCol] in
/-- Reset at time `t`. At zero feedback, momentum doesn't evolve. -/
private lemma bump {t} (ht : t ∈ (run P).leg.J) (z) :
    ∃ r : Tape b ink, (z = 0 → r = u) ∧
      (‖z‖ < 1 → EqOn r.m (slice (history (run P) (u.order z)) t) (stage I)) := by
  by_cases hz : ‖z‖ < 1
  · have g := u.ready n h hz
    by_cases he : z = 0
    · subst z
      exact ⟨u, fun _ => rfl, fun _ => (g.still (zero_mul _) t ht).symm⟩
    · exact ⟨⟨_, u.wax, g.push_manifest.spent ht⟩, fun e => (he e).elim, fun _ _ _ => rfl⟩
  · exact ⟨u, fun _ => rfl, fun h => (hz h).elim⟩

end Tape

lemma laws (n : Named b) : Quiet.Listener.Laws reel.core encoreW 1 neckT (listener b ink) where
  faithful h _ u := u.faithful n h
  restart {P Q a d} h _ q _ k u z x hz hx := by
    have i : During (run P) P Q a d := k.mono slots
    -- Choose reset states over the z-disc.
    choose r center mr using Tape.bump u n h i.start
    have dz : ‖d * z‖ < 1 := (norm_mul ..).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) i.unit).trans_lt hz)
    refine ⟨r z, i.resume (skiff h) (u.ready n h hz) ((r z).ready n q dz) q
      rfl (mul_assoc ..) (mr z hz) hx, ?_⟩
    intro w y hw hy
    -- Holding the inner strength *fixed*, z ↦ r z is still a plot.
    have t : Trial b (run Q) (fun v => (r v).order w) := {
      ready := fun _ => (r _).ready n q hw
      p := fun _ _ _ => Disc.const _
      a := Disc.const _
      m := fun x hx =>
        ((u.trial n h).records (a, x) ⟨i.start, hx⟩).congr fun v hv => (mr v hv hx).symm
    }
    have disc : WDisc ((listener b ink).hear Q u w 1 y) 1
        (fun v => (listener b ink).hear Q (r v) w 1 y) :=
      WDisc.of_bdisc (hearPlot q (a := fun _ => w) t one hy) (by rw [center _ rfl])
    exact (disc.lipschitz hz).trans_eq (mul_one _)

/-- Drift across any muted pulse is unchanged. -/
lemma quietCut (i : During v P Q a d) (s : Skiff v P L) (h : Ready b v o)
    (ha : o.a = 1) (pulse : Pulse Q) (mute : Quiet.Muted reel.core encoreW 1 neckT Q)
    {x} (hx : x ∈ lee) :
    drift v P o (a + d, x) = drift v P o (a, x) := by
  let u : Tape b o.p := ⟨_, h.wax, i.charged s h⟩
  have hz : ‖d * tune⁻¹‖ < 1 :=
    (norm_mul ..).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) i.unit).trans_lt
      ((norm_inv ..).trans_lt (inv_lt_one_of_one_lt₀ loud)))
  have e : (u.order (d * tune⁻¹)).a = d * o.a := by
    change d * tune⁻¹ * tune = _
    rw [mul_assoc, cancel, ha]
  have g := u.ready h.named pulse hz
  have j := i.resume s h g pulse rfl e (fun _ _ => rfl) hx
  have k := j.trans (mute (laws h.named) u hz (i.safe s h hx))
  have f := i.map (right_mem_Icc.mpr zero_le_one)
  rw [mul_one] at f
  apply add_left_cancel (a := x)
  apply (s.play.atAll (a + d)).left.injective
  exact k.trans (congrFun f _).symm

end Test

variable [HarmCol]
variable {P : Play} {L : ℝ} {stop : 𝓡}

/-- Exact return to the pure passive motion: telescope across all the muted pulses. -/
lemma mutedEnd (s : Skiff v P L) (h : Ready b v o) (ha : o.a = 1)
    (hs : stop ∈ v.leg.J) {T Q} (m : Reel.Muffle reel.core v.leg.a stop P T Q) :
    EqOn (slice (floatBall v P o) stop) (P.f stop) lee := by
  have span : T.span ⊆ v.leg.J := by
    rw [Timeline.span, m.start, m.stop]
    exact s.time.ord.out s.time.start hs
  have cut : MapsTo T.t (Iic T.n) v.leg.J :=
    fun i hi => span ⟨T.mono (by transfer k; exact Nat.zero_le _) hi, T.mono hi le_rfl⟩
  intro x hx
  let g t := drift v P o (t, x)
  have n : NearlyInternalOn g v.leg.J := (Cabin.solved s h).ni.comp
    (NearlyInternalOn.id.prod (.const x)) (fun _ ht => ⟨ht, hx⟩)
  have step (j) (hj : j < T.n) : g (T.t (j + 1)) = g (T.t j) := by
    have i : Test.During v P (Q j) (T.t j) (T.dur j) := (m.plays hj).mono span
    rw [← T.stamp_one j, Timeline.stamp, mul_one]
    exact Test.quietCut i s h ha (m.sound hj) (m.mute hj) hx
  have tel : g stop = g v.leg.a := by
    rw [← m.start, ← m.stop]
    exact T.step_const (n.comp T.ni cut) step
  change P.f stop (x + g stop) = _
  rw [tel.trans ((Cabin.solved s h).launch hx), Pi.zero_apply, add_zero]

end

end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
