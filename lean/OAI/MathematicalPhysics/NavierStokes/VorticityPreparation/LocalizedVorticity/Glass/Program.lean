module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Glass.ViscosityDetectorWithOneIngress
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Framed
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Play
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.CalibratedHeatSchedule
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.TuningDepth
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tiny
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Realize
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Torus

/-!
# Programming the Glass episode

We need a cubic shear on aligned sites, with prescribed pitch (later the
*virtual* pitch, considerably larger than the cell). Near the aperture
the cubic is exact in a strip around each barcode line at that pitch.
Instead of synthesizing a compact displacement, we can run a single
letter of the lens engine; the lens accounts for its net shear.

We also take stock of lens probes (later virtual pitch again) and heat.
Then we assemble the six motions and certify their geometry.
-/

open OAI.Analysis AsymptoticField.Tropical
open IncompressibleFlow.VolumePreserving IncompressibleFlow.Vorticity
open VectorCalculus
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Glass

open AsymptoticField Lens

/-! ## Stock of motions for a pocket -/

/-- Local cubic with coefficient `s`. -/
def cubic (h s : ℝ) (y x : R3) : R3 :=
  x + (s * (x 2 - y 2) ^ 3 / h ^ 2) • unitVec 0

abbrev gate (r : Rig) := closedBall (0 : R3) r.scope

structure Stock (p : Cell) (r : Rig) : Prop where
  good : r.Good p
  engine : Stroke.Engine p
  probe : Probe p r 2000
  heat {a b} : b - a ∈ Icc (1/2000) 1 →
    ∃ F, Heated p r (gate r) a b p.h F
  shear {a b s} : 1/2000 ≤ b - a → |s| ≤ 1 →
    ∃ F, r.Play p .shear (gate r) a b F ∧
      (∀ x, ‖F.D b x‖ ≤ p.E ^ (1e-19 : ℝ)) ∧
      ∀ y, (∃ k : ℤ, y 2 = p.h * k) →
        EqOn (F b) (cubic p.h s y) (gate r ∩ closedBall y (p.h / 4))

private theorem Stock.profile {Q s h : ℝ} (hQ : 10 ^ 7 ≤ Q) (hs : |s| ≤ 1) (hh : 0 < h) :
    ∃ τ, TinyProfile Q τ ∧
      ∀ y, (∃ k : ℤ, y 2 = h * k) →
        EqOn (tinyShear h h τ) (cubic h s y) (closedBall y (h / 4)) := by
  obtain ⟨τ, hτ, local_eq⟩ := TinyProfile.monomial hQ hs 3
  refine ⟨τ, hτ, ?_⟩
  rintro y ⟨k, e⟩ x hx
  have a : |(x 2 - y 2) / h| ≤ 1/4 := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact (PiLp.norm_apply_le (x - y) 2).trans (by
      rw [← dist_eq_norm, show 1 / 4 * h = h / 4 by ring]
      exact mem_closedBall.mp hx)
  rw [tinyShear, cubic, show x 2 / h = (x 2 - y 2) / h + k * 1 by rw [e]; field_simp; ring,
      hτ.per.int_mul _, local_eq _ (a.trans (by norm_num))]
  congr 2
  field_simp

theorem stock [Passive.Theory] [Chamber.SmoothCore] :
    ForPockets fun p r _ => Stock p r := by
  refine ⟨1, le_rfl, ?_⟩
  intro _ p r R a g s b hp _
  have h := hp.toRigScale
  filter_upwards [h.numbers, h.probe, h.heated, h.realize, Stroke.eventually_engine h.toStrokeScale,
    AsymptoticField.holds_le_scalePower h.pos (10 ^ 7)] with i n probe heat shear engine hg
  have pitch : (p i).h ∈ Icc ((p i).h / scalePower g i) ((p i).h * scalePower g i) :=
    ⟨by pay [n.facts], by pay [n.facts]⟩
  have fee : (scalePower g i)⁻¹ ≤ 1 / 2000 := by pay [hg]
  refine ⟨n.good, engine, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, use_probe⟩ := probe
    rw [one_div] at fee
    exact ⟨c, hc, fun j A hA _ _ dt => use_probe j A hA (fee.trans dt)⟩
  · intro a b dt
    rw [scalePower_neg, Pi.inv_apply] at heat
    exact heat _ Subset.rfl a b _ ⟨fee.trans dt.1, dt.2⟩ ⟨by pay [n.facts], by pay [n.facts]⟩
  · intro a b s dt hs
    obtain ⟨τ, hτ, act⟩ := Stock.profile hg hs n.size.h_pos
    obtain ⟨F, play, d, eq, -⟩ :=
      shear _ pitch 1 (by decide) _ _ (.shear hτ) _ Subset.rfl a b (fee.trans dt)
    exact ⟨F, play, fun y => (d y).1, fun y hy _ hx => (eq hx.1).trans (act y hy hx.2)⟩

/-! ## Timetable and conventions

There are two meters, horizontal (read once) and vertical
(read twice). In the heat step the vertical meter is bent
by a cubic. The endpoint map of each stroke takes the label
system for the meters to the one for the next stroke.
-/

inductive Meter where
  | horizontal
  | vertical

open Meter

def Meter.axis : Meter → Fin 3
  | horizontal => 0
  | vertical => 2

abbrev interval (n : ℕ) := Icc (tick n) (tick (n+1))

/-- 1 if the vertical meter is bent (in labels for this stroke). -/
def bend (n : ℕ) : ℝ := if n = 3 ∨ n = 4 then 1 else 0
def turn (n : ℕ) := bend (n+1) - bend n
/-- Which meter we'd like a probe tip to measure. -/
def meter (n : ℕ) : Meter := if n = 0 then horizontal else vertical

def kind (n : ℕ) : Kind := if n = 3 then .heat else .shear

lemma bend_le (n) : |bend n| ≤ 1 := by unfold bend; split <;> simp

lemma turn_le (n) : |turn n| ≤ 1 := by
  unfold turn bend
  split <;> split <;> simp

lemma atTip_cold (j) : atTip j ≠ 3 := by fin_cases j <;> decide

lemma atTip_bend (j) : bend (atTip j) = 0 := by fin_cases j <;> rfl

lemma atTip_turn (j) : turn (atTip j) = 0 := by
  unfold turn
  exact sub_eq_zero.mpr (by fin_cases j <;> rfl)

lemma step_range (n) : tick (n+1) - tick n ∈ Icc (1 / 2000) 1 := by
  rw [step_length]
  norm_num [span]

lemma interval_sub {n} (hn : n < 6) : interval n ⊆ Icc (tick 0) (tick 6) :=
  Icc_subset_Icc (tick_mono (Nat.zero_le n)) (tick_mono hn)

lemma schedule_sub : Icc (tick 0) (tick 6) ⊆ Ioo start stop :=
  Icc_subset_Ioo (by norm_num [tick, span, start]) (by norm_num [tick, span, start, stop])

lemma tips_interval (j) : tips j ⊆ interval (atTip j) :=
  (middle_inside _).trans Ioo_subset_Icc_self

/-! ## In one venue

Work at fixed parameters cleared for both lenses; local coordinates.
-/

structure Venue where
  c : Caps
  l : Reel
  z : R3
  R : ℝ
  E : ℝ
  funds : c.Funds
  reel : l.Good c
  margin : 10 ≤ l.m
  fits : l.Fits c z R
  allows : c.Allows E
  virtual : c.Allows (E ^ 7)
  actual : Stock (c.cell E) (l.rig c z R)
  coarse : Stock (c.cell (E ^ 7)) (l.rig c z R)

attribute [scoped instance] Venue.funds
open scoped Finance StrokePay

namespace Venue
variable (v : Venue)

abbrev p := v.c.cell v.E
abbrev star := v.c.cell (v.E ^ 7)
abbrev h := v.p.h
abbrev H := v.star.h
abbrev rig := v.l.rig v.c v.z v.R
abbrev gate := Glass.gate v.rig
abbrev inner (y : R3) := closedBall y v.p.tailRad

lemma pitch : v.H = v.h * v.E ^ 6 := by
  change _ * v.E ^ 7 = _ * v.E * v.E ^ 6
  ring

end Venue

variable (v : Venue)

@[scoped trop_rule] lemma level :
    Trop.Trigger v.E (v.c.Allows v.E) :=
  v.allows

@[scoped trop_rule] lemma margin :
    Trop.Trigger v.l.m (10 ≤ v.l.m ∧ v.l.m ≤ v.c.N) :=
  ⟨v.margin, v.reel.margin.2⟩

@[scoped trop_rule] lemma radius :
    Trop.Trigger v.R (1 ≤ v.R ∧ ‖v.z‖ + v.rig.seat < v.c.outer) :=
  v.fits

namespace Venue

lemma good : v.rig.Good v.p := v.actual.good

lemma engine : Stroke.Engine v.p := v.actual.engine

lemma aperture : v.gate ⊆ closedBall 0 v.rig.aperture := closedBall_subset_closedBall (by pay)

lemma seat : v.gate ⊆ closedBall 0 v.rig.seat := closedBall_subset_closedBall (by pay)

lemma reach {x} (hx : x ∈ closedBall (0 : R3) v.rig.work) :
    ‖x + v.z‖ ≤ 3 * v.c.outer := by
  have a : ‖x‖ ≤ v.rig.seat + 2 * ‖v.z‖ + 1 := mem_closedBall_zero_iff.mp hx
  have b : ‖v.z‖ + v.rig.seat < v.c.outer := v.fits.2
  linarith only [a, b, v.good.seat_min, norm_add_le x v.z]

/-- A permitted passenger site. -/
structure Site (y : R3) : Prop where
  loc : ‖y‖ ≤ v.R
  aligned : ∃ k : ℤ, y 2 = v.H * k

namespace Site
variable {v} {y : R3}

lemma room (h : v.Site y) : closedBall y 1 ⊆ v.gate :=
  closedBall_subset_closedBall' (by rw [dist_zero_right]; pay [h.loc])

lemma inner (h : v.Site y) : v.inner y ⊆ v.gate :=
  (closedBall_subset_closedBall (by pay)).trans h.room

lemma gate (h : v.Site y) : y ∈ v.gate :=
  h.room (mem_closedBall_self (by norm_num))

end Site
end Venue

attribute [scoped instance] Venue.engine

/-- Requirements at one stroke. -/
structure Cue (K : ℝ) (n : ℕ) (F : Motion) : Prop where
  hot : n = 3 →
    Heated v.p v.rig v.gate (tick n) (tick (n+1)) v.h F
  cold : n ≠ 3 →
    v.rig.Play v.star .shear v.gate (tick n) (tick (n+1)) F
  endpt {y} : v.Site y →
    EqOn (F (tick (n+1))) (cubic v.H (turn n) y) (closedBall y (v.H / 4))
  stretch (x) : ‖F.D (tick (n+1)) x‖ ≤ v.E ^ (1e-18 : ℝ)
  probe : n ≠ 3 → turn n = 0 →
    ∀ t ∈ middle n, ∀ x ∈ v.gate, F.D t x (unitVec (meter n).axis) = K • unitVec 0

/-- The probes share an exact factor K for their axis image. -/
structure Program where
  K : ℝ
  range : K ∈ Icc (Real.sqrt v.H / v.c.pay.P) (Real.sqrt v.H * v.c.pay.P)
  F : ℕ → Motion
  cue (n) : Cue v K n (F n)

@[scoped trop_rule] lemma factor {v} (P : Program v) :
    Trop.Trigger P.K
      (Real.sqrt v.H / v.c.pay.P ≤ P.K ∧ P.K ≤ Real.sqrt v.H * v.c.pay.P) :=
  P.range

lemma program : Nonempty (Program v) := by
  obtain ⟨K, hrange, probe⟩ := v.coarse.probe
  suffices ∀ n, ∃ F, Cue v K n F by
    choose F h using this
    exact ⟨⟨K, hrange, F, h⟩⟩
  intro n
  have stretch {F : Motion} (e : F (tick (n+1)) = id) (x) :
      ‖F.D (tick (n+1)) x‖ ≤ v.E ^ (1e-18 : ℝ) := by
    rw [Motion.D, e, fderiv_id, ContinuousLinearMap.norm_id]
    pay
  by_cases hot : n = 3
  · obtain ⟨F, h⟩ := v.actual.heat (step_range n)
    exact ⟨F, fun _ => h, fun hn => (hn hot).elim,
      fun _ x _ => by rw [h.closed, hot]; simp [cubic, turn, bend],
      stretch h.closed, fun hn => (hn hot).elim⟩
  by_cases straight : turn n = 0
  · obtain ⟨F, h, id, read⟩ := probe (meter n).axis _ v.aperture
      (show (2000 : ℝ)⁻¹ ≤ tick (n+1) - tick n by rw [← one_div]; exact (step_range n).1)
    exact ⟨F, fun hn => (hot hn).elim, fun _ => h,
      fun _ x _ => by rw [id]; simp [cubic, straight],
      stretch id, fun _ _ => read⟩
  · obtain ⟨F, h, d, act⟩ := v.coarse.shear (step_range n).1 (turn_le n)
    exact ⟨F, fun hn => (hot hn).elim, fun _ => h,
      fun hy x hx => act _ hy.aligned ⟨hy.room (closedBall_subset_closedBall (by pay) hx), hx⟩,
      fun x => (d x).trans (by pay), fun _ ht => (straight ht).elim⟩

namespace Program
variable {v} (P : Program v)

abbrev step (n : ℕ) : Stroke := ⟨tick n, tick (n+1), P.F n⟩

theorem play (n : ℕ) :
    v.rig.Play v.p (kind n) v.gate (tick n) (tick (n+1)) (P.F n) := by
  unfold kind
  split
  · exact ((P.cue n).hot ‹_›).play
  · have h := (P.cue n).cold ‹_›
    exact { h with frame := fun t =>
      (h.frame t).shrink (h := v.h) (E := v.E) (by pay) (by pay) (by pay) }

theorem core (n) : (P.step n).OKCore v.p (kind n) v.rig.pay.P v.gate v.rig.work where
  duration := ⟨ge_trans (step_range n).1 (by pay), (step_range n).2⟩
  toIsMove := (P.play n).toIsMove
  cost := ⟨by pay, by pay⟩
  frame := (P.play n).frame
  guard t _ _ hx := mem_closedBall_zero_iff.mp ((P.play n).reach t (v.seat hx))
  preheat hot := ((P.cue n).hot (by simpa [kind] using hot)).warmup

theorem cubic_local {y} (hy : v.Site y) (n) {x} (hx : x ∈ v.inner y) :
    P.F n (tick (n+1)) =ᶠ[nhds x] cubic v.H (turn n) y :=
  Filter.eventually_of_mem (closedBall_mem_nhds_of_mem
    ((mem_closedBall.mp hx).trans_lt (by pay))) fun _ h => (P.cue n).endpt hy h

theorem close {y} (hy : v.Site y) (n) {x} (hx : x ∈ v.inner y) :
    dist (P.F n (tick (n+1)) x) x ≤ v.h := by
  have sz : |x 2 - y 2| ≤ v.p.tailRad :=
    (PiLp.norm_apply_le (x - y) 2).trans (by rw [← dist_eq_norm]; exact mem_closedBall.mp hx)
  rw [(P.cubic_local hy n hx).eq_of_nhds, cubic, dist_eq_norm, add_sub_cancel_left,
    norm_smul, norm_unitVec]
  pay [sz, turn_le n]

theorem holds {y} (hy : v.Site y) (n) : (P.step n).Holds v.p y :=
  fun _ hx => (P.close hy n hx).trans (by pay)

theorem tip (j) {t} (ht : t ∈ tips j) {x} (hx : x ∈ v.gate) :
    (P.F (atTip j)).D t x (unitVec (meter (atTip j)).axis) = P.K • unitVec 0 :=
  (P.cue _).probe (atTip_cold j) (atTip_turn j) _ ht _ hx

end Program

end VorticityPreparation.LocalizedVorticity.Glass

end

end OAI.MathematicalPhysics.NavierStokes
