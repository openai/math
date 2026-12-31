module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Reconstruction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysScanner
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFreq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysActionAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.FollowAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWaveCost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Installation of very high frequency arguments

Check media and geometric hypotheses; the infinitesimal action
estimate (`Beats`) is an input here, proved in `Pulse`.

See the last section and the re-exports from `InstalledAPI`.
* `traced` gives the ray bounds in all three regions. The setup
  (`Site`) keeps the zone inside where we have coarse ray estimates;
  log potential increments along approximate rays are controlled
  by these estimates (`path`, `pot_ln`, `rates`).
* This already gives `rays_X`, and we use it in `ticket` to
  instantiate reconstruction on the interior. Importantly, `ticket`
  works with both grid choices needed (slow for EUltra, fast
  for Outer): there's an outgoing barrier (`outlet`) at both
  scales, robust to perturbations (`Touch`) of the canonical
  medium `std`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Install

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open StableAttractors.Extensions
open scoped Dominance Price Tactic.Generic

open Slab Cyl ER Region
open scoped Real
open Ep (K)

/-! ## Canonical medium -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable [Epoch] {R : Region} {j : Shape}

lemma periodic [Cur] (j : Shape) {d : X 4}
    (ha : Function.Periodic R.aux d) (hg : Function.Periodic R.actual d) :
    Function.Periodic (j.wave R.frozen R.actual) d := by
  intro x
  change Function.Periodic R.frozen.a d at ha
  have hi : R.frozen.input R.actual (x+d) = R.frozen.input R.actual x := by
    rw [Frozen.input, Frozen.input, Frozen.data, Frozen.data, hg x, ha x]
    have hgg : grad4 R.actual (x+d) = _ := funext fun i => hg.pd i x
    have hgh : hes4 R.actual (x+d) = _ :=
      funext fun i => funext fun j => (hg.pd j).pd i x
    have haa : grad4 R.frozen.a (x+d) = _ := funext fun i => ha.pd i x
    rw [hgg, hgh, haa]; rfl
  cases j with
  | x => exact congrArg Inp.xCoeff hi
  | c => exact congrArg Inp.cCoeff hi
  | red => exact congrArg Inp.eCoeff hi

/-- Common generic-epoch inputs. -/
class Env : Prop where
  rims : Ep.Rims
  markers : Ep.MarkersX
  climate : Ep.Fill.Climate
  nominal : Ep.Fill.Nominal
  scanner : Scan.Scanner
  rates : Scan.Rates
  ladder : Ladder
  cost_ok : cost < Epoch.big 100
  slope_ok : Epoch.tiny 100 < slope

end

lemma env_exists : Usually Env := by
  generic e =>
    have h : slope⁻¹ < Epoch.big 100 := demand% (Early.const 100 slope⁻¹).lt_big
    exact {
      rims := demand% Ep.rims
      markers := demand% Ep.markersX
      climate := demand% Ep.Fill.climate
      nominal := demand% Ep.Fill.nominal
      scanner := demand% Scan.scanner
      rates := demand% Scan.rates
      ladder := demand% StableAttractors.ladder
      cost_ok := demand% (Early.const 100 cost).lt_big
      slope_ok := (inv_lt_comm₀ (Epoch.big_pos _) slope_pos).mpr h
    }

variable [Epoch] {R : Region} {j : Shape}
variable [env : Env]
include env

lemma temper (R : Region) : Ep.Fill.Temper R := Env.climate.temper R

lemma rep (R : Region) (j : Shape) :
    Ev ((std R j).val = j.wave R.frozen R.actual) := by
  have h := temper R
  evt [h.actual.periodic, h.aux.periodic, h.actual.temporal, h.actual.smooth, h.aux.smooth]
    with per aux temp hg ha
  refine SM.bundle_eq (contDiff_iff_contDiffAt.mpr ?_) (fun x i =>
    periodic j (fun y => aux.space y i) (fun y => per.space y i) x)
  intro x
  specialize hg x trivial
  specialize ha x trivial
  cases j with
  | red =>
    exact Frozen.eWave_cAt (hg.lower le_top) (temp x)
      (Frozen.data_cAt (ha.lower le_top) (.const _) (.const _))
  | x => exact Frozen.xWave_cAt (hg.lower le_top) (temp x) (ha.lower le_top)
  | c => exact Frozen.cWave_cAt (hg.lower le_top) (temp x) (ha.lower le_top)

lemma principal (R : Region) (j : Shape) :
    Ev (∀ x, (std R j x).p = Wave.wpOf (tensor R.actual x)) := by
  evt [rep R j] with rep
  exact fun x => by rw [rep]; cases j <;> rfl

variable {k : Scale}

lemma size_bd (R : Region) (k : Scale) (x : ℋ (X 4)) :
    k.Bd 0 (temporalSize (tensor R.actual x)) := by
  obtain ⟨C, h⟩ := (temper R).actual.size
  refine (show k.Bd 0 C from by dominance only).mono_left ?_
  evt [h]
  rw [Real.norm_of_nonneg (by unfold temporalSize Mat.lapse; positivity)]
  exact (h x).trans (le_abs_self _)

lemma adm (R : Region) (k : Scale) (x : ℋ (X 4)) :
    k.g.Adm (tensor R.actual x) :=
  ⟨(temper R).actual.temporal.mono (fun h => h _),
    by simpa only [Real.rpow_zero] using (size_bd R k x).dom⟩

lemma canonical (R : Region) (j : Shape) (k : Scale) :
    SubHyper k (std R j) := by
  have ht := (temper R).actual.temporal
  have hp := principal R j
  refine bounds_of_gap ?_ (fun x => ?_) (fun x => ?_)
  · evt [hp, ht]
    intro x
    rw [hp]
    exact (ht x).wpOf_good.1
  · have hs := size_bd R k x
    refine ((hs.pow 3).mono (by norm_num)).mono_left ?_
    evt [hp, ht]
    rw [hp]
    exact (ht x).norm_wpOf_le.trans (le_abs_self _)
  · intro b hb
    have hm : Ev ((temporalSize (tensor R.actual x))^2 ≤ k.val ^ b) := by
      dominance only [size_bd R k x, hb]
    evt [ht, hp, hm]
    intro ξ
    rw [hp]
    by_cases hξ : ξ = 0
    · simp [hξ, Wave.WP.quad]
    exact ((ht x).wpOf_quad_lo ξ).trans
      (mul_le_mul_of_nonneg_right hm ((ht x).wpOf_good.2 ξ hξ).le)

/-- Derivative price of actual field, in K scale. -/
def step : Region → ℝ
  | .interior => 2*Ep.p
  | _ => Ep.a * 5

lemma step_nn (R) : 0 ≤ step R := by
  have := Env.ladder
  cases R <;> simp only [step] <;> price only

omit env in
lemma KP : K.Powers Ep.a Ep.H := ⟨Ep.a_pos, rfl⟩

lemma actual_band (R : Region) : (View.all K _).Band 0 (step R) 0 R.actual := by
  have ext (s : Side) : (View.all K _).Band 0 (Ep.a * 5) 0 (Ep.gX s) := by
    have h := Env.climate.actual_x s
    refine View.Band.intro h.uc (fun w => View.bd_all.mpr (fun x => ?_))
    exact (KP.bd.mp (View.bd_all.mp (h.jet w) x)).mono (by price only [Ep.a_pos])
  cases R with
  | annulus => exact ext .inner
  | exterior => exact ext .outer
  | interior =>
    refine View.all_reg.renew_bd Env.nominal.band.cap (View.bd_all.mpr fun x => ?_)
    exact .of_dom (by simpa only [Real.rpow_zero] using! (Env.nominal.low x).val)

lemma aux_sym (R) (x) : K.Sym (step R) 0 R.aux x := by
  simp only [Scale.Sym, Real.rpow_zero]
  have h := (temper R).aux.low x
  have h' : K.g.Sym ⊤ R.aux x 1 1 :=
    ⟨h.uc, fun w hw m => (h.bound w hw m).of_ordinary⟩
  exact h'.cost fun _ => by dominance! only [step_nn R]

lemma std_band (R : Region) (j : Shape) :
    (View.all K _).Band 0 (step R) (2 * step R) (std R j) := by
  refine View.Band.congr ((View.band_zero_all (step_nn R)).mpr fun x => ?_)
    ((rep R j).mono fun h => h.symm)
  exact wave_sym R j (step_nn R) ((actual_band R).all_sym (step_nn R) x)
    (aux_sym R x) (adm R K x)

variable {d r : ℝ}

lemma quiet_std (R : Region) (j : Shape)
    (hk : K.Powers r k) (hd : 2 * step R ≤ r * d) :
    Quiet k d (std R j) := by
  intro w x
  exact hk.bd.mpr ((View.bd_all.mp ((std_band R j).jet w) x).mono (by
    rw [Nat.sub_zero]
    price only [step_nn R, hd]))

def xr := Ep.a * Epoch.big 19320000

omit env in
lemma powers_X : K.Powers xr xScale := KP.trans powers_xScale

lemma xr_room (s : Side) : 2*step s.region ≤ xr*slope := by
  have := Env.ladder
  refine le_trans ?_ (mul_le_mul_of_nonneg_left Env.slope_ok.le powers_X.pos.le)
  cases s <;> simp only [Side.region, step, xr] <;> price only

/-! ## Interior scales

The same (slow) scale can be used for the reconstruction grid and for
the EUltra argument. In Outer we use a much faster grid for tiles but
keep the slow reconstruction grid.
-/

def slow := Epoch.tiny 3500000
def fast := Epoch.big 400000
def slowScale := K.power slow (Epoch.tiny_pos _)
def fastScale := K.power fast (Epoch.big_pos _)

omit env in
lemma kpSlow : K.Powers slow slowScale := K.powers _ _

omit env in
lemma kpFast : K.Powers fast fastScale := K.powers _ _

/-- Smallness only through first derivatives needed for the rays;
here we record enough for the low-order energy constants too. -/
def Touch (R : Region) (j : Shape) (k : Scale) (G : ℋ (Medium j.Idx)) : Prop :=
  ∀ (w : List (Fin 4)), w.length ≤ 5 → ∀ x : ℋ (X 4),
    k.Bd (-5000) (pds w G x - pds w (std R j) x)

variable {G : ℋ (Medium j.Idx)}

omit env in
lemma touch_eq (h : Ev (G = std R j)) : Touch R j k G := by
  intro w _ x
  refine Scale.Bd.zero.congr ?_
  evt [h]
  rw [h, sub_self]

omit env in
lemma Touch.prin (h : Touch R j k G) (x : ℋ (X 4)) :
    k.Bd (-5000) ((G x).p - (std R j x).p) :=
  (h [] (Nat.zero_le _) x).mono_left (Ev.all (le_max_left ..))

lemma Touch.subhyper (h : Touch R j k G)
    (hs : Ev (∀ z i j, (G z).p.c i j = (G z).p.c j i)) :
    SubHyper k G := by
  have c := canonical R j k
  refine bounds_of_gap hs (fun x => bd_close (c.small x) (h.prin x) (by norm_num)) (fun x => ?_)
  exact (c.Gap x).close (by norm_num) ((c.small x).mono (by norm_num))
    ((h.prin x).mono (by norm_num))

lemma room_I : 2*step .interior ≤ slow*slope := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left Env.slope_ok.le kpSlow.pos.le)
  have := Env.ladder
  simp only [step]
  price only

lemma calm (h : Touch .interior j slowScale G) (hs : SubHyper slowScale G) :
    Calm slowScale Set.univ G := by
  refine ⟨hs.wave, fun x _ => (hs.Gap x).mono (by norm_num), fun x _ w hw => ?_⟩
  have q := quiet_std .interior j kpSlow room_I
  simp only [SM.derivs_apply]
  exact bd_close ((q w x).mono (by price only [hw, slope_le_small])) (h w hw x) (by norm_num)

lemma close_fast (h : Close j G) :
    Touch .interior j fastScale G ∧ Quiet fastScale slope G := by
  have := Env.ladder
  have d (w : List (Fin 4)) (x : ℋ (X 4)) :
      K.Bd (-Epoch.big 1000000 + w.length * 100) (pds w G x - pds w (std .interior j) x) := by
    have d := View.bd_all.mp (h.band.jet w) x
    simp only [← SM.derivs_apply, map_sub, Nat.sub_zero] at d ⊢
    exact d.mono (by price only)
  have u : 100 ≤ fast*slope :=
    le_trans (by price only) (mul_le_mul_of_nonneg_left Env.slope_ok.le kpFast.pos.le)
  have room : 2 * step .interior ≤ fast*slope := by simp only [step]; price only [u]
  constructor
  · exact fun w hw x => kpFast.bd.mpr ((d w x).mono (by price only [hw]))
  · intro w x
    have q := kpFast.bd.mp (quiet_std .interior j kpFast room w x)
    exact kpFast.bd.mpr (bd_close q (d w x) (by price only [u]))

/-! ## Interior setup -/

open Ep (work rimDelta)

def outlet [Cur] : St ℝ :=
  SM.bundle Ep.radial - SM.const (20*rimDelta)

def frame [Cur] {ι : Type} [Fintype ι] (g : Medium ι) : Setup ι :=
  ⟨g, outlet, SM.const 1⟩

lemma radial :
    Ev ((SM.bundle Ep.radial : St ℝ).val = Ep.radial) := by
  obtain ⟨C, h⟩ := Env.rims.point
  evt [h]
  exact SM.bundle_eq (contDiff_iff_contDiffAt.mpr fun x => h.reg x trivial) h.space

lemma outlet_eq :
    Ev (outlet.val = fun z => Ep.radial z - 20*rimDelta) := by
  evt [radial] with h
  exact funext fun z => congrArg (· - 20*rimDelta) (congrFun h z)

lemma delta_mag (kp : K.Powers r k) : k.Mag 0 rimDelta :=
  kp.mag.mpr (by rw [mul_zero]; exact Env.rims.deltaMag)

omit env [Epoch] in
lemma quiet_const {c : ℋ ℝ} (h : k.Bd 0 c) : Quiet k slope (SM.const c) := by
  intro w x
  have d := View.Band.const (E := X 4) (x := 0) (n := 0) h
  exact (View.bd_all.mp (d.jet w) x).mono (by price only [slope_pos])

lemma quiet_out (kp : K.Powers r k) : Quiet k slope outlet := by
  intro w x
  have d : k.Bd 0 (20*rimDelta) := by dominance only [delta_mag kp]
  have hd := quiet_const d w x
  have a : K.Bd 0 (pds w (SM.bundle Ep.radial : St ℝ) x) :=
    (Env.rims.derivatives w x).congr (by evt [radial] with h; rw [h])
  simp only [outlet, ← SM.derivs_apply, map_sub] at a hd ⊢
  exact (kp.bd.mpr (a.mono (by price only [kp.pos, slope_pos]))).sub hd

lemma delta_small : Ev (rimDelta ≤ 0.01) :=
  Env.rims.deltaCv.eventually (ge_mem_nhds (by norm_num))

lemma margin_room (kp : K.Powers r k) : Ev (margin k.val ≤ rimDelta) := by
  unfold margin
  dominance only [delta_mag kp, Env.rims.deltaPos]

lemma to_work : Ev (∀ y, ‖X.tail y‖ ≤ π → outlet y ≤ rimDelta → y ∈ work 21) := by
  obtain ⟨C, h⟩ := Env.rims.point
  evt [outlet_eq, delta_small, h] with eq sm h
  intro y hy hw
  rw [eq] at hw
  refine ⟨?_, by price only [hw]⟩
  change rad y ≤ 1
  by_contra! hn
  have := h.outer y hy hn.le
  price only [this, hw, sm]

omit env [Epoch] in
lemma folded (u : St E) (y : X 4) : u (Ep.foldX y) = u y := by
  obtain ⟨i, h⟩ := Ep.foldX_repr y
  rw [h]
  exact u.per _ _

/-- Outlet gives work 20; an extra collar covers `work lipLevel`. -/
lemma houses (G : ℋ (Medium j.Idx)) : Houses slowScale (frame G) := by
  unfold frame
  constructor
  · evt [to_work, outlet_eq, Env.rims.deltaPos] with work eq pos
    intro y hy
    have hf : outlet (Ep.foldX y) < 0 := (folded _ _).trans_lt hy
    obtain ⟨i, h⟩ := Ep.foldX_repr y
    refine ⟨i, ?_⟩
    change y + X.cons 0 (Torus.step i) ∈ _
    rw [← h]
    refine ⟨(work _ (Ep.foldX_norm _) (hf.trans pos).le).1, ?_⟩
    rw [eq] at hf
    exact (sub_neg.mp hf).le
  · -- Dense on each slice by strict radial derivative at the rim.
    obtain ⟨C, h⟩ := Env.rims.point
    evt [h, outlet_eq] with h eq
    intro t y hy
    change y ∈ closure {x | outlet (X.cons t x) < 0}
    rw [eq]
    apply mem_closure_iff_frequently.mpr
    simp only [Set.mem_ofPred_eq, sub_neg]
    intro nh
    have nh' := nh.mono fun _ hz => not_lt.mp hz
    have hp := h.slope _ hy.1 ((show 0.1 * rimDelta ≤ 20 * rimDelta by
      price only [h.delta]).trans nh'.self_of_nhds)
    refine ((inv_pos.mpr (zero_lt_one.trans_le h.one_le)).trans_le hp).ne' ?_
    -- Restrict to a spatial line: slope must vanish by local minimality.
    have v := hasDerivAt_affine y (ang (X.tail (X.cons t y))) 0
    have d := ((h.reg (X.cons t y) trivial).diff le_top).along_path
      ((hasDerivAt_const _ t).xcons v) (by simp)
    refine IsLocalMin.hasDerivAt_eq_zero ?_ d
    have l := v.continuousAt.tendsto
    simp only [zero_smul, add_zero] at l
    refine (l.eventually nh').mono fun _ hz => ?_
    simpa using hy.2.trans hz
  · have := Env.ladder
    have h : Ev (K.val ^ (-0.0005:ℝ) * rimDelta ≤ K.val ^ (slow * (-2:ℝ))) := by
      dominance only [Env.rims.deltaMag]
    evt [h, outlet_eq] with h eq
    intro y hy
    change outlet y ≤ _
    rw [eq, kpSlow.pow]
    have hw := hy.2
    unfold lipLevel at hw
    price only [hw, h]

lemma fits (kp : K.Powers r k) (G : ℋ (Medium j.Idx)) : Ev (Fits k.val (frame G)) := by
  evt [to_work, margin_room kp, delta_small] with work m d
  intro t x h hx
  have hu := (work _ (by simpa using hx) (h.1.trans m)).1
  change len (X.tail _) ≤ 1 at hu
  rw [X.tail_cons] at hu
  exact (norm_le_len x).trans (hu.trans (by price only [m, d, Real.two_le_pi]))

lemma buffer_I (kp : K.Powers r k) (G : ℋ (Medium j.Idx)) :
    Ev (∀ p, Tiles.Buffer k.val (frame G) p → p ∈ work 58) := by
  obtain ⟨C, h⟩ := Env.rims.point
  have hc : 0 < C := zero_lt_one.trans_le (Ev.const_iff.mp (h.mono fun h => h.one_le))
  have sm : Ev (k.val ^ (-2:ℝ) ≤ (58-21)*rimDelta/C) := by
    dominance only [delta_mag kp, Env.rims.deltaPos, hc, (show 0 < (58:ℝ)-21 by norm_num)]
  evt [sm, h, to_work, margin_room kp] with sm h work m
  rintro p ⟨y, ⟨-, hy, zone⟩, hd⟩
  have hw := work y.pt (by simpa [Scan.Node.pt, Ray.event] using hy) (zone.1.trans m)
  exact interior_subset ((h.work _ (by constructor <;> norm_num)).margin 58
    (by constructor <;> norm_num) (by norm_num) y.pt hw (hd.trans sm))

lemma station_near {C : ℝ} (hc : 0 < C) :
    Ev (∀ y ∈ work 60,
      dist (tensor Region.interior.actual y) (Ep.station.G .inner y) ≤ rimDelta / C) := by
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  have h := Env.nominal.close.of_val y hy
  have lt : Ev (‖(Ep.gStar - Ep.station.g .inner) y‖ ≤ rimDelta / C) := by
    dominance only [h, hc, Ep.a_pos, Env.rims.deltaMag, Env.rims.deltaPos]
  evt [lt]
  rw [dist_eq_norm]
  refine le_trans ?_ lt
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  exact norm_le_pi_norm ((Ep.gStar - Ep.station.g .inner) y) s(i, j)

/-- The outlet is outgoing for the canonical medium, with slack. -/
lemma clearance (kp : K.Powers r k) (j : Shape) :
    Ev (∀ y, ‖X.tail y‖ ≤ π → |outlet y| ≤ margin k.val →
      2*margin k.val ≤ rise (std .interior j) outlet y) := by
  obtain ⟨C, h⟩ := Env.rims.point
  have hc : 0 < C := zero_lt_one.trans_le (Ev.const_iff.mp (h.mono fun h => h.one_le))
  have m : Ev (2*margin k.val * C ≤ rimDelta) := by
    unfold margin
    dominance only [delta_mag kp, Env.rims.deltaPos]
  evt [h, m, to_work, outlet_eq, margin_room kp, station_near hc,
    (temper .interior).actual.temporal, principal .interior j] with h m proj eq md near ht hp
  intro y hy hw
  obtain ⟨v, v0, hf, e⟩ := rise_eq (ht y) (hp y) outlet
  have hy' := proj y hy ((abs_le.mp hw).2.trans md)
  have w60 : y ∈ work 60 :=
    ⟨hy'.1, hy'.2.trans (by price only [h.delta])⟩
  rw [e, eq, fderiv_sub_const]
  rw [eq] at hw
  have hd : rimDelta ≤ Ep.radial y := by price only [hw, md, h.delta]
  exact le_trans ((le_div_iff₀ hc).mpr (m.trans hd))
    (h.speed y w60.1 (by price only [hd, h.delta]) _ (near y w60) (ht y) v v0 hf)

omit env in
lemma rise_fold [Cur] (G : Medium j.Idx) (y : X 4) :
    rise G outlet (Ep.foldX y) = rise G outlet y := by
  simp only [rise, ← SM.deriv_apply, folded]

lemma soft (kp : K.Powers r k) : Ultra.Soft k outlet :=
  (quiet_out kp).soft (by price only [slope_le_small])

lemma barrier (kp : K.Powers r k) (h : Touch .interior j k G)
    (hs : SubHyper k G) : Ev (Barrier k.val G outlet) := by
  refine Ev.forall_iff.mpr fun y => ?_
  have r := diff_root le_rfl (hs.small y) ((canonical .interior j k).small y)
    (by norm_num) (h.prin y) ((soft kp).space y) false
  have hr : k.Bd (-1) (rise G outlet y - rise (std .interior j) outlet y) :=
    (r.mono (by norm_num)).congr (Ev.all (add_sub_add_left_eq_sub ..).symm)
  have hm : Ev (|rise G outlet y - rise (std .interior j) outlet y| ≤ margin k.val) := by
    unfold margin
    dominance only [hr]
  evt [hm, clearance kp j] with hm cl
  intro hw
  have hm' := cl _ (Ep.foldX_norm y) (by rw [folded]; exact hw)
  rw [rise_fold] at hm'
  price only [hm', hm]

/-! ## Exterior buffer -/

lemma X_room (s : Side) :
    Ev (∀ y ∈ Ep.vacZoneX s, ∀ p, dist p y ≤ xScale.val ^ (-2:ℝ) →
      p ∈ Ep.zoneX s 0.8 Ep.macroX) := by
  obtain ⟨C, hc, h⟩ := Env.markers.point
  obtain ⟨mc, mm, mp⟩ := Env.climate.aperture
  have hw : Ev (Ep.widthX ≤ Ep.macroX/2) := by
    unfold Ep.widthX
    have hv : 0 < Ep.υX := Epoch.tiny_pos _
    dominance only [mm, mp, hv]
  have ms : Ev (Ep.macroX ≤ 0.01) := mc.eventually (ge_mem_nhds (by norm_num))
  have xm : xScale.Mag 0 Ep.macroX :=
    powers_xScale.mag.mpr (by rw [mul_zero]; exact mm)
  have small : Ev (xScale.val ^ (-2:ℝ) ≤ 1) := by dominance only
  have post : Ev (C*xScale.val ^ (-2:ℝ) ≤ Ep.macroX/2) := by
    dominance only [xm, mp]
  have start : Ev ((C/rimDelta)*xScale.val ^ (-2:ℝ) ≤ 1/2) := by
    dominance only [delta_mag powers_X]
  evt [h, hw, ms, small, post, start]
  rintro y ⟨hy, sy, py⟩ p hd
  have yn : ‖X.tail y‖ ≤ 1 := (norm_le_len _).trans hy
  have pn : ‖X.tail p‖ ≤ π := by
    have d : ‖X.tail p - X.tail y‖ ≤ dist p y := by
      simpa [dist_eq_norm] using X.norm_tail_le (p-y)
    have d' : ‖X.tail p‖ - ‖X.tail y‖ ≤ dist p y := (norm_sub_norm_le ..).trans d
    price only [d', yn, hd, small, Real.two_le_pi]
  have hc0 := zero_lt_one.trans_le hc
  have sp : 0.8 ≤ Ep.startX s p := by
    price only [h.start_dist s p y, sy, hd, start, hc0, h.delta_pos]
  have pp : Ep.postX s p ≤ Ep.macroX := by
    price only [h.post_dist s p y, py, hw, hd, post, hc0]
  exact ⟨(h.fits s p pn (by price only [sp]) (pp.trans ms)).trans (by norm_num), sp, pp⟩

/-! ## Geometry for rays -/

/-- Scanner domain. -/
def field [Cur] : Region → Set (X 4)
  | .interior => work 58
  | .annulus => annulus.safe
  | .exterior => exterior.safe

lemma field_chamber (R) : Ev (field R ⊆ R.chamber) := by
  evt [Env.rims.deltaPos] with h
  cases R with
  | interior =>
    rintro p ⟨hp, hw⟩
    exact ⟨hp, hw.trans (by price only [h])⟩
  | annulus =>
    rintro p ⟨hp, hw, _⟩
    exact ⟨hp, le_trans (by norm_num) hw⟩
  | exterior => exact fun p hp => hp.1

omit env in
lemma chamber_tube [Cur] (R : Region) : R.chamber ⊆ tube 1 := by
  cases R with
  | exterior => exact Set.Subset.rfl
  | _ => exact fun p hp => hp.1

/-- Hypotheses needed for rays. -/
structure Site (R : Region) (j : Shape) (k : Scale) (r : ℝ) (S : ℋ (Setup j.Idx)) : Prop where
  mild : Mild k slope S
  touch : Touch R j k S.base
  power : K.Powers r k
  room : 2*step R ≤ r*slope
  buffer : Ev (∀ p, Tiles.Buffer k.val S p → p ∈ field R)

variable {S : ℋ (Setup j.Idx)}

lemma quiet_X (s : Side) (j) : Quiet xScale slope (std s.region j) :=
  quiet_std _ _ powers_X (xr_room s)

open Ep (κ)

def toll_time := 2.06 * Ep.b

/-- Lane constants. In the interior the toll covers time available
in the wire; the sharp criterion is met too. -/
def lane (r : ℝ) : Region → Lane
  | .interior => ⟨2, -κ, max 0 (κ*toll_time/r), le_max_left _ _⟩
  | _ => xLane

def strict : Region → Bool
  | .interior => true
  | _ => false

lemma rate_X (s) : xLane.rate (Ep.nX s) < 0 := by
  have := Env.ladder
  cases s <;> simp only [xLane, Lane.rate, Ep.nX] <;> price only

/-! ## Ray price -/

open Real (exp log)

/-- Log price at scale `K`. -/
abbrev Ln (a : ℝ) (u : ℋ ℝ) := K.Mag a (exp u)

omit [Epoch] env in
lemma duration {u : ℋ ℝ} (kp : K.Powers r k) (h0 : Ev (0 ≤ u))
    (h : ∃ W : ℝ, Ev (u ≤ W * log k.val)) :
    K.Bd 0 u ∧ ∃ T, Ln T u := by
  obtain ⟨W, h⟩ := h
  have d : ordinary.Dom u (log k.val) := by dominance only [h0, h]
  obtain ⟨t, m⟩ := Scale.exists_mag_exp.mpr d
  have e : k.Bd 0 u := by dominance only [d, k.log_mag]
  exact ⟨by simpa only [mul_zero] using kp.bd.mp e, _, kp.mag.mp m⟩

lemma temporal (R : Region) :
    Ev (∀ p, TemporalAt ⊤ (tensor R.actual) p) := by
  evt [(temper R).actual.temporal, (temper R).actual.smooth] with ht hs
  intro p
  refine ⟨?_, Filter.Eventually.of_forall ht⟩
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    contDiffAt_pi.mp (hs p trivial) s(i, j)

/-- The potential on each block. We use the scale potential
plus a fixed buffer rate of 1/4, plus the appropriate frequency weight. -/
def potential [Cur] (R : Region) (j : Shape) (b : Tiles.Block) (x : Scan.Node) :=
  (Shape.red.rate R + 1/4) * x.t - log (R.rho x.pt) + Action.power j b * x.lf

/-- Remaining claim: infinitesimal action. -/
def Beats :=
  ∀ R (j : Shape) k r (S : ℋ (Setup j.Idx)), Site R j k r S →
    (∀ z : ℋ Scan.Node, Ev (Tiles.Legal k.val S z) →
      k.Bd (-20) (Tiles.rz z.freq⁻¹ (Tiles.speed S z -
        (1, Ray.rhs (tensor R.actual) 0 z.t z.z)))) ∧
    ∃ F : ℋ (Tiles.Heart j.Idx), Tiles.HeartOk k S F ∧ Ev (F.pot = potential R j)

lemma rho (R : Region) (x : ℋ (X 4)) : Ln 0 (log (R.rho x)) := by
  obtain ⟨c, c0, h⟩ := (temper R).rho_pos
  have hl : Ev (c ≤ R.rho x) := h.mono fun h => h x
  have he : Ev (exp (log (R.rho x)) = R.rho x) :=
    hl.mono fun h => Real.exp_log (c0.trans_le h)
  unfold Ln
  dominance only [c0, hl, he, ((temper R).rho.low x).val]

variable {z w : ℋ Scan.Node} {T m : ℝ}

lemma pot_ln (R : Region) (j : Shape) (i : Tiles.Block)
    (ht : Ln T (w.t - z.t)) (hf : Ln m (w.lf - z.lf)) :
    Ln ((Shape.red.rate R + 1/4) * T + Action.power j i * m)
      (potential R j i w - potential R j i z) := by
  have h := ((ht.exp_mul (Shape.red.rate R + 1/4)).exp_sub
    ((rho R w.pt).exp_sub (rho R z.pt))).exp_add (hf.exp_mul (Action.power j i))
  simp only [sub_zero] at h
  exact h.congr (Ev.all (congrArg exp (by unfold potential; ring)))

/-- With duration controlled, scanner reach on a path of the tile argument. -/
lemma path (s : Site R j k r S) (beats : Beats)
    (h : Tiles.Leads k S z w) (dur : K.Bd 0 (w.t-z.t)) :
    Scan.PReach R.scene z w := by
  have := Env.scanner
  have ht : Ev (∀ p ∈ field R, TemporalAt 1 (tensor R.actual) p) := by
    evt [temporal R] with h
    exact fun p _ => ⟨(h p).smooth.lower le_top, (h p).eventually_temporal⟩
  have hf := h.fine (s.mild.mono slope_le_small) ht s.buffer (beats R j k r S s).1
  have hm := s.power.bd.mp (k.pow_mag (-10)).bd
  have room : 2*step R ≤ r*1e-12 :=
    s.room.trans (mul_le_mul_of_nonneg_left slope_le_small s.power.pos.le)
  have small (step_eq : step R = Ep.a*5) : Ep.H.Bd (-1000) (k.val ^ (-10:ℝ)) :=
    KP.bd.mpr <| hm.mono (by price only [step_eq, room, s.power.pos])
  cases R with
  | interior =>
    exact Scan.Scanner.interior hf (hm.mono
      (by simp only [step] at room; price only [room, s.power.pos])) dur
  | annulus => exact Scan.Scanner.exterior (s := .inner) hf (small rfl) dur
  | exterior => exact Scan.Scanner.exterior (s := .outer) hf (small rfl) dur

lemma rates (h : Scan.PReach R.scene z w) (ht : Ln T (w.t-z.t))
    (hr : 0 < r) :
    ∃ m, K.Mag m (w.freq/z.freq) ∧
      m ≤ (lane r R).freq * T + r*(lane r R).toll ∧
      (strict R = true → m ≤ 0) ∧
      ∀ b : ℝ, |b| ≤ 2 →
        (Shape.red.rate R + 1/4)*T + b*m ≤ (lane r R).diagonal*T := by
  have := Env.rates
  have := Env.ladder
  have hn := h.duration ht
  cases R with
  | interior =>
    obtain ⟨m, mag, lo, hi⟩ := Scan.Rates.interior h ht
    have nn : m ≤ 0 :=
      hi.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Ep.κ_pos.le) (le_max_left ..))
    refine ⟨m, mag, ?_, fun _ => nn, fun b hb => ?_⟩
    · simp only [lane]
      have href : κ*toll_time ≤ r*max 0 (κ*toll_time/r) :=
        (div_le_iff₀' hr).mp (le_max_right ..)
      have hi' : m ≤ -κ * (T - toll_time) :=
        hi.trans (mul_le_mul_of_nonpos_left (le_max_right ..) (neg_nonpos.mpr Ep.κ_pos.le))
      price only [hi', href]
    · simp only [Shape.rate, lane]
      have lo' : (-0.1)*T ≤ m := le_trans
        (mul_le_mul_of_nonneg_right (by price only) hn) lo
      price only [nn, lo', hb]
  | annulus =>
    obtain ⟨hm, mag⟩ := Scan.Rates.annulus h
    obtain rfl : T = 0 := Scale.Mag.unique ht hm
    exact ⟨0, mag, by simp [lane, xLane], fun _ => le_rfl, fun _ _ => by simp⟩
  | exterior =>
    obtain ⟨l, hl, u, hu, p⟩ := Scan.Rates.exterior
    obtain ⟨m, mag, lo, hi⟩ := p h ht
    have nn : 0 ≤ m := (mul_nonneg (by price only [hl]) hn).trans lo
    refine ⟨m, mag, ?_, by simp [strict], fun b hb => ?_⟩
    · simp only [lane, xLane, mul_zero, add_zero]
      exact hi.trans (mul_le_mul_of_nonneg_right (by price only [hu]) hn)
    · simp only [Shape.rate, lane, xLane]
      have hi' : m ≤ 0.1*T := hi.trans
        (mul_le_mul_of_nonneg_right (by price only [hu]) hn)
      price only [nn, hi', hb]

lemma traced (beats : Beats) (site : Site R j k r S) : Rays k S (lane r R) (strict R) := by
  obtain ⟨F, heart, pot⟩ := (beats R j k r S site).2
  apply Tiles.rays_of_heart (site.mild.mono slope_le_small) heart
  intro z w h
  obtain ⟨dur, T, ht⟩ := duration site.power (h.forward.mono fun h => sub_nonneg.mpr h) h.dur
  obtain ⟨m, mag, fh, sh, diag⟩ := rates (path site beats h dur) ht site.power.pos
  have hf : Ln m (w.lf-z.lf) :=
    (Scan.mag_freq_iff (h.left.mono fun h => h.1) (h.right.mono fun h => h.1)).mp mag
  refine ⟨fun i => ?_, ?_, fun strict => ?_⟩
  · have d := (pot_ln R j i ht hf).exp_sub (ht.exp_mul (lane r R).diagonal)
    have hi := diag _ (show |Action.power j i| ≤ 2 by
      unfold Action.power; split <;> norm_num)
    refine site.power.bd.mpr
      ((d.bd.mono (by price only [hi, site.power.pos])).congr ?_)
    evt [pot]
    rw [pot]
  · exact site.power.bd.mpr ((hf.exp_sub (ht.exp_mul (lane r R).freq)).bd.mono
      (by price only [fh, site.power.pos]))
  · exact site.power.bd.mpr (hf.bd.mono (by simpa using sh strict))

/-! ## Conclusions -/

def High (n : ℕ) := 10 ≤ n ∧ 2 + n * -κ < 0

omit env in
lemma exists_high : ∃ n₀, ∀ n ≥ n₀, High n := by
  obtain ⟨n, h⟩ := exists_nat_gt (2/κ)
  have hn := (div_lt_iff₀ Ep.κ_pos).mp h
  exact ⟨max 10 n, fun m hm => ⟨(le_max_left ..).trans hm, by
    price only [(show n ≤ m from (le_max_right ..).trans hm), Ep.κ_pos, hn]⟩⟩

lemma ticket (beats : Beats)
    (kp : K.Powers r k) (hr : slow ≤ r)
    (q : Quiet k slope G)
    (tk : Touch .interior j k G)
    (sym : Ev (∀ z i j, (G z).p.c i j = (G z).p.c j i))
    {n} (hn : High n) : Ticket k slowScale (frame G) (lane r .interior) n := by
  have ts : Touch .interior j slowScale G := fun w hw x =>
    kpSlow.bd.mpr ((kp.bd.mp (tk w hw x)).mono (by price only [hr]))
  have hk := tk.subhyper sym
  have hs := ts.subhyper sym
  have m : Mild k slope (frame G) :=
    ⟨hk.mono slope_pos.le, q, quiet_out kp, quiet_const (k.const_bd 1), fits kp G⟩
  have site : Site .interior j k r (frame G) :=
    ⟨m, tk, kp, room_I.trans (mul_le_mul_of_nonneg_right hr slope_pos.le), buffer_I kp G⟩
  refine ⟨m, hk, traced beats site, ?_, ?_, calm ts hs, barrier kpSlow ts hs,
    soft kpSlow, hn.1, hn.2⟩
  · exact (barrier kp tk hk).mono fun h => ⟨h, fun _ => le_rfl⟩
  · refine Ev.all ?_
    intro _
    rw [kpSlow.eq, kp.eq]
    exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le hr

lemma reconstructs (beats : Beats) (h : Close j G) {n} (hn : High n) {x : ℝ} (hx : cap ≤ x) :
    Reconstructs G n threshold x := by
  have := Env.ladder
  have sf : slow ≤ fast := by price only
  obtain ⟨tk, q⟩ := close_fast h
  have ticket' := ticket beats kpFast sf q tk h.symm hn
  intro t P u f g adm
  refine ticket'.reconstructs kpFast (houses G) Env.rims (le_trans ?_ hx) adm
  refine le_trans (mul_le_mul_of_nonneg_left Env.cost_ok.le kpFast.pos.le) ?_
  price only

lemma preserves (beats : Beats) (j : Shape) : Preserves Ep.eps0
    (Twin.single (E := ℝ) (j.wave Region.interior.frozen Region.interior.actual)) := by
  have := Env.ladder
  obtain ⟨n, hn⟩ := exists_high
  have tk : Touch .interior j slowScale (std .interior j) := touch_eq (Ev.all rfl)
  have sym := (canonical .interior j slowScale).wave
  have t := ticket beats kpSlow le_rfl (quiet_std _ _ kpSlow room_I) tk
    (sym.mono fun h z => (h z).1) (hn n le_rfl)
  have hc : slow*cost ≤ Ep.eps0 :=
    le_trans (mul_le_mul_of_nonneg_left Env.cost_ok.le kpSlow.pos.le) (by price only)
  intro d hd x y u hx hu hf
  refine t.preserves kpSlow (houses _) Env.rims hc hd hx hu (hf.congr ?_)
  evt [rep .interior j] with eq
  rw [← eq]; rfl

lemma rays_X (beats : Beats) {s : Side}
    (h : Ev (S.base = std s.region j))
    (hz : Ev (∀ t x, ‖x‖ ≤ π → X.cons t x ∈ Zone xScale.val S →
      X.cons t x ∈ Ep.vacZoneX s))
    (m : Mild xScale slope S) :
    Rays xScale S xLane false := by
  have site : Site s.region j xScale xr S := by
    refine ⟨m, touch_eq h, powers_X, xr_room s, ?_⟩
    evt [hz, X_room s] with hz room
    rintro p ⟨y, ⟨-, hy, zone⟩, hd⟩
    have := room y.pt (hz _ _ hy zone) p hd
    cases s <;> exact this
  have q := traced beats site
  cases s <;> exact q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Install
