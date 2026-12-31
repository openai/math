module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorKit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.TaylorCost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand -- internal

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccelOp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

-- internal

/-!
# Constraint recovery (EXVac)

`vacuumX`: vacuum accuracy for the approximate continuation,
through the station horizon and a little beyond.

Set up the sequence of improving representatives in a fixed ribbon
class. Comparing one iterate with its successor only needs the host
operator, not estimates for the original constraint operator outside
the pre zone. Once all fields have a fixed cap, value comparisons suffice:
regularity of the zones allows renewal, regaining derivatives without
deeper order and slope budgets at each step. Thus each step costs just a
fixed exponent in the error. We then cross the horizon using special
directional regularity of the profiles.

After introducing notation we give:

1. `bianchi`: constraint wave equation residual (stable form).
2. `left_inv`, `substitute`: removing slow errors by solving,
   remaining errors by a left estimate.
3. `successor`: thus we gain in the representative. Iterate.
4. `after`: through the horizon layer.
5. Transfer between charts; conclusion.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Price Tactic.Generic
open Cyl

-- begin internal

namespace EX
open scoped Dominance Epoch

open scoped Accelerate FastAdditive Topology
open ER Filter Set Gauge Fourth.Twin

open EX.Kit

open ER.Inp in
/-- Additional Taylor budgets. -/
class Fees [Epoch] : Prop where
  wave : Cheap (X 4) cCoeff
  div : Cheap (X 4) divForm

open ER.Inp in
theorem Fees.usually : Usually Fees := by
  generic e =>
    exact ⟨demand% cheap (X 4) vreg_cCoeff, demand% cheap (X 4) vreg_divForm⟩

epoch_bundle CorData where
  ratio := qRatioX_band
  band := corX_band
  extend := corX_add_slow
  initial := corX_initial
  gain := corX_gain
  crossing := crossingX

/-! ## The pre problem -/

variable [Epoch]

def toll := Epoch.big 19350000
def trifle := Epoch.tiny 26200000

/-- Pre zone; larger `l` means smaller pre zone (further from horizon). -/
def pre [Cur] (s : Side) (l : ℝ) := zoneX s 0.8 (-l * widthX)

/-- Constraint violation at actual field; we show this is small. -/
def cst [Cur] (s : Side) := s.region.frozen.C (gX s)

-- Constraint wave operators.

def hostQ [Cur] (s : Side) := s.region.frozen.cF s.region.host
def realQ [Cur] (s : Side) := s.region.frozen.cF (gX s)

/-- Value bound on pre. -/
def preBd (s : Side) (l d : ℝ) (v : ℋ VecF) :=
  ∀ x : ℋ (X 4), Ev (x ∈ pre s l) → H.Bd d (v x)

/-- A field we can use in left estimates. -/
structure Probe (s : Side) (a : ℝ) (v : ℋ VecF) : Prop where
  per : Ev (PerX Δ v ∧ StartsX s a v)
  cap : (View.all H _).Cap 5 v

/-- We have a representative `v` in class `CorX` (size `c`),
to accuracy `d` on pre through level `l`. -/
def Image (s : Side) (a b c l d : ℝ) :=
  ∃ v : ℋ VecF, CorX s a b c v ∧ preBd s l d (v - cst s)

/-- Required value estimate near inlet in order to start. -/
def Incoming (s : Side) (d : ℝ) :=
  ∀ x : ℋ (X 4), Ev (x ∈ pre s 1 ∧ startX s x ≤ 1.45) → H.Bd d (cst s x)

variable {s : Side}

theorem pre_mono [Cur] {l l' : ℝ} (h : l ≤ l') :
    pre s l' ⊆ pre s l :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans (by price only [h, width_pos])⟩

theorem pre_safe [Kit] {l : ℝ} (hl : 1 ≤ l) :
    (View.of H (pre s l)).Sub (View.of H (zoneX s 0.8 macroX)) :=
  safe le_rfl (Ev.all (by intro; price only [hl, width_pos]))

theorem pre_reg [Kit] (l : ℝ) :
    (View.of H (pre s l)).Reg 5 :=
  (markers.zone s 0.8 _ (Ev.all ⟨by norm_num, by norm_num⟩) (by
    simpa using width_cv.const_mul (-l))).mono (by norm_num)

theorem pre_inside [Kit] {l : ℝ} (hl : 1 ≤ l) :
    Ev (∀ x ∈ pre s l, tube 1 ∈ 𝓝 x) := by
  obtain ⟨_, _, h⟩ := markers.point
  evt [h]
  exact fun x hx => zone_inside h (by norm_num) (by price only [hl, width_pos]) hx

/-! ## Bianchi estimate -/

section
open ER.Inp
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g : ℋ TenF} {p : ℋ Frozen}

theorem reg_cap {f : ℋ (X 4 → E)} {b : ℝ}
    (h : (View.all H _).Cap b f) (n : ℕ) :
    Ev (∀ x, CAt n f x) :=
  Ev.forall_iff.mpr fun x => h.uc x trivial n le_top

theorem Stock.band (h : Stock p g) {f : Inp ℝ → E} (hf : Cheap (X 4) f) :
    (View.all H _).Band 0 5 fee (fun x => f (p.input g x)) := by
  obtain ⟨n, t, b⟩ := hf.cost
  exact (t.band View.all_reg h.input (by norm_num)
    (fun x _ => h.well x)).grow b

theorem Stock.temporal (h : Stock p g) : Ev (∀ x, Temporal (unpack (g x))) :=
  Ev.forall_iff.mpr fun x => (h.health x).temporal

theorem Stock.cWave (h : Stock p g) [Fees] :
    (View.all H _).Band 0 5 fee (p.cWave g) :=
  h.band Fees.wave

theorem Stock.cF (h : Stock p g) {v : ℋ VecF} (hv : (View.all H _).Cap 5 v) :
    Ev (p.cF g v = single (p.cWave g) v) := by
  evt [h.temporal, reg_cap hv 2] with ht hreg
  exact funext fun x => p.cF_eq_acc (ht x) (hreg x)

theorem cst_cap [Kit] : (View.all H _).Cap 5 (cst s) := by
  simpa only [localC_eq, cst] using! ((actual_stock s).band cPrice).cap

theorem Stock.stress (h : Stock p g) {V : View H (X 4)} {c : ℝ}
    (hf : V.Low 1 c (p.F g)) : V.Low 1 (5+c) (p.stress g) := by
  have b : (View.all H _).Band 0 5 0 (unaccelOp ∘ g) := by
    apply (View.band_zero_all (by norm_num)).mpr
    intro x
    have s := h.field.all_sym (by norm_num) x
    simp only [Real.rpow_zero] at s ⊢
    obtain ⟨_, cv, ht⟩ := h.health x
    exact (CvJet.fixed (unaccelOp_cAt ht.1.det) cv).sym.of_ordinary.comp s.drift.fits_one
  refine (hf.apply (((b.trade 1).low.grow (by norm_num)).restrict View.bare_sub_all)).congr ?_
  evt [h.temporal] with ht
  funext x
  rw [p.F_eq_accel (ht x)]
  exact unaccel_accel (ht x) _

end

/-- Bianchi source: minus normalized divergence applied to stress residual. -/
def bill (p : Frozen) (g : TenF) : VecF :=
  fun x => - (p.input g x).divForm (p.stress g x, grad4 (p.stress g) x)

omit [Epoch] in
theorem capture {p : Frozen} {g : TenF} {x : X 4} {l : ScalF}
    (hg : CAt 3 g x) (ha : CAt 2 p.a x) (ht : Temporal (tensor g x)) (he : CAt 3 l x)
    (hz : Raw.z ∘ p.a =ᶠ[𝓝 x] grad4 l) (hl : p.lam = 0) (hf : p.f = 0) :
    bill p g x = p.cF g (p.C g) x := by
  rw [Frozen.bianchi (Λ := 0) hg ha ht.1.det he hz (by simp [hl]), hf, add_zero,
    bill, Inp.divForm_apply, neg_mul, neg_smul]
  rfl

theorem capture_pre [Kit] {l : ℝ} (hl : 1 ≤ l) :
    Ev (EqOn (bill s.region.frozen (gX s)) (realQ s (cst s)) (pre s l)) := by
  have hs := actual_smooth s
  have he := weather.temper s.region
  evt [hs.smooth, hs.temporal, he.aux.smooth, he.z, pre_inside (s := s) hl]
    with hg ht ha hz hpre
  intro x hx
  exact capture ((hg _ trivial).lower le_top) ((ha _ trivial).lower le_top) (ht x)
    ((ell_good 3 Δ).reg _ _ hx.1)
    (Eventually.mono (hpre x hx) (fun y hy => hz y hy)) rfl rfl

theorem Stock.bill [Fees] {p : ℋ Frozen} {g : ℋ TenF}
    (h : Stock p g) {c : ℝ} {V : View H (X 4)}
    (hf : V.Low 1 c (p.F g)) : V.Bd (fee+(5+c)) (bill p g) := by
  have s := h.stress hf
  have ds : V.Low 0 (5+c) (grad4 (p.stress g)) := .pi (fun i => s.pd i)
  exact (((s.lower (Nat.zero_le _)).prod ds).apply
    ((h.band Fees.div).low.restrict View.bare_sub_all)).neg.bd

/-- The constraint wave equation has small residual, even tested on
cap-bounded fields close in values to the constraint field. -/
theorem bianchi [Ladder] [Kit] [Fees]
    {l d : ℝ} (hl : 1 ≤ l) (hd : -(lowX : ℝ) ≤ d)
    {v : ℋ VecF} (hv : (View.all H _).Cap 5 v)
    (he : preBd s l d (v - cst s)) : preBd s l (d+toll) (realQ s v) := by
  have h := actual_stock s
  have hreg := pre_reg (s := s) l
  have bill := h.bill (((residue s).restrict (pre_safe hl)).lower (by price only))
  have hcst : (View.all H _).Cap 5 (cst s) := cst_cap
  have diff := hreg.renew_bd ((hv.sub hcst).restrict View.of_sub_all) (View.bd_of.mpr he)
  have err := diff.single (h.cWave.restrict View.bare_sub_all)
  intro x hx
  refine (((err.bd.of_val x hx).mono (by price only)).add
    ((bill.of_val x hx).mono (by price only [hd]))).congr ?_
  evt [hx, capture_pre (s := s) hl, h.cF hcst, h.cF hv, reg_cap hcst 2, reg_cap hv 2]
    with hx cap qc qv rc rv
  change single _ (v - cst s) x + _ = _
  rw [cap hx, single_sub _ (rv x) (rc x)]
  unfold realQ
  rw [qc, qv, sub_add_cancel]

/-! ## Left and right approximate inversion

The host operator is especially convenient as its coefficients have
regular bands *and* converge with many derivatives on a whole cylinder.
We can thus use a reference exact solver with fixed low losses there,
while freely estimating jets globally outside the cylinder or at
higher orders.

In the constraint iteration this supplies exactly the substitution
step: slow RHS errors can be removed by a slow correction; remaining
small errors can be converted to a value bound for the preimage by
uniqueness on pre zones, paying only a fixed exponent.
-/

open Wave (JetsCv LinearEq)

theorem cv_advance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (X 4)} {f g : ℋ (X 4 → E)} {u : X 4 → E} {n : ℕ} {c : ℝ}
    (hf : JetsCv n D f u) (hd : (View.of H D).Low n c (g-f)) (hc : c < 0) :
    JetsCv n D g u := by
  intro x hx y hy hxy
  have e : CvJet n (g-f) x (fun _ => 0) y := by
    refine ⟨hd.uc x hx, contDiffAt_const, fun w hw => ?_⟩
    rw [pds_zero]
    exact ((hd.jet _ (by exact_mod_cast hw)).of_val x hx).cv_of_neg hc
  simpa using e.add (hf x hx y hy hxy)

theorem match_host [Kit] (s : Side) :
    (View.of H (tube 1)).Low Fill.temperOrder (-0.03) (s.region.host - station.g s) := by
  simpa only [side_eq] using (weather.temper s.region).match_host

theorem temper_far [Ladder] : Fill.temperOrder ≤ Station.farLevel cfg := by
  change _ ≤ root/3
  have : 3 * Fill.temperOrder ≤ root := by price only
  omega

theorem region_host [Ladder] [Kit]
    (s : Side) {k : ℕ} (hk : k+2 ≤ Fill.temperOrder) :
    Host k s s.region.host := by
  have hkl : k+2 ≤ Station.farLevel cfg := hk.trans temper_far
  refine ⟨?_, (weather.temper s.region).host.periodic.mono (fun h => h.time), ?_⟩
  · have he : ((k+2 : ℕ) : ℕ∞) ≤ Station.farLevel cfg := by exact_mod_cast hkl
    simpa using cv_advance (station_jets atlas s he)
      ((match_host s).lower hk) (by norm_num)
  · refine Ev.forall_imp.mpr fun x hx => ?_
    have b : H.Bd (-0.03) (s.region.host x - station.g s x) := (match_host s).bd.of_val x hx
    exact (station_close b).mono (fun h => h.trans width_lo)

-- Anchor order then solver order.

abbrev gears := Epoch.num 26400000
abbrev reserve := Epoch.num 26300000

-- Coefficients of host operator.

def hostL [Cur] (s : Side) := s.region.frozen.cWave s.region.host

section
variable [Kit]

theorem host_period :
    Ev (PerX Δ (s.region.frozen.input s.region.host)) := by
  evt [region_per_data weather s.region, (weather.temper s.region).host.periodic] with hd hg
  exact per_input hd hg

theorem host_aux (k : ℕ∞) :
    JetsCv k (tube 1) s.region.frozen.a (fixed s).a := by
  intro x hx y hy cv
  have h := aux_cv atlas s k x hx y hy cv
  have u : UCAt k s.region.frozen.a x := fun _ _ =>
    (weather.temper s.region).aux.smooth.mono fun h => (h x trivial).lower le_top
  refine ⟨u, h.reg, fun w hw => (h.cv w hw).congr' ?_⟩
  evt [hx, weather.aux_x s, h.uc _ hw, u _ hw] with hx he h₁ h₂
  exact pds_eq_boundary (tube_thick zero_lt_one hx)
    (Eventually.mono self_mem_nhdsWithin (fun _ hz => (he hz).symm)) w h₁ h₂

variable [Ladder]

theorem host_stock (s : Side) :
    Stock s.region.frozen s.region.host :=
  ⟨((weather.host_x s).lower (Nat.zero_le _)).widen (by price only),
    level_data s, healthy (weather.temper s.region).host⟩

theorem host_op {v : ℋ VecF} (hv : (View.all H _).Cap 5 v) :
    Ev (hostQ s v = single (hostL s) v) :=
  (host_stock s).cF hv

omit [Kit] in
theorem gears_level : gears ≤ Station.farLevel cfg :=
  (show gears ≤ Fill.temperOrder by price only).trans temper_far

theorem host_anchor :
    Anchored gears s (hostL s) ((fixed s).cWave (flatStation.g s)) :=
  (region_host s (by price only)).c_wave atlas (by price only) gears_level
    (host_period.mono fun h => h.time) (host_aux _)

theorem host_exact (s : Side) : Exact reserve s (hostL s) :=
  host_anchor.exact_solver atlas markers (by price only) gears_level (by price only) (by price only)

end

/-! ### Left estimate -/

section

variable [Cur] {ι : Type} [Fintype ι] {L : LinearEq ι} {k : ℕ}
  {a l C : ℝ} {z : Field4 ι}

theorem left_kernel (hT : 0 < Δ) (mk : MarkerPointX C)
    (hc : Collar k s L)
    (hl : 1 ≤ l) (ha : 1 ≤ a)
    (hp : Periodic z Δ) (hs : StartsX s a z) (hr : ∀ x, CAt 2 z x)
    (he : ∀ x ∈ pre s l, ∀ᶠ y in 𝓝 x, single L z y = 0) :
    ∀ x ∈ pre s l, z x = 0 := by
  have cp : Continuous (postX s) :=
    continuous_iff_continuousAt.mpr fun x => (mk.post_reg s x trivial).continuousAt
  intro y hy
  refine silence hT L hp cp (mk.post s).time hy.1 ?_
  intro x hx hz le
  have hpost := le.trans hy.2.2
  have hv : 0.8 ≤ startX s x := by
    by_contra! hlt
    exact notMem_tsupport_iff_eventuallyEq.mpr (quiet_start mk hs (by price only [hlt, ha])) hz
  have hx' : x ∈ pre s l := ⟨hx, hv, hpost⟩
  have hh : ∀ᶠ v in 𝓝 x, Hom L z v := by
    filter_upwards [hc.hyper x hx, he x hx'] with v hyp eq
    exact ⟨hyp, hr v, eq⟩
  have clock := (hc.cone x hx).pre mk width_pos hx (by price only [hv])
    (by price only [hl, hpost, width_pos])
  have hin := zone_inside mk (by norm_num) (by price only [hl, width_pos]) hx'
  exact ⟨hh, clock, mem_nhdsWithin_of_mem_nhds hin⟩

end

omit [Epoch] in
theorem per_single {T : ℝ} {ι : Type} [Fintype ι] {A : LinearEq ι} {f : Field4 ι}
    (hA : PerX T A) (hf : PerX T f) :
    PerX T (single A f) :=
  ⟨fun x k => single_period (fun y => hA.space y k) (fun y => hf.space y k) x,
   single_period hA.time hf.time⟩

section
variable {v u : ℋ VecF} {a l l' d : ℝ}

theorem Probe.sub (hv : Probe s a v) (hu : Probe s a u) :
    Probe s a (v-u) := by
  refine ⟨?_, hv.cap.sub hu.cap⟩
  evt [hv.per, hu.per] with p q
  refine ⟨p.1.sub q.1, fun x hx => ?_⟩
  rw [Pi.sub_apply, p.2 x hx, q.2 x hx, sub_self]

theorem Probe.mono (hv : Probe s a v) {a' : ℝ} (ha : a' ≤ a) :
    Probe s a' v :=
  ⟨hv.per.mono (fun hp => ⟨hp.1, fun x hx => hp.2 x (hx.trans_le ha)⟩), hv.cap⟩

theorem Probe.op [Ladder] [Kit] [Fees] (hv : Probe s a v) :
    Probe s a (single (hostL s) v) := by
  refine ⟨?_, hv.cap.single (host_stock s).cWave.cap⟩
  obtain ⟨_, _, mk⟩ := markers.point
  evt [hv.per, host_period (s := s), mk] with hp hg mk
  exact ⟨per_single (hg.map _) hp.1, fun x hx => single_eq_zero _ (quiet_start mk hp.2 hx)⟩

theorem truncate_probe [Ladder] [Kit]
    (hu : Probe s a u) (ha : 1 ≤ a) (hl : 1 ≤ l) (hl' : l < l')
    (hb : preBd s l d u) :
    ∃ w : ℋ VecF, (View.all H _).Band 0 5 d w ∧
      Ev (PerX Δ w ∧ StartsX s a w) ∧
      Ev (∀ x ∈ pre s l', w =ᶠ[𝓝 x] u) := by
  obtain ⟨q, hq, hq'⟩ := exists_between hl'
  obtain ⟨χ, hχ, hp⟩ := post_gate s (e := 5) (d := υX) (Ev.all width_pos)
    (by dominance only [width_mag]) υ_pos.le (by price only) (neg_lt_neg hq)
  obtain ⟨_, _, mk⟩ := markers.point
  have hw : Ev (PerX Δ (fun x => χ x • u x) ∧ StartsX s a (fun x => χ x • u x)) := by
    evt [hu.per, hp] with hu hp
    exact ⟨hp.1.smul hu.1, fun x hx => by simp only [hu.2 x hx, smul_zero]⟩
  refine ⟨_, ?_, hw, ?_⟩
  · have low := ((pre_reg l).renew_bd (hu.cap.restrict View.of_sub_all)
      (View.bd_of.mpr hb)).smul_left (hχ.restrict View.of_sub_all)
    rw [zero_add] at low
    refine fun n => globalize (T := Δ) (by norm_num)
      (Ev.all (by intro; price only [hl, width_pos])) ?_ (low n)
    evt [hw, hp]
    exact ⟨hw.1, fun x hx => hw.2 x (by price only [hx, ha]),
      fun x hx => by rw [hp.2.2.2 x hx, zero_smul]⟩
  · evt [hp, mk]
    intro x hx
    have hlt : postX s x < -q * widthX := by price only [hx.2.2, hq', width_pos]
    filter_upwards [(mk.post_reg s x trivial).continuousAt.eventually (gt_mem_nhds hlt)] with y hy
    rw [hp.2.2.1 y hy.le, one_smul]

theorem pre_solver [Cur] (hl : 1 ≤ l) :
    pre s l ⊆ zoneX s 0.2 0 :=
  fun _ hx => ⟨hx.1, le_trans (by norm_num) hx.2.1, by price only [hl, width_pos, hx.2.2]⟩

theorem repeat_period :
    Ev (∃ n : ℕ, n > 0 ∧ Δ = n * Δ) :=
  Ev.all ⟨1, by norm_num, by simp⟩

/-- Value estimate from the equation, on slightly smaller pre.
Cut off the RHS; apply the exact solver; identify the solution
by uniqueness there. Cost controlled as we only use its estimate
at level two. -/
theorem left_inv [Ladder] [Kit] [Fees]
    (ha : 1 ≤ a) (ha' : a ≤ 60) (hl : 1 ≤ l) (hl' : l < l')
    (hv : Probe s a v) (hb : preBd s l d (single (hostL s) v)) :
    preBd s l' (d+toll) v := by
  obtain ⟨w, hw, hp, he⟩ := truncate_probe hv.op ha hl hl' hb
  obtain ⟨t, ht, bt⟩ := host_exact s a 0 Δ
    (Ev.all ⟨le_trans (by norm_num) ha, ha'⟩) tendsto_const_nhds repeat_period
    w hp ⟨_, (hw.trade _).low⟩
  have low := bt 2 le_rfl (by price only) (d+toll)
    ((hw.trade _).low.grow (by norm_num; price only))
  have hreg : Ev (∀ y, CAt 2 t y) :=
    Ev.forall_iff.mpr fun y => low.uc y trivial _ le_rfl
  intro x hx
  refine (low.bd.all_val x).congr ?_
  obtain ⟨_, _, mk⟩ := markers.point
  have hm : 1 ≤ l' := hl.trans hl'.le
  evt [ht, hreg, hv.per, reg_cap hv.cap 2, he, mk, hx, (host_anchor (s := s)).collar]
    with ht rt pv rv he mk hx collar
  refine sub_eq_zero.mp (left_kernel atlas.pos mk collar hm ha
    (ht.1.sub pv.1).time ?_ (fun y => (rt y).sub (rv y)) ?_ x hx)
  · intro y hy
    rw [Pi.sub_apply, ht.2.1 y hy, pv.2 y hy, sub_self]
  · intro y hy
    filter_upwards [ht.2.2 y (pre_solver hm hy), he y hy] with z hz he
    rw [single_sub _ (rt z) (rv z), hz, he, sub_self]

/-- If the host image is slow up to small error, substitute
a similarly slow representative up to small error. -/
theorem substitute [Ladder] [Kit] [Fees] {a' b c : ℝ}
    (hl : 1 ≤ l) (hl' : l < l')
    (ha' : 1 ≤ a') (haa : a' < a) (ha : a ≤ 1.4)
    (hb : 0 ≤ b) (hb' : b ≤ 2 * υX^2) (hc' : c ≤ 20) (hd : -(lowX : ℝ) ≤ d)
    (hv : Probe s a v)
    {f : ℋ VecF} (fp : Ev (PerX Δ f ∧ StartsX s a f))
    (fb : (View.all H _).Band 0 b c f)
    (prem : preBd s l d (single (hostL s) v + f)) :
    ∃ w : ℋ VecF, Ev (PerX Δ w ∧ StartsX s a' w) ∧
      (View.all H _).Band 0 (b+trifle) (c+0.01) w ∧
      preBd s l' (d+toll) (v-w) := by
  have fn : Ev (PerX Δ (-f) ∧ StartsX s a (-f)) := by
    evt [fp]
    exact ⟨fp.1.neg, fun x hx => by rw [Pi.neg_apply, fp.2 x hx, neg_zero]⟩
  obtain ⟨w, pw, bw, ew⟩ := (host_exact s).smooth (σ' := b+trifle) (b := 0) (a' := a')
    markers ((host_anchor.low atlas).lower (Nat.zero_le _)) (by price only) hb (by price only [hb])
    (Ev.all ⟨by price only [ha', haa], by price only [ha]⟩)
    (Ev.all haa.le) (by dominance only [sub_pos.mpr haa])
    tendsto_const_nhds repeat_period fn fb.neg
  have wp : Probe s a' w :=
    ⟨pw.mono (fun h => h.2), bw.cap.mono (by price only [hb'])⟩
  refine ⟨w, wp.per, bw.grow (by price only [hb']), ?_⟩
  -- Apply left estimate after subtracting the slow solution.
  refine left_inv ha' (by price only [haa, ha]) hl hl' ((hv.mono haa.le).sub wp) ?_
  intro x hx
  have err : H.Bd d ((single (hostL s) w - -f) x) :=
    (ew.bd.of_val x (hx.mono fun hx => pre_solver hl hx)).mono (by price only [hb', hc', hd])
  refine ((prem x hx).sub err).congr ?_
  evt [reg_cap hv.cap 2, reg_cap wp.cap 2] with rv rw
  rw [single_sub _ (rv x) (rw x)]
  simp

end

/-! ## Improving representatives -/

section
variable [CorData]

theorem as_probe {a b c : ℝ} {v : ℋ VecF} (h : CorX s a b c v) : Probe s a v :=
  let b := CorData.band _ _ _ _ _ h
  ⟨b.1, b.2.cap⟩

variable [Kit]

theorem initial {d : ℝ} (h : Incoming s d) :
    Image s 1.3 (υX^2) 10 1 d := by
  let χ : ℋ ScalF := SmoothStep.step 1.3 1.45 ∘ startX s
  obtain ⟨hcap, hon⟩ := start_gate s (show (1.3:ℝ) < 1.45 by norm_num)
  obtain ⟨v, hv, e⟩ := CorData.initial s χ (hon.mono fun h => ⟨h.1, h.2.2.1⟩) hcap
  refine ⟨v, hv, fun x hx => ?_⟩
  change H.Bd d (v x - cst s x)
  have err : H.Bd d (v x - χ x • cst s x) := e x (pre_safe le_rfl x hx).1 d
  rcases Ev.or_iff.mp (Ev.all (le_total (startX s x) 1.45)) with hle | hle
  · have hb := h x (Ev.and_iff.mpr ⟨hx, hle⟩)
    have hm := (hcap.bd.all_val x).smul hb
    rw [zero_add] at hm
    simpa [χ] using (err.add hm).sub hb
  · exact err.congr (by evt [hon, hle]; rw [show χ x = 1 from hon.2.2.2 x hle, one_smul])

variable [Ladder] [Fees]

/-- Improve the size, paying a fixed amount of precision.
Allow the cap to rise by `trifle`. -/
theorem successor {a b c l d a' l' : ℝ}
    (ha : a ≤ 1.4) (hb : υX^2 ≤ b) (hc' : c ≤ 20)
    (hl : 1 ≤ l) (hd : -(lowX : ℝ) ≤ d)
    (ha' : 1 ≤ a') (ha'' : a' < a) (hb' : b+trifle ≤ 2*υX^2) (hl' : l < l')
    (im : Image s a b c l d) :
    Image s a' (b+trifle) (c-0.05) l' (d+3*toll) := by
  obtain ⟨a₀, hlo, hhi⟩ := exists_between ha''
  have hb₀ : 0 ≤ b := (sq_nonneg _).trans hb
  have hbt : b ≤ b+trifle := by price only
  obtain ⟨v, hv, ev⟩ := im
  have vp := (as_probe hv).mono hhi.le
  have rhs := bianchi hl hd vp.cap ev
  obtain ⟨r, f, hc₀, hf, hfb, eg⟩ := CorData.gain _ _ _ _ _ hv a₀
    (ha'.trans hlo.le) hhi ha hb (hbt.trans hb')
  have rp := as_probe hc₀
  -- Thus the host image of v-r agrees with a slow field up to small errors.
  have es : preBd s l (5+(d+toll)) (single (hostL s) (v - r) + f) := by
    intro x hx
    have hx' := (pre_safe hl x hx).1
    have val := ((CorData.ratio s).bd.of_val x hx').smul (rhs x hx)
    have neg : H.Bd (5+(d+toll))
        (hostQ s r x - (hostQ s v x - qRatioX s x • realQ s v x + f x)) :=
      eg x hx' _
    refine (val.sub neg).congr ?_
    evt [host_op (s := s) vp.cap, host_op (s := s) rp.cap,
      reg_cap vp.cap 2, reg_cap rp.cap 2] with vq rq vr rr
    rw [vq, rq, Pi.add_apply, single_sub _ (vr x) (rr x)]
    abel
  obtain ⟨w, hw, hwb, ew⟩ := substitute hl hl' ha' hlo (hhi.le.trans ha)
    hb₀ (hbt.trans hb') (by price only [hc']) (by price only [hd])
    (vp.sub rp) hf hfb es
  refine ⟨r+w, CorData.extend _ _ _ _ _ hc₀ _ _ _ ha' hlo.le (hhi.le.trans ha)
    hb hbt hb' (by price only) w hw (hwb.grow (by price only)), ?_⟩
  intro x hx
  refine (((ev x (by evt [hx]; exact pre_mono hl'.le hx)).mono ?_).sub
    ((ew x hx).mono ?_)).congr (Ev.all ?_)
  · price only
  · price only
  · intro
    simp only [Pi.add_apply, Pi.sub_apply]
    abel

theorem repeat_gain {d : ℝ}
    (h : Incoming s d) (hd : -(lowX : ℝ) ≤ d)
    (n : ℕ) (hnb : n*trifle ≤ υX^2) :
    Image s (1.3 - n*trifle) (υX^2 + n*trifle) (10 - n*0.05) (1 + n*trifle)
      (d + n*(3*toll)) := by
  induction n with
  | zero => simpa using initial h
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    specialize ih (by price only [hnb])
    simp only [Nat.cast_add, Nat.cast_one, add_one_mul, ← add_assoc, ← sub_sub]
    have hna := hnb.trans (show _ ≤ (0.2:ℝ) by price only)
    apply successor _ _ _ _ _ _ _ _ _ ih
    all_goals price only [hn, hd, hna, hnb]

/-- Smallness on pre, given enough incoming precision. -/
theorem gain_pre {d : ℝ}
    (h : Incoming s d) (hd : -(lowX : ℝ) ≤ d)
    (n : ℕ) (hnb : n*trifle ≤ υX^2)
    {b : ℝ} (hu : d + n*(3*toll) ≤ b) (hv : 20 - n*0.05 ≤ b) :
    preBd s 1000 b (cst s) := by
  obtain ⟨v, hcv, e⟩ := repeat_gain h hd n hnb
  have hna := hnb.trans (show _ ≤ (0.2:ℝ) by price only)
  intro x hx
  have he : H.Bd b (v x - cst s x) :=
    (e x (by evt [hx]; exact pre_mono (by price only [hna]) hx)).mono hu
  have val : H.Bd b (v x) :=
    ((CorData.band _ _ _ _ _ hcv).2.bd.all_val x).mono (by price only [hv])
  simpa using val.sub he

end

/-! ## Through the layer

Small on the first half, slow variation through arbitrary orders.
Take a very high order; now the top derivative is also small.
Interpolate on the first half to get all derivatives at the
initial point, then extrapolate to the endpoint.
-/

theorem extrapolate {b : ℝ} (f : ℋ (ℝ → X 4))
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc (-2) 0) →
      H.g.Sym ⊤ f t (fun _ => H.val ^ (-υX/2)) (H.val ^ (5:ℕ)))
    (hb : ∀ t : ℋ ℝ, Ev (t ∈ Icc (-2) (-1)) → H.Bd b (f t)) :
    H.Bd b (f 0) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((5-b)/(υX/2))
  have htop (t : ℋ ℝ) (ht : Ev (t ∈ Icc (-2) 0)) :
      H.g.TopBound n f t (fun _ => 1) (H.val ^ b) := by
    have h := ((hf t ht).lower (l := n) le_top).topBound
    refine ⟨h.reg, fun w hw => ?_⟩
    have he := h.bound w hw
    simp only [List.map_const', List.prod_replicate, hw, one_pow, mul_one] at he ⊢
    dominance only [he, hn, υ_pos]
  have hs : H.g.Sym n f (-2) (fun _ => 1) (H.val ^ b) := by
    have u := (hf (-2) (Ev.all ⟨le_rfl, by norm_num⟩)).uc.lower (l := n) le_top
    refine .of_one_cost u fun w hw _ => ?_
    have hv : H.g.Box (fun _ => 1) (show ℝ from 1) 1 := fun i => by dominance only
    refine (iter_ray (f := f) (x := -2) hv ?_ w.length (n := n) (by exact_mod_cast hw)).congr ?_
    · intro t ht
      have hy : Ev (-2 + t • (1:ℝ) ∈ Icc (-2) (-1)) := by
        evt [ht]
        rw [smul_eq_mul]
        exact ⟨by price only [ht.1], by price only [ht.2]⟩
      exact ⟨htop _ (hy.mono fun h => ⟨h.1, h.2.trans (by norm_num)⟩), (hb _ hy).dom⟩
    · evt [u _ hw] with hr
      exact (pds_eq_iter _ hr).symm
  have hv : H.g.Box (fun _ => 1) (show ℝ from 2) 1 := fun i => by dominance only
  have h := (hs.move hv (fun t ht => htop _ (by
    evt [ht]
    rw [smul_eq_mul]
    exact ⟨by price only [ht.1], by price only [ht.2]⟩))).val
  simpa using Scale.Bd.of_dom h

/-- Hand-off through the horizon using the slow crossing path. -/
theorem after [CorData] {b : ℝ} (h : preBd s 1000 b (cst s))
    (x : ℋ (X 4)) (hx : Ev (x ∈ vacZoneX s)) :
    H.Bd b (cst s x) := by
  rcases Ev.or_iff.mp (Ev.all (le_total (postX s x) (-(1000*widthX)))) with he | he
  · exact h x (by
      evt [hx, he]
      exact ⟨hx.1, le_trans (by norm_num) hx.2.1, by price only [he]⟩)
  obtain ⟨p, hp, hcross⟩ := CorData.crossing s x (by
    evt [hx, he]
    exact ⟨⟨hx.1, le_trans (by norm_num) hx.2.1, by price only [hx.2.2, width_pos]⟩, he⟩)
  refine (extrapolate (cst s ∘ p) hcross ?_).congr ?_
  · intro t ht
    exact h (p t) (by
      evt [ht, hp]
      have hz := hp.2 ht
      exact ⟨hz.1, le_trans (by norm_num) hz.2.1, by price only [hz.2.2]⟩)
  · evt [hp]
    rw [Function.comp_apply, hp.1]

/-! ## Hand-off and conclusion -/

variable [Kit]

theorem region_aux (s : Side) :
    Ev (EqOn s.region.frozen.a (stationX s).a (tube 1)) :=
  weather.aux_x s

theorem capture_C (s : Side) :
    Ev (∀ x ∈ over, s.region.frozen.C (pullTen (cross s) (gX s.other)) x =
      pullCov (cross s) (cst s.other) x) := by
  have hs := actual_smooth s.other
  evt [atlas.moving, region_aux s, region_aux s.other, hs.smooth, hs.temporal] with h ha hb hg ht
  intro x hx
  have e : s.region.frozen.a x = (pullFrozen (cross s) (stationX s.other)).a x :=
    (ha hx.2).trans ((station_covariant h).aux s hx)
  rw [C_congr e, C_pull (cross_cAt (over_rad hx).1) (cross_det (over_rad hx))
     ((hg _ trivial).lower le_top) (ht _).1.det]
  unfold pullCov cst
  rw [C_congr (hb (cross_over (s := s) hx).2)]

theorem transfer_C (s : Side) (c : ℝ)
    {x : ℋ (X 4)} (hx : Ev (x ∈ over))
    (hb : H.Bd c (cst s.other (cross s x))) :
    H.Bd c (cst s x) := by
  have hp : H.Bd c (pullCov (cross s) (cst s.other) x) :=
    (jac_cross_bd H s hx).tp.mv₀ hb
  let a := min (-1) (c - fee)
  have ha : a < 0 := (min_le_left ..).trans_lt (by norm_num)
  have l := (weather.overlap s 2 a).neg
  simp only [Pi.sub_apply, neg_sub] at l
  have b := c_gap s (q := s.region.frozen) ha l (by simp only [sub_self]; exact .zero) hx
  have he : a + fee ≤ c := le_sub_iff_add_le.mp (min_le_right ..)
  apply (hp.sub (b.mono he)).congr
  evt [hx, capture_C s] with hx e
  rw [e x hx, sub_sub_cancel]
  rfl

theorem outer_inc {c : ℝ}
    (h : ∀ x : ℋ (X 4), Ev (x ∈ vacZoneX .inner) → H.Bd c (cst .inner x)) :
    Incoming .outer c := by
  intro x hx
  have he : Ev (x ∈ over ∧ cross .outer x ∈ vacZoneX .inner) := by
    evt [hx, outer_transfer] with hx hy
    obtain ⟨ho, hz⟩ := hy x hx.1.1 (hx.2.trans (by norm_num))
    exact ⟨ho, hz.1, le_trans (by norm_num) hz.2.1,
      hz.2.2.trans (by price only [width_pos])⟩
  obtain ⟨ho, hz⟩ := Ev.and_iff.mp he
  exact transfer_C .outer c ho (h _ hz)

theorem inner_inc [Ladder] :
    Incoming .inner (-(lowX : ℝ)) := by
  intro x hx
  exact (agreement.2.bd.of_val x (by
    evt [hx]
    exact ⟨hx.1.1, le_trans (by norm_num) hx.1.2.1,
      hx.2.trans (by norm_num)⟩)).mono (by price only)

theorem vac_reg (s : Side) :
    (View.of H (vacZoneX s)).Reg 0 :=
  markers.zone s 1.5 _ (Ev.all ⟨by norm_num, by norm_num⟩) width_cv

variable [Ladder] [Fees] [CorData]

theorem inner_value :
    (View.of H (vacZoneX .inner)).Bd (-Epoch.big 25000000) (cst .inner) := by
  refine View.bd_of.mpr (after (gain_pre inner_inc le_rfl (Epoch.num 25500000) ?_ ?_ ?_))
  all_goals price only

theorem vacuum_value :
    (View.of H (vacZoneX s)).Bd (-Epoch.big 24000000) (cst s) := by
  cases s with
  | inner => exact inner_value.mono (by price only)
  | outer =>
    have handoff := outer_inc (View.bd_of.mp inner_value)
    refine View.bd_of.mpr (after (gain_pre handoff ?_ (Epoch.num 24500000) ?_ ?_ ?_))
    all_goals price only

end EX

open EX

-- end internal

/-- Vacuum accuracy through `vacZoneX` (including local differentiability). -/
public theorem vacuumX : Usually (∀ s : Side,
    (View.of H (vacZoneX s)).Low vacX (-(vacX : ℝ))
      (s.region.frozen.C s.region.actual) ∧
    (View.of H (vacZoneX s)).Low vacX (-(vacX : ℝ))
      (s.region.frozen.F s.region.actual)) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Kit := demand% Kit.usually
    have : Fees := demand% Fees.usually
    have : CorData := demand% CorData.usually
    intro s
    simp only [actual_eq]
    have t := ((vac_reg s).mono (by norm_num)).renew_bd
      (cst_cap.restrict View.of_sub_all) vacuum_value
    refine ⟨(t.trade vacX).low.grow ?_, (Kit.residue s).weaken
      (safe (by norm_num) (Ev.all le_rfl)) (by price only) (by price only)⟩
    simp only [Nat.sub_zero]
    price only

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
