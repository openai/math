module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGraph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathAtomic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaWood
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Generator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Tactic.ScopedNS

/-!
# The early wave recipe, energy analysis and cone cutoff

For ADS: see `Generator` for the exact evolution
identities with errors. Here we specify the final cone cutoff in the
recipe and prove its basic properties; then estimate the underlying
pre-cone wave, propagation of its tests and the errors. The latter
estimates use the marker contract (commutation errors) and energy.
We then apply the cutoff, obtain the approximation estimates in wave
path norms, and establish localization. See `cooked` at the end for
the collected result.

Some landmarks:

* `Forge` results: works with an input and the time derivative of
  the moving test. Gets the pulse estimates, and both energy and
  graph-size estimates for the pre-cone wave.
* `Stove` results: also includes the path phase budget. Gets path
  estimates for the final wave through the graph gain off the cone
  and the recovery theorem. For the residual we also restore the
  actual lower-order term on-cone.
* `invisible`: where a high-frequency wave vanishes locally in
  time, the cone-cut wave is negligible, by repeated commutation
  with a short time cutoff (`pin`). This lets us discard high tails.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith Ultra.Auction

section

open Micro RM Years Ultra Lamp Action
open Action.Harness (Lower opLower)
open scoped Tariff Years.TimePrice

/-! ## Cone cutoff and recipe -/

/-- Smooth cutoff to the .02 cone. -/
abbrev gate [Period] := coneBump 0.01 0.02

section
variable [Period] [JointAPI]

theorem gate_row : gate.RowFin := rowFin_coneBump _ _

omit [JointAPI] in
theorem cone_spat {i : CIdx} {s} {k} (hd : degreeOK (S3.deg i.2) k)
    (hc : coneOK 0.02 s i.1 (waveFreq (S3.deg i.2) k)) :
    lam i ≤ 10 * slam i.2 := by
  have h : (waveFreq (S3.deg i.2) k : ℝ) ≤ S3.deg i.2 + 3 := by
    exact_mod_cast (degreeOK_waveFreq hd).2.1
  have p : |tau i.1| ≤ 9 * slam i.2 := by
    rw [← one_mul |tau i.1|, ← Sense.abs_val s, ← abs_mul, slam]
    obtain ⟨l, u⟩ := abs_le.mp (hc.mono (b := 1) (by norm_num))
    rw [abs_le]; constructor <;> rarith [h, l, u, (Nat.cast_nonneg (α := ℝ) (S3.deg i.2))]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (slam_pos _).le)
  rw [lam_sq]
  rarith [sq_le_sq.mpr (p.trans (le_abs_self _)), sq_nonneg (slam i.2)]

theorem gate_support {j i} (h : gate.get j i ≠ 0) :
    slam j.1.2 = slam i.1.2 ∧ lam j.1 ≤ 10 * slam i.1.2 := by
  rw [gate, coneBump, csp_eq] at h
  obtain ⟨ht, _, hd, k, hk, e⟩ := cjoint_support _ h
  rw [lam_congr ht hd]
  exact ⟨by rw [slam, hd]; rfl, cone_spat hk (coneSwitch_cone (by norm_num) e)⟩

theorem gate_bar [BaseAPI] (x : Wave) :
    cbar (gate x) = gate (cbar x) := by
  calc
    _ = cbarMat gate (cbar x) := by
      rw [cbarMat, cbar]
      exact (Signed.bars_ap_bar _ _ fun j => (gate_row.hasSum _ j).summable).symm
    _ = _ := by rw [gate, cbarMat_coneBump]

theorem gate_wall (x : Wave) :
    reflectWave .wall (gate x) = gate (reflectWave .wall x) := by
  rw [← (rowFin_reflectWave _).mul_ap, ← gate_row.mul_ap, gate, reflectWave_mul_coneBump]

end

variable [Request] [Design] [Scene] [Pace] [Kit] [Lower] [Press] [WGeo.Yard] [Cups]

@[instance_reducible]
def lamp : Lamp where
  output hot v φ := gate (pre hot v φ)
  raw _ v φ := pulse v φ

class Recipe [Lamp] : Prop where
  out [UIdx] (hot v φ) : output hot v φ = gate (pre hot v φ)
  before [UIdx] (hot v φ) : raw hot v φ = pulse v φ

attribute [local instance] lamp in
theorem recipe : Recipe := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

variable [Lamp] [Recipe] [JointAPI] [TimeAPI] [BaseAPI]

namespace Shop
variable [UIdx]

theorem simple (r : Shop) : SimpleAt where
  zero hot v := by rw [Recipe.out, pre_zero, map_zero]
  finite hot v φ i hi := by
    rw [Recipe.out]
    by_contra! e
    obtain ⟨j, e, hj⟩ := entry_of_seen e
    have f := r.spectrum hj
    rw [band_eq] at f
    rarith [hi, (gate_support e).2, f.2, (r.room hot).high, slam_pos j.1.2]
  continuous hot _ _ hv hf i := by
    simp only [Recipe.out]
    exact (continuous_apply i).comp (gate_row.continuous.comp (r.continuous hv hf hot))

theorem condition (r : Shop) (hot v φ) : Condition hot (output hot v φ) := by
  obtain ⟨tt, w, b⟩ := pre_aligned hot v φ
  rw [Recipe.out]
  refine ⟨tt.map_csp _, by rw [gate_wall, w], by rw [gate_bar, b],
    inCone_coneBump (by norm_num) _, fun j hj => ?_⟩
  obtain ⟨i, e, hi⟩ := entry_of_seen hj
  rw [(gate_support e).1]
  exact r.spectrum hi

end Shop

theorem simple [Sparse] [Timing] [CupsAPI] [Stage] [Harness.Path] [Harness.Precise] :
    LampSimple :=
  ⟨shop.mono fun r => r.simple⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Front.Para.lamp SmoothBranching.ADS.Front.Para.recipe SmoothBranching.ADS.Front.Para.simple

section

open Micro RM Years Ultra Lamp Action
open Action.Harness (Lower opLower)
open scoped Tariff Years.TimePrice

/-! ## Budget helpers -/

variable [Request] [Design] [Scene] [Sparse]

theorem fee_ok (hot : Bool) : fee hot ≲[faint] 1 :=
  sway (.refl _) ((fee_range hot).mono fun g => ⟨(fee_pos _).le, g.2⟩)

theorem budget_unit (hot : Bool) : 1 ≲[faint] budget hot :=
  sway (.refl _) ((budget_range hot).mono fun g => ⟨zero_le_one, g.1⟩)

theorem fee_pay {hot} {a : Hy ℝ} (ha : a ≲[faint] fee hot) :
    Ev (a ≤ error hot) := by
  price [ha, fee_small hot]

theorem zfee_pay {hot} {a : Hy ℝ} (ha : a ≲[faint] zfee hot) :
    Ev (a ≤ N ^ (if hot then 0.18 else 10 ^ 13 * Optic.tau)) := by
  price [ha, (zfee_room hot).2]

theorem bin_pay {a b : Hy ℝ} (ha : a ≲[faint] N ^ (0.001 : ℝ)) (hb : b ≲[faint] fee true) :
    Ev ((a + b) * b ≤ error true) := by
  have h : (a + b) * b ≲[faint] N ^ (0.001 : ℝ) * fee true := by
    have b' := hb.trans ((fee_ok true).trans (show 1 ≲[faint] N ^ (0.001 : ℝ) by price []))
    aprice [stack ha b', hb]
  simp only [fee, error, ↓reduceIte] at h ⊢
  price [h]

/-! ## A package of inputs

Parameterize by the derivative of the angle-independent cutoff,
so we refer consistently to these errors. -/

variable [Pace] [Kit] [Lower] [Press] [WGeo.Yard] [Cups]

structure Forge (hot : Bool) (v : Hy Veil) (φ : Hy Signal) (Y : Hy (ℝ → Tool)) : Prop where
  setup : Ev (Setup hot v φ)
  fuel : Fuel hot φ
  charges : Charges hot v
  probe : Ev (Probe hours arena (Cups.J hot 1) Y)
  fault (x : Hy Signal) (hx : Calm x) :
    Quiet hot (tested (defect (gen v) (Cups.J hot 1) Y) x)

variable {hot : Bool} {v : Hy Veil} {φ : Hy Signal} {Y : Hy (ℝ → Tool)}

theorem forge [Span] [Timing] [JointAPI] [BaseAPI] [TimeAPI] [Stage] [Harness.Path]
    [Harness.Precise] [PressAPI] [CupsAPI] [Marker]
    {q : Hy ℝ} (h : Fire hot v φ q) :
    ∃ Y : Hy (ℝ → Tool), Forge hot v φ Y := by
  have c := Marker.charge h
  obtain ⟨Y, p, f⟩ := c.angle 1 spice_one
  refine ⟨Y, ?_, h.fuel, c, p, f⟩
  filter_upwards [shop, powered h.scalar h.mirror, h.fuel.good] with i s b a
  exact ⟨s, b, a⟩

namespace Forge
variable (h : Forge hot v φ Y)
include h

omit [Sparse] in
theorem size : spanSize φ ≲[faint] 1 := h.fuel.size

theorem miss_fee : spanSize (miss hot φ) ≲[faint] fee hot := by
  refine sway (.refl _) ?_
  filter_upwards [h.fuel.caught, fee_range hot] with i u w
  rw [miss, wind_span]
  exact ⟨spanSize_nonneg _, u.trans w.1⟩

variable [BaseAPI] [TimeAPI]

section
omit [Sparse]

theorem bounded : Ev (∀ t, wnorm 1 (pulse v φ t) ≤ spanSize φ) :=
  h.setup.mono fun s t => (s.bounded t).trans (half_le_self (spanSize_nonneg _))

theorem calm : Calm (pulse v φ) :=
  ⟨h.setup.mono fun s => s.young.narrow, _, h.size,
    h.bounded.mono fun z t _ => z t⟩

theorem energy (t : Hy ℝ) : wnorm 1 (pulse v φ t) ≲[faint] 1 :=
  sway h.size <| h.bounded.mono fun z => ⟨wnorm_nonneg .., z _⟩

theorem due : Quiet hot (debt v φ (Cups.J hot 1) Y) := h.fault _ h.calm

end

/-! ## Pulse tests -/

theorem catchment : Ev (∀ t ∈ hours,
    wnorm 1 (Cups.J hot 1 t (pulse v φ t) - pulse v φ t) ≤ error hot) := by
  filter_upwards [h.setup, h.probe, fee_pay (stack h.miss_fee h.due.bite)] with i s p b t ht
  exact (s.caught p ht).trans ((add_le_add_left (half_le_self (spanSize_nonneg _)) _).trans b)

section
variable [CupsAPI]

theorem distance (a i) :
    Ev (∀ t ∈ hours, wnorm 1 (Cups.Z hot a i t (pulse v φ t)) ≤
      N ^ (if hot then 0.18 else 10 ^ 13 * Optic.tau)) := by
  obtain ⟨Y, p, z⟩ := h.charges.z a i
  have e : spanSize (tested (Cups.Z hot a i) φ) ≲[faint] zfee hot :=
    sway (.refl _) (((h.fuel.z a i).and (zfee_room hot).1).mono fun ⟨r, s⟩ =>
      ⟨spanSize_nonneg _, r.trans s⟩)
  filter_upwards [h.setup, p, (CupsAPI.z hot a i).rim, zfee_pay (stack e (z _ h.calm))]
    with j s p r b t ht
  exact (s.test r p ht).trans ((add_le_add_left (half_le_self (spanSize_nonneg _)) _).trans b)

theorem angular (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice angleRate f)
    (hb : Ev (∀ a x, |f a x| ≤ 1)) :
    Ev (∀ t ∈ hours, wnorm 1 (Cups.J hot f t (pulse v φ t)) ≤
      N ^ (10 ^ 13 * Optic.tau) * Real.sqrt (area f) + error hot) := by
  obtain ⟨Y, p, j⟩ := h.charges.angle f hf
  have e := fee_pay (stack (.refl _) (j _ h.calm).bite)
  have a : Ev (N ^ (10 ^ 12 * Optic.tau) ≤ N ^ (10 ^ 13 * Optic.tau)) := by price []
  filter_upwards [h.setup, p, (CupsAPI.j hot f hf).rim, h.fuel.angle f hf hb,
    fee_range hot, a, e] with i s p r b c d e t ht
  refine (s.test r p ht).trans ?_
  apply (add_le_add_left ((half_le_self (spanSize_nonneg _)).trans b) _).trans
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right d (Real.sqrt_nonneg _))
    ((add_le_add_left c.1 _).trans e)

end
end Forge

open MeasureTheory

omit [Sparse] [Kit] [Lower] [Press] [WGeo.Yard] [Cups] in
theorem bulk_rescale [UIdx] {x y : Signal} (w : Wrap)
    (hx : Narrow hours x) (hy : Narrow hours y) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t ∈ hours, wnorm 1 (x t) ≤ a * wnorm 1 (y t)) :
    bulk hours x ≤ a * bulk hours y := by
  apply le_of_sq_le_sq _ (mul_nonneg ha (bulk_nonneg ..))
  rw [mul_pow, bulk_sq, bulk_sq, ← integral_const_mul]
  apply setIntegral_mono_on (hx.sq_int w.window) ((hy.sq_int w.window).const_mul _)
    w.window.compact.measurableSet
  intro t ht
  rw [← mul_pow]
  exact pow_le_pow_left₀ (wnorm_nonneg ..) (h t ht) _

namespace Forge

variable [BaseAPI] (h : Forge hot v φ Y)
include h

omit [Sparse] in
theorem remeasure {X : Hy (ℝ → Tool)} {a : Hy ℝ}
    (r : Ev (Cups.Rim hot X)) (b : Ev (∀ t ∈ hours, MBd 1 1 (X t) a)) (g : Ev (0 ≤ a)) :
    spanSize (tested X φ) ≲[faint] a := by
  refine sway (show a * spanSize φ ≲[faint] a by aprice [h.size]) ?_
  filter_upwards [h.setup, r, b, g] with i s r b g
  refine ⟨spanSize_nonneg _, ?_⟩
  rw [← s.burst.bulk_eq s.wrap.window, ← (s.tested_burst r).bulk_eq s.wrap.window]
  apply bulk_rescale s.wrap (s.wrap.start (s.tested_burst r)).narrow
    (s.wrap.start s.burst).narrow g
  exact fun t ht => ((b t ht).ap (s.burst.toNarrow.fits (Set.mem_univ t)).self).wnorm_le

variable [TimeAPI]

theorem bin [Lamp] [Recipe] [CupsAPI] [Marker] (e : hot = true)
    (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice binRate f) :
    Ev (EmberLaw v φ f) := by
  subst hot
  obtain ⟨Y, p, y⟩ := h.charges.bin rfl f hf
  have r := (CupsAPI.y f hf).rim
  have b := h.remeasure r (Marker.bin f hf) (.of_forall (Real.rpow_nonneg N_pos.le _))
  filter_upwards [h.setup, r, p, bin_pay b (y _ h.calm).bite] with i s r p g
  exact s.ember rfl f (Recipe.before true v) r p g

/-- All the flicker requirements, provided closeness (through the cone step). -/
theorem flicker [Lamp] [Recipe] [CupsAPI] [Marker]
    (close : Ev (∀ t, wnorm 1 (atTime (output hot v φ) t -
      taper (foldTime t) • pulse v φ (foldTime t)) ≤ error hot)) :
    Flicker hot v φ := by
  constructor
  · exact h.setup.mono fun s t ht => by rw [Recipe.before, s.starts t ht]
  · exact h.setup.mono fun s t i hi => by rw [Recipe.before, s.finite t i hi]
  · intro t; simp only [Recipe.before]; exact h.energy t
  · simpa only [Recipe.before] using close
  · simpa only [Recipe.before] using h.catchment
  · intro a i; simpa only [Recipe.before] using h.distance a i
  · intro f hf hb; simpa only [Recipe.before] using h.angular f hf hb
  · exact h.bin

/-! ## Interior error budget and stability -/

variable [Timing] [JointAPI]

theorem drift_budget : Quiet hot (drift hot v φ Y) := by
  have x := Cost.quiet_burst (h.setup.mono fun s => s.miss_burst) h.miss_fee
  apply (x.add h.due).via
  filter_upwards [h.setup, h.probe] with i s p
  exact ⟨(s.drift_start p).narrow, fun _ ht => align_le ((s.faults p).narrow.fits ht)⟩

theorem arrears_budget : Quiet hot (arrears hot v φ Y) := by
  have e := h.setup.and h.probe
  exact ⟨e.mono fun ⟨s, p⟩ => (s.arrears_early p).on,
    sway h.drift_budget.bite <| e.mono fun ⟨s, p⟩ => ⟨mass_nonneg .., (s.arrears_cost p).1⟩,
    sway h.drift_budget.spill <| e.mono fun ⟨s, p⟩ => ⟨bulk_nonneg .., (s.arrears_cost p).2⟩⟩

theorem core_calm : Calm (core hot v φ) :=
  h.calm.near (h.drift_budget.bite.trans (fee_ok hot)) <|
    (h.setup.and h.probe).mono fun ⟨s, p⟩ => ⟨s.core_start.narrow, fun _ => s.stable p⟩

theorem taper_bill : timeSize (broke hot v φ) ≲[faint] 1 :=
  sway h.core_calm.spill <|
    h.setup.mono fun s => ⟨spanSize_nonneg _, s.broke_cost⟩

end Forge

/-! ## Wave budgets -/

variable [Timing] [BaseAPI] [JointAPI] [TimeAPI]

/-- Put the lower-order substitute on the right, a cheap global drive. -/
def driver [UIdx] (hot : Bool) (v : Veil) (φ : Signal) : Wave :=
  loop φ + loop (broke hot v φ) - opLower (pre hot v φ)

omit [Kit] [Lower] [Press] [WGeo.Yard] [Cups] [BaseAPI] [JointAPI] in
theorem loop_ball {x : Hy Signal} {a : Hy ℝ} (eh : Ev (Early x))
    (b : timeSize x ≲[faint] a) :
    OBall faint 1 (loop x) a :=
  RBall.iff.mpr ⟨(wrap.and eh).mono fun ⟨w, h⟩ => w.loop_fits h,
    sway b <| (wrap.and eh).mono fun ⟨w, h⟩ =>
      ⟨wnorm_nonneg .., by rw [w.loop_bulk h, h.timeSize]⟩⟩

namespace Forge
variable (h : Forge hot v φ Y)
include h

theorem before : OBall faint 1 (pre hot v φ) 1 :=
  RBall.iff.mpr ⟨h.setup.mono fun s => s.wrap.loop_fits s.early,
    sway h.core_calm.spill <| h.setup.mono fun s => ⟨wnorm_nonneg .., s.cost⟩⟩

omit [Timing] [Sparse] in
theorem veil : OBall faint 1 (v.op (pre hot v φ)) (budget hot) :=
  RBall.iff.mpr ⟨h.setup.mono fun s => s.veil_cost.1,
    sway (h.charges.cover _ h.calm) <| h.setup.mono fun s =>
      ⟨wnorm_nonneg .., s.veil_cost.2⟩⟩

omit [Timing] [Sparse] in
theorem full_pre : Ev (Fits (full 1) (pre hot v φ)) :=
  (h.setup.and h.probe).mono fun ⟨s, p⟩ => (s.equation p).2

theorem error_ball : OBall faint 1 (loop (arrears hot v φ Y)) (budget hot) := by
  have e := (h.setup.and h.probe).mono fun ⟨s, p⟩ => s.arrears_early p
  exact loop_ball e (sway h.arrears_budget.spill <| e.mono fun a =>
    ⟨spanSize_nonneg _, a.timeSize.le⟩)

end Forge

omit [Timing] [Sparse] [Pace] [Press] [WGeo.Yard] [Cups] [BaseAPI] [JointAPI] [TimeAPI] in
theorem lower_ball [Harness.Precise] {x : Hy Wave} {a : Hy ℝ} (hx : OBall faint 1 x a) :
    OBall faint 1 (opLower x) a := by
  have g : OMB faint 1 1 opLower 1 := by
    simpa [Lane.wt] using (Harness.Precise.shift.bound 0).mono (Budget.base_le faint)
  exact g.ap₁ hx

namespace Forge
variable (h : Forge hot v φ Y)
include h

omit [Timing] [Sparse] in
theorem equation : Ev (opPath (pre hot v φ) + v.op (pre hot v φ) =
    driver hot v φ + loop (arrears hot v φ Y)) := by
  filter_upwards [h.setup, h.probe] with i s p
  rw [(s.equation p).1, driver, add_sub_right_comm]

variable [Harness.Precise]

theorem driver_ball : OBall faint 1 (driver hot v φ) 1 :=
  ((loop_ball (h.setup.mono fun s => s.wrap.burst s.burst) h.fuel.size).add
    (loop_ball (h.setup.mono fun s => s.broke_early) h.taper_bill)).sub (lower_ball h.before)

theorem before_path : OBall faint 1 (opPath (pre hot v φ)) (budget hot) :=
  (((h.driver_ball.trans (budget_unit hot)).add h.error_ball).sub h.veil).congr
    (h.equation.mono fun e => (sub_eq_iff_eq_add).mpr e.symm)

end Forge

end

section

open Micro RM Ultra Years Lamp Action
open Action.Harness (Lower opLower)
open scoped Tariff Years.TimePrice

/-! ## Dual budgets -/

variable [Request] [Design] [Scene] [Kit]

structure Twin (x : Hy Wave) (a : Hy ℝ) : Prop where
  fits : Ev (Fits 1 x)
  size : Xdual opPath x ≲[faint] a

namespace Twin
variable {x y : Hy Wave} {a b : Hy ℝ}

theorem trans (hx : Twin x a) (h : a ≲[faint] b) : Twin x b := ⟨hx.fits, hx.size.trans h⟩
theorem from_ball (hx : OBall faint 1 x a) : Twin x a :=
  ⟨hx.fits, sway hx.norm <| hx.fits.mono fun f =>
    ⟨XdualR_nonneg .., XdualR_le_wnorm _ _ f⟩⟩

theorem sub (hx : Twin x a) (hy : Twin y a) : Twin (x-y) a := by
  have e := hx.fits.and hy.fits
  exact ⟨e.mono fun p => p.1.sub p.2,
    sway (stack hx.size hy.size) <| e.mono fun p =>
      ⟨XdualR_nonneg .., XdualR_sub_le _ _ p.1 p.2⟩⟩

theorem add (hx : Twin x a) (hy : Twin y a) : Twin (x+y) a := by
  have e := hx.fits.and hy.fits
  exact ⟨e.mono fun p => p.1.add p.2,
    sway (stack hx.size hy.size) <| e.mono fun p =>
      ⟨XdualR_nonneg .., XdualR_add_le _ _ p.1 p.2⟩⟩

theorem congr (hx : Twin x a) (h : Ev (x = y)) : Twin y a :=
  ⟨(hx.fits.and h).mono fun p => p.2 ▸ p.1,
    sway hx.size <| h.mono fun f => ⟨XdualR_nonneg .., by rw [f]⟩⟩

end Twin

open MeasureTheory

omit [Kit] in
theorem l1_energy [UIdx] [TimeAPI] {x : Wave} (hx : Fits 1 x) :
    Integrable (fun t => wnorm 1 (atTime x t)) timeVol := by
  have f := (tl2_atTime_one hx).integrable
  have g := Real.continuous_sqrt.comp_aestronglyMeasurable f.aestronglyMeasurable
  apply ((integrable_const 1).add f).mono'
  · simpa [Function.comp_def, Real.sqrt_sq, wnorm_nonneg] using g
  · exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (wnorm_nonneg ..), Pi.add_apply]
      rarith [sq_nonneg (wnorm 1 (atTime x t) - 1/2)]

/-- A consequence of the energy estimate by duality. -/
theorem dual_l1 [EnergyAPI] [TimeAPI] :
    Ev (∀ x : Wave, Fits 1 x →
      Xdual opPath x ≤ 2 * ∫ t, wnorm 1 (atTime x t) ∂timeVol) := by
  filter_upwards [EnergyAPI.energy] with i g x hx
  apply XdualR_le _ _ (mul_nonneg (by norm_num) (integral_nonneg (fun _ => wnorm_nonneg ..)))
  intro y hy
  rw [pair_eq_atTime_one (hy.wmono (full.one_le zero_le_one)) hx, ←mul_assoc,
    mul_comm _ 2, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((l1_energy hx).const_mul _)
    ((tl2_atTime_one hx).ae.mono fun t f => (g y hy t).pair_le_one f.self)

theorem Twin.loop [EnergyAPI] [TimeAPI] [Pace] [Timing] [Sparse] {x : Hy Signal} {a : Hy ℝ}
    (hx : Ev (Early x)) (b : mass hours x ≲[faint] a) :
    Twin (Lamp.loop x) a := by
  refine ⟨(wrap.and hx).mono fun ⟨w, f⟩ => w.loop_fits f, sway (times b 2) ?_⟩
  filter_upwards [dual_l1, wrap, hx] with i g w f
  rw [← w.loop_mass f]
  exact ⟨XdualR_nonneg .., g _ (w.loop_fits f)⟩

/-! ## High-frequency discounts -/

section
theorem to_path [GraphAPI] {x : Hy Wave} {a : Hy ℝ}
    (hx : OBall faint (full 1) x a) : OBall faint 1 (opPath x) a := by
  have s : OMB faint (full 1) 1 opPath 1 := by
    simpa [Lane.wt] using (shift_path.bound 0).mono (Budget.base_le faint)
  exact s.ap₁ hx

omit [Kit]

/-- High frequencies for earning negative-order discounts. -/
def high [UIdx] (hot : Bool) (x : Wave) : Prop :=
  ∀ i, x i ≠ 0 → lo hot ≤ 2 * slam i.1.2

theorem discount {hot : Bool} {x : Hy Wave} {a : Hy ℝ} {s : ℝ}
    (hx : OBall faint (full s) x a) (hh : Ev (high hot x))
    {k : ℝ} (hk : 0 ≤ k) :
    OBall faint (full (s-k)) x ((lo hot)^(-k) * a) := by
  apply hx.dom_mul_left
  intro i
  refine sway (times (.refl _) (2^k)) ?_
  refine hh.mono fun h => ?_
  rw [full_apply, full_apply]
  have hl := lam_pos i.1
  refine ⟨mul_nonneg (Real.rpow_nonneg hl.le _) (norm_nonneg _), ?_⟩
  by_cases e : x i = 0
  · rw [e]; simp
  have l : lo hot / 2 ≤ lam i.1 := by rarith [h i e, slam_le_lam i.1]
  have hp := lo_pos hot
  calc
    _ = lam i.1^(-k) * (lam i.1^s * ‖x i‖) := by
      rw [←mul_assoc, ←Real.rpow_add hl, add_comm, sub_eq_add_neg]
    _ ≤ (lo hot / 2)^(-k) * (lam i.1^s * ‖x i‖) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) l (neg_nonpos.mpr hk))
        (by positivity)
    _ = _ := by rw [Real.div_rpow hp.le (by norm_num), div_eq_inv_mul,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_inv, mul_assoc]

/-- Cost remaining after a full discount on the bulk budget. -/
def net [Moment] (hot : Bool) := (lo hot)^(-(1:ℝ)) * budget hot

variable [Sparse]

theorem net_bound (hot : Bool) : net hot ≲[faint] fee hot := by
  have l : Ev (1 ≤ lo hot) := by cases hot <;> simp only [lo, Bool.false_eq_true, ↓reduceIte] <;> price []
  unfold net
  aprice [l, (budget_range hot).mono fun h => h.2]

theorem net_interp (hot : Bool) : Real.sqrt (net hot * budget hot) ≲[faint] fee hot := by
  unfold net
  aprice [(budget_range hot).mono fun h => h.2]

end

theorem graph_ball {x : Hy Wave} {a : Hy ℝ} (hx : OBall faint 1 x a)
    (hp : OBall faint 1 (opPath x) a) :
    Xgraph opPath 1 x ≲[faint] a := by
  simp only [Xgraph, pathMass_one, one_mul]
  exact stack hx.norm hp.norm

theorem atomic {x : Hy Wave} {a b : Hy ℝ} (hx : Ev (Fits (full 1) x))
    (ha : Ev (0 ≤ a)) (hb : Ev (0 ≤ b))
    (hx₁ : OBall faint 1 x a) (hx₂ : Xgraph opPath 1 x ≲[faint] b) :
    X opPath x ≲[faint] Real.sqrt (a * b) := by
  refine sway (b := Xatom opPath 1 x) ?_ (hx.mono fun f => ⟨Xr_nonneg .., Xr_le_atom _ _ f⟩)
  simp only [Xatom]
  aprice [ha, hb, hx₁.norm, hx₂]

/-- High frequencies convert the graph-size bulk budget into a small path budget. -/
theorem high_atom [Sparse] [GraphAPI] {hot : Bool} {x : Hy Wave}
    (hx : OBall faint (full 1) x (budget hot)) (hh : Ev (high hot x)) :
    OBall faint 1 x (fee hot) ∧ X opPath x ≲[faint] fee hot := by
  have n : OBall faint 1 x (net hot) := by
    simpa only [sub_self, SobWt.zero, net] using discount hx hh zero_le_one
  have f := n.trans (net_bound hot)
  refine ⟨f, ?_⟩
  refine (atomic hx.fits ?_ (.of_forall (budget_pos _).le) n
    (graph_ball (f.trans ((fee_ok hot).trans (budget_unit hot))) (to_path hx))).trans
      (net_interp hot)
  exact .of_forall (mul_nonneg (Real.rpow_nonneg (lo_pos _).le _) (budget_pos _).le)

/-- Off-cone remainder. -/
def off [UIdx] (x : Wave) := x - gate x

omit [Kit] in
theorem high_off [UIdx] [JointAPI] {hot} {x} (h : high hot x) : high hot (off x) := by
  intro j e
  by_cases p : x j = 0
  · obtain ⟨i, a, b⟩ := entry_of_seen (show gate x j ≠ 0 from fun f => e (by simp [off, p, f]))
    rw [(gate_support a).1]; exact h i b
  exact h j p

/-! ## On-cone algebra -/

section
variable [UIdx] {hot : Bool} {x : Wave}

omit [Kit] in
theorem high_of {x : Wave} (hx : ∀ i, x i ≠ 0 → slam i.1.2 ∈ Lamp.band hot) :
    high hot x := by
  intro i hi
  have e := hx i hi
  rw [band_eq] at e
  rarith [e.1, slam_pos i.1.2]

theorem high_path [JointAPI] (hx : Condition hot x) (p : Harness.Exact opH sliceH) :
    high hot (opPath x) := by
  intro j e
  obtain ⟨i, a, b⟩ := entry_of_seen e
  have m := hx.spectrum i b
  rw [band_eq] at m
  by_cases g : (opH).get j i = 0
  · rw [opPath, MatOp.sub_get, g, sub_zero, senseTau, csp_eq] at a
    have d := (cjoint_support _ a).2.2.1
    rw [slam, d, ←slam]
    exact high_of hx.spectrum _ b
  have r := (abs_le.mp (p.narrow.entry g).2.1).1
  linarith only [m.1, r, slam_pos i.1.2]

theorem exact_pi [JointAPI] (hx : Condition hot x) (hf : FinSupp x)
    (h : opPi ⊚ coneCut 0.8 = (opPath + opB) ⊚ coneCut 0.8) :
    opPi x = opPath x + opB x := by
  rw [←MatOp.add_ap, ← (hx.cone.mono (by norm_num : (0.02:ℝ) ≤ 0.8)).fixed,
    ← MatOp.mul_ap_finSupp hf, h, MatOp.mul_ap_finSupp hf]

theorem exact_factor [JointAPI] [Lower] (hx : Condition hot x) (hf : FinSupp x)
    {G R : COp WaveIx WaveIx}
    (h : (opB - opLower) ⊚ coneBump 0.1 0.2 = G ⊚ opPath ⊚ coneBump 0.1 0.2 + R) :
    opB x - opLower x = G (opPath x) + R x := by
  have e : coneBump 0.1 0.2 x = x := coneBump_fixed (by norm_num) (hx.cone.mono (by norm_num))
  rw [← MatOp.sub_ap]
  calc
    _ = ((opB - opLower) ⊚ coneBump 0.1 0.2) x := by rw [MatOp.mul_ap_finSupp hf, e]
    _ = _ := by rw [h, MatOp.add_ap, MatOp.mul_ap_finSupp hf, MatOp.mul_ap_finSupp hf, e]

end

omit [Kit] in
theorem negative [Sparse] {hot} {x : Hy Wave} {G : Hy (COp WaveIx WaveIx)}
    (s : Shift .base 1 (-1) .F .F G)
    (hx : OBall faint 1 x (budget hot)) (hh : Ev (high hot x)) :
    OBall faint 1 (G x) (fee hot) := by
  have m : OMB faint (full (0-1)) 1 G 1 := by
    simpa [Lane.wt] using (s.bound 0).mono (Budget.base_le faint)
  have u : OBall faint (full 0) x (budget hot) := by simpa using hx
  exact (m.ap₁ (discount u hh zero_le_one)).trans (net_bound hot)

omit [Kit] in
theorem coarse_cap [Sparse] {x : Hy Wave} (hx : OBall faint 1 x 1)
    (h : Ev (∀ i, m⁻¹^2 < lam i.1 → x i = 0)) :
    OBall coarse (full 1) x 1 := by
  have a : OBall faint (full 1) x (m⁻¹^2 * 1) := by
    apply hx.dom_mul_left
    intro i
    refine sway (.refl _) (h.mono fun e => ?_)
    rw [full_apply, Real.rpow_one, Wt.one_apply, one_mul]
    refine ⟨mul_nonneg (lam_pos _).le (norm_nonneg _), ?_⟩
    rcases le_or_gt (lam i.1) (m⁻¹^2) with g|g
    · exact mul_le_mul_of_nonneg_right g (norm_nonneg _)
    rw [e i g]; simp
  exact (a.mono (Budget.subpow_le_poly _ _)).trans (by aprice [huge.same_poly.1])

/-! ## Applying the cone cutoff

* Off the cone the evolution controls full regularity. So we can
  charge a small path budget on what the cutoff removes. We also
  have a dual bound on the pre-cone residual. This is enough to
  control the path norm of the output, using path recovery.
* On the cone we can replace the spatial lower-order term back by
  the dressed lower-order term: use the order-gaining factorization.
  This is how we get the final bound on the residual.
-/

variable [Pace] [Lower] [Press] [WGeo.Yard] [Cups] [Span]

structure Stove (hot : Bool) (v : Hy Veil) (φ : Hy Signal) (q : Hy ℝ)
    (Y : Hy (ℝ → Tool)) : Prop where
  fire : Fire hot v φ q
  forge : Forge hot v φ Y

namespace Stove

variable {hot : Bool} {v : Hy Veil} {φ : Hy Signal} {q : Hy ℝ} {Y : Hy (ℝ → Tool)}
variable (h : Stove hot v φ q Y)
include h

theorem large : Ev (1 ≤ q) := h.fire.range.mono fun a => a.1

variable [Sparse]

theorem qpay : q * fee hot ≺[faint] error hot := by
  price [h.fire.range, fee_discount hot]

theorem qok : q * fee hot ≲[faint] 1 := by
  have e : error hot ≲[faint] 1 := by
    cases hot <;> simp only [error, Bool.false_eq_true, ↓reduceIte] <;> price []
  aprice [e, h.qpay]

omit [Sparse] in
theorem small_to_q : fee hot ≲[faint] q * fee hot := by price [h.large]

theorem cash {x : Hy Wave} (t : Twin x (q * fee hot)) : SmallDual hot x :=
  t.fits.and (by price [h.qpay, t.size])

variable [Timing] [BaseAPI] [TimeAPI] [JointAPI] [Harness.Precise] [GraphAPI]

omit [Timing] [BaseAPI] [TimeAPI] [Sparse] [Harness.Precise] [GraphAPI] in
theorem off_high : Ev (high hot (off (pre hot v φ))) :=
  h.forge.setup.mono fun s => high_off (high_of (fun _ e => s.shop.spectrum e))

theorem off_full : OBall faint (full 1) (off (pre hot v φ)) (budget hot) := by
  have g := graph_ball (h.forge.before.trans (budget_unit hot)) h.forge.before_path
  exact ((graph_off_cone (a := 0.01) (d := 0.02) (by norm_num) (by norm_num) (by norm_num)
    h.forge.full_pre).mono (Budget.base_le faint)).trans g

theorem off_light : OBall faint 1 (off (pre hot v φ)) (fee hot) :=
  (high_atom h.off_full h.off_high).1

theorem off_X : X opPath (off (pre hot v φ)) ≲[faint] fee hot :=
  (high_atom h.off_full h.off_high).2

theorem off_path : OBall faint 1 (opPath (off (pre hot v φ))) (budget hot) :=
  to_path h.off_full

theorem off_dual [EnergyAPI] : Twin (opPath (off (pre hot v φ))) (fee hot) :=
  ⟨h.off_path.fits, sway h.off_X <| (h.off_full.fits.and EnergyAPI.dual).mono fun ⟨f, g⟩ =>
    ⟨XdualR_nonneg .., g _ f⟩⟩

theorem off_veil [PressAPI] [RecoveryAPI] :
    Twin (v.op (off (pre hot v φ))) (q * fee hot) := by
  have s : OMB coarse 1 1 v.op 1 := by
    simpa [Lane.wt] using (PressAPI.shift h.fire.basic).bound 0
  refine ⟨(s.ap₁ (h.off_light.mono (Budget.subpow_le_poly _ _))).fits, ?_⟩
  exact (RecoveryAPI.form h.fire.basic h.large h.fire.light h.off_full.fits).trans
    (by aprice [h.off_X])

omit [Harness.Precise] [GraphAPI] in
theorem error_twin [EnergyAPI] : Twin (loop (arrears hot v φ Y)) (fee hot) :=
  Twin.loop ((h.forge.setup.and h.forge.probe).mono fun ⟨s, p⟩ => s.arrears_early p)
    h.forge.arrears_budget.bite

/-! ### Post-cone budgets -/

variable [Lamp] [Recipe]

section
omit [Sparse] [Timing] [Harness.Precise] [GraphAPI]

theorem condition : Ev (Condition hot (output hot v φ)) :=
  h.forge.setup.mono fun s => s.shop.condition hot v φ

theorem cap : Ev (∀ i, m⁻¹^2 < lam i.1 → output hot v φ i = 0) :=
  h.forge.setup.mono fun s => s.shop.simple.finite hot v φ

theorem finite : Ev (FinSupp (output hot v φ)) :=
  h.cap.mono fun g => (finite_full_le _).subset fun i e =>
    le_of_not_gt fun hi => e (g i hi)

omit h [Span] [BaseAPI] [JointAPI] [TimeAPI] in
theorem split (hot : Bool) (v : Hy Veil) (φ : Hy Signal) :
    Ev (pre hot v φ - off (pre hot v φ) = output hot v φ) := by
  -- Unconditional.
  filter_upwards with i
  rw [off, sub_sub_cancel, Recipe.out]

end

theorem output_ball : OBall faint 1 (output hot v φ) 1 :=
  (h.forge.before.sub (h.off_light.trans (fee_ok hot))).congr (split hot v φ)

theorem output_path : OBall faint 1 (opPath (output hot v φ)) (budget hot) :=
  (h.forge.before_path.sub h.off_path).congr ((split hot v φ).mono fun e => by rw [← e, map_sub])

theorem output_coarse : OBall coarse (full 1) (output hot v φ) 1 :=
  coarse_cap h.output_ball h.cap

theorem factor :
    OBall faint 1 (opB (output hot v φ) - opLower (output hot v φ)) (fee hot) := by
  obtain ⟨G, R, g, r, e⟩ := Harness.Precise.factor
  have high : Ev (high hot (opPath (output hot v φ))) :=
    (h.condition.and h.forge.setup).mono fun ⟨c, s⟩ => high_path c s.shop.path
  refine ((negative g h.output_path high).add
    (negative r (h.output_ball.trans (budget_unit hot))
      (h.condition.mono fun c => high_of c.spectrum))).congr ?_
  filter_upwards [e, h.condition, h.finite] with i f c x
  exact (exact_factor c x f).symm

theorem lower_diff :
    OBall faint 1 (opB (output hot v φ) - opLower (pre hot v φ)) (fee hot) :=
  (h.factor.sub (lower_ball h.off_light)).congr
    ((split hot v φ).mono fun e => by rw [← e, map_sub, map_sub]; abel)

/-! ### Residuals -/

theorem base_twin [EnergyAPI] :
    Twin (opPath (output hot v φ) - (driver hot v φ - v.op (pre hot v φ))) (fee hot) := by
  apply (h.error_twin.sub h.off_dual).congr
  filter_upwards [split hot v φ, h.forge.equation] with i s e
  rw [← s, map_sub, show opPath (pre hot v φ) = _ from eq_sub_of_add_eq e]
  abel

variable [EnergyAPI] [RecoveryAPI] [PressAPI]

theorem driven :
    Twin (opPath (output hot v φ) + v.op (output hot v φ) - driver hot v φ)
      (q * fee hot) := by
  apply ((h.base_twin.trans h.small_to_q).sub h.off_veil).congr
  filter_upwards [split hot v φ] with i s
  rw [← s, map_sub, map_sub]
  abel

theorem residual [KitBasic] :
    SmallDual hot (opPi (output hot v φ) + v.op (output hot v φ) - loop φ -
      loop (broke hot v φ)) := by
  apply h.cash
  apply (h.driven.add ((Twin.from_ball h.lower_diff).trans h.small_to_q)).congr
  filter_upwards [KitBasic.pi_cone, h.condition, h.finite] with i e c f
  rw [exact_pi c f e, driver]
  abel

theorem recovery_hard : X opPath (output hot v φ) ≲[faint] q ^ 4 := by
  have b : Twin (opPath (output hot v φ) + v.op (output hot v φ)) 1 :=
    ((h.driven.trans h.qok).add (Twin.from_ball h.forge.driver_ball)).congr
      (.of_forall (sub_add_cancel ..))
  apply (RecoveryAPI.recovery h.fire.basic h.fire.scalar h.large h.fire.light h.output_coarse 0).trans
  aprice [b.size, h.output_ball.norm]

omit [RecoveryAPI] [PressAPI] [GraphAPI] [Lamp] [Recipe] [EnergyAPI] in
theorem base_source (e : hot = false) :
    OBall faint 1 (driver hot v φ - v.op (pre hot v φ)) 1 := by
  subst hot
  exact h.forge.driver_ball.sub h.forge.veil

omit [PressAPI] in
theorem recovery_medium (e : hot = false) :
    X opPath (output hot v φ) ≲[faint] 1 := by
  have b : Twin (opPath (output hot v φ)) 1 :=
    ((h.base_twin.trans (fee_ok hot)).add (Twin.from_ball (h.base_source e))).congr
      (.of_forall (sub_add_cancel ..))
  apply (RecoveryAPI.free h.output_coarse 0).trans
  aprice [b.size, h.output_ball.norm]

/-! ### Slice comparison -/

section
omit [RecoveryAPI] [PressAPI]

theorem close : Ev (∀ t, wnorm 1 (atTime (output hot v φ) t -
    taper (foldTime t) • pulse v φ (foldTime t)) ≤ error hot) := by
  have g := fee_pay (stack h.forge.drift_budget.bite (times h.off_X 2))
  filter_upwards [g, h.forge.setup, h.forge.probe, split hot v φ, EnergyAPI.energy,
    h.off_full.fits] with i g s p eqn ke f t
  have b : Fits 1 (atTime (pre hot v φ) t) := by
    rw [s.slice]
    exact s.early.narrow.fits trivial
  have c : Fits 1 (pulse v φ (foldTime t)) := s.all_times.narrow.fits trivial
  rw [← eqn, map_sub, Pi.sub_apply, sub_right_comm]
  exact (((b.sub (c.rsmul _)).self.mono (s.close p t)).sub (ke _ f t)).wnorm_le.trans g

theorem energy (t : Hy ℝ) :
    wnorm 1 (atTime (output hot v φ) t) ≲[faint] 1 := by
  have e : error hot ≲[faint] 1 := by
    cases hot <;> simp only [error, Bool.false_eq_true, ↓reduceIte] <;> price []
  apply sway (stack e (h.forge.energy (foldTime t)))
  filter_upwards [h.close, h.forge.setup, h.output_coarse.fits, EnergyAPI.energy] with i c s f ke
  have b : Fits 1 (atTime (output hot v φ) t) := (ke _ f t).fits
  have p : Fits 1 (pulse v φ (foldTime t)) := s.all_times.narrow.fits trivial
  have y := p.rsmul (taper (foldTime t))
  have l := ((b.sub y).self.mono (c t)).add (y.self.mono (unit_rsmul p (taper_le _)))
  rw [sub_add_cancel] at l
  exact ⟨wnorm_nonneg .., l.wnorm_le⟩

end

/-! ### Collect results (except the end and tail bounds) -/

theorem flame [KitBasic]
    (early : ∀ t : Hy ℝ, Ev (foldTime t ∉ Set.Icc (-0.1) (2.1 * noon)) →
      wnorm 1 (atTime (output hot v φ) t) ≺[coarse] 1)
    (tail : ∀ t : Hy ℝ, wnorm 1 (tail t (atTime (output hot v φ) t)) ≺[coarse] 1) :
    Flame hot v φ q where
  condition := h.condition
  energy := h.energy
  path := by cases hot; exact h.recovery_medium rfl; exact h.recovery_hard
  early := early
  high := tail
  residual := ⟨_, h.forge.setup.mono fun s => s.broke_taper, h.forge.taper_bill, h.residual⟩
  drive := ⟨_, h.forge.driver_ball.fits, h.forge.driver_ball.norm, h.cash h.driven⟩

end Stove

variable [Sparse] [Timing] [JointAPI] [BaseAPI] [TimeAPI] [Stage] [Harness.Path]
  [Harness.Precise] [PressAPI] [CupsAPI] [Marker]

theorem stove {hot : Bool} {v : Hy Veil} {φ : Hy Signal} {q : Hy ℝ}
    (h : Fire hot v φ q) :
    ∃ Y : Hy (ℝ → Tool), Stove hot v φ q Y :=
  (forge h).imp fun _ f => ⟨h, f⟩

variable [GraphAPI] [Lamp] [Recipe] [EnergyAPI]

omit [Span] in
theorem plus : FlamePlusAPI where
  base_drive h := by
    obtain ⟨_, s⟩ := stove h
    have b := s.base_source rfl
    exact ⟨_, b.fits, b.norm, s.cash (s.base_twin.trans s.small_to_q)⟩

theorem flicker {hot : Bool} {v : Hy Veil} {φ : Hy Signal} {q : Hy ℝ} (h : Fire hot v φ q) :
    Flicker hot v φ := by
  obtain ⟨_, s⟩ := stove h
  exact s.forge.flicker s.close

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Para.plus

section

open Micro RM Ultra Years Lamp Action Set Filter
open scoped Tariff Years.TimePrice Topology ContDiff

/-! ## Localization: a time pin

It remains to show that the cone cutoff generates only negligible
tails out of the desired time-frequency region. We'll test it
repeatedly against a short smooth cutoff in time.
-/

def knot (s : ℝ) : ℂ := Complex.ofReal (Ramp.step (1 - (100*s)^2))

theorem knot_zero : knot 0 = 1 := by
  rw [knot, mul_zero, sq, zero_mul, sub_zero, Ramp.step_one le_rfl, Complex.ofReal_one]

theorem knot_far {s : ℝ} (h : 1/100 ≤ |s|) : knot s = 0 := by
  have g := sq_le_sq.mpr ((abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100)).le.trans h)
  rw [knot, Ramp.step_zero (by rarith [g]), Complex.ofReal_zero]

theorem knot_smooth : ContDiff ℝ ∞ knot :=
  Complex.ofRealCLM.contDiff.comp (Ramp.step_smooth.comp (by fun_prop))

theorem knot_cm : Cm ESU ∞ (fun p => knot p.1) := by
  exact ESU.cm_fst.postcomp knot_smooth

section
variable [Period]

def pin (t s : ℝ) : ℂ := knot (fold (s - t))

theorem pin_self (t) : pin t t = 1 := by rw [pin, sub_self, fold_zero, knot_zero]

theorem pin_per (t) : Function.Periodic (pin t) Period.len := fun s => by
  rw [pin, add_sub_right_comm, fold_periodic]; rfl

theorem pin_loc (t s : ℝ) :
    ∃ a : ℝ, |s+a| ≤ 1 ∧ pin t =ᶠ[𝓝 s] fun r => knot (r+a) := by
  have e : ∀ᶠ r in 𝓝 s, |r-s| < (1/2 : ℝ) :=
    (continuous_id.sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  by_cases h : arc s t ≤ 1
  · obtain ⟨k, hk⟩ := exists_fold (s-t)
    rw [arc, hk, sub_eq_add_neg, add_assoc] at h
    refine ⟨_, h, ?_⟩
    filter_upwards [e] with r hr
    rw [pin, ← fold_add_zsmul (r-t) k, sub_eq_add_neg, add_assoc, fold_self]
    rw [abs_lt]
    obtain ⟨l, u⟩ := abs_le.mp h
    obtain ⟨i, j⟩ := abs_lt.mp hr
    constructor <;> rarith [four_le_len, l, u, i, j]
  · refine ⟨1-s, by simp, ?_⟩
    filter_upwards [e] with r hr
    have g := arc_triangle s r t
    rw [arc_comm s r] at g
    have l := abs_lt.mp hr
    have q := arc_le r s
    rw [pin, knot_far (show _ ≤ arc r t from ?_), knot_far]
    · rarith [l.1, le_abs_self (r+(1-s))]
    · rarith [q, g, h, hr]

theorem pin_smooth (t) : ContDiff ℝ ∞ (pin t) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  obtain ⟨a, _, e⟩ := pin_loc t s
  exact (knot_smooth.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq e

end

theorem pin_uniform (l : List (Fin 4)) :
    ∃ C : ℝ, ∀ [Period] (t : ℝ) (p : ESU),
      ‖Ederivs l (fun q => pin t q.1) p‖ ≤ C := by
  have k : IsCompact ((Icc (-1) 1) ×ˢ (@univ S3) : Set ESU) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := k.exists_bound_of_continuousOn
    (knot_cm.Ederivs l).continuous.continuousOn
  refine ⟨C, ?_⟩
  intro _ t p
  obtain ⟨a, h, e⟩ := pin_loc t p.1
  have f : Ederivs l (fun q => pin t q.1) p =
      Ederivs l (fun q => knot q.1) (ESU.shift a p) := by
    rw [← Ederivs_shift]
    exact frDs_congr _ _ (e.comp_tendsto continuous_fst.continuousAt)
  rw [f]
  exact hC _ ⟨abs_le.mp h, trivial⟩

theorem pin_coeff [HPeriod] (b : Budget) (t : Hy ℝ) :
    Coeff b 1 (fun p => pin t p.1) := by
  refine ⟨.of_forall ?_, fun k => .of_forall (ESU.cm_fst.postcomp
    ((pin_smooth _).of_le (by exact_mod_cast (@le_top _ _ _ (k : ℕ∞))))), fun l p => ?_⟩
  · exact fun _ => pin_per _ _
  obtain ⟨C, h⟩ := pin_uniform l
  exact sway (by aprice []) (.of_forall ⟨norm_nonneg _, h t p⟩)

/-- The input vanishes near our chosen time. -/
def Gap [Period] (t : ℝ) (x : Wave) : Prop :=
  ∀ s, arc s t ≤ 1/100 → atTime x s = 0

section
variable [Period] [BaseAPI]

def pinOp (t : ℝ) : COp WaveIx WaveIx := scalarOp fun p => pin t p.1

theorem pin_maps (t) : MMaps 1 1 (pinOp t) := by
  exact mmaps_scalarOp (memLp_cylVol ((pin_smooth t).continuous.comp continuous_fst))

variable [TimeAPI]

omit [BaseAPI] in
theorem pin_at (t) {x : Wave} (hx : Fits 1 x) (s) :
    atTime (pinOp t x) s = pin t s • atTime x s :=
  atTime_scalarOp_time (pin_per t) ((pin_smooth t).differentiable (by simp))
    (sliceable_of_one hx) _

theorem Gap.pin_zero {t} {x : Wave} (g : Gap t x) (hx : Fits 1 x) :
    pinOp t x = 0 := by
  have z : atTime (pinOp t x) = 0 := by
    funext s
    rw [Pi.zero_apply, pin_at _ hx]
    by_cases h : arc s t ≤ 1/100
    · rw [g _ h, smul_zero]
    rw [pin, knot_far (not_le.mp h).le, zero_smul]
  rw [← byTime_atTime (sliceable_of_one ((pin_maps t).ap hx)), z, map_zero]

theorem Gap.step {t} {x : Wave} (g : Gap t x) (hx : Fits 1 x)
    {T : COp WaveIx WaveIx} (m : MMaps 1 1 T) :
    atTime ((pinOp t ⊚ T - T ⊚ pinOp t) x) t = atTime (T x) t := by
  rw [MatOp.sub_ap, (pin_maps t).mul_ap m hx, m.mul_ap (pin_maps t) hx,
      g.pin_zero hx, map_zero, sub_zero, pin_at _ (m.ap hx), pin_self, one_smul]

end

section
variable [HPeriod]

def nails (t : Hy ℝ) (n : ℕ) : List RM.Probe :=
  List.replicate n (.scalar fun p => pin t p.1)

def drill [UIdx] (t : Hy ℝ) (n : ℕ) : COp WaveIx WaveIx :=
  adWord (nails t n) gate

theorem drill_zero [UIdx] (t : Hy ℝ) : drill t 0 = gate := by simp [drill, nails]

theorem drill_succ [UIdx] (t : Hy ℝ) (n : ℕ) :
    drill t (n+1) = pinOp t ⊚ drill t n - drill t n ⊚ pinOp t := by
  rw [drill, nails, List.replicate_succ, adWord_cons]
  rfl

theorem drilled [JointAPI] [BaseAPI] [TimeAPI] [UIdx] (t : Hy ℝ) (n : ℕ)
    {x : Wave} (g : Gap t x) (hx : Fits 1 x) :
    MMaps 1 1 (drill t n) ∧ atTime (drill t n x) t = atTime (gate x) t := by
  induction n with
  | zero =>
    rw [drill_zero]
    exact ⟨by simpa using (mbd_coneBump_full 0.01 0.02 0).maps, rfl⟩
  | succ n ih =>
    rw [drill_succ]
    exact ⟨((pin_maps t).mul ih.1).sub (ih.1.mul (pin_maps t)),
      (g.step hx ih.1).trans ih.2⟩

theorem drill_shift [ConeAPI] (t : Hy ℝ) (n : ℕ) (b : Budget) :
    Shift b 1 (-(n : ℝ)) .F .F (drill t n) := by
  have h : Rough .base 1 0 .F .F gate := rough_cone (by norm_num) (by norm_num) (by norm_num) _ _
  have v : ∀ g ∈ nails t n, RM.Probe.Valid true b g := by
    intro g hg
    rw [nails, List.mem_replicate] at hg
    rw [hg.2]
    exact pin_coeff b t
  have e : gainWord (nails t n) = n := by simp [nails, gainWord, RM.Probe.gain]
  simpa only [drill, e, zero_sub] using h.test (Budget.base_le b) _ v

end

variable [Request] [Design] [Scene]

section
variable [Sparse]

theorem arbitrarily_light {x a : Hy ℝ}
    (p : Ev (0 < a)) (ha : 1 ≺[faint] a)
    (hx : ∀ n : ℕ, x ≲[faint] a ^ (-(n : ℝ))) :
    x ≺[coarse] 1 := by
  obtain ⟨ε, s, g, h⟩ := huge.strict_subpow_iff.mp ha
  obtain ⟨b, e⟩ := std_zero_iff.mp s
  have bp : 0 < b := by
    obtain ⟨_, g', e'⟩ := (g.and e).exists
    exact e' ▸ g'
  apply huge.strict_poly_iff.mpr
  intro d t
  obtain ⟨r, f⟩ := std_zero_iff.mp t
  obtain ⟨n, hn⟩ := exists_nat_gt (r/b)
  have u : Ev (m⁻¹ ^ d ≤ a ^ (n : ℝ)) := by
    filter_upwards [p, h, e, f, huge.one_lt] with i pi hi ei fi gi
    rw [abs_one, mul_one, abs_of_pos pi, ei] at hi
    rw [fi]
    calc
      _ ≤ m⁻¹ ^ (b * n) := Real.rpow_le_rpow_of_exponent_le gi.le
        (by rw [mul_comm]; exact ((div_lt_iff₀ bp).mp hn).le)
      _ ≤ _ := by rw [Real.rpow_mul (zero_le_one.trans gi.le)]
                  exact Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans gi.le) _) hi.le
                    (Nat.cast_nonneg _)
  price [p, u, hx (n+1), ha]

variable [BaseAPI] [JointAPI] [TimeAPI] [ConeAPI]

theorem invisible {hot : Bool} {t : Hy ℝ} {x : Hy Wave} (hx : OBall faint 1 x 1)
    (g : Ev (Gap t x)) (hh : Ev (high hot x)) :
    wnorm 1 (atTime (gate x) t) ≺[coarse] 1 := by
  apply arbitrarily_light (.of_forall (lo_pos hot))
  · cases hot <;> simp only [lo, Bool.false_eq_true, ↓reduceIte] <;> price []
  intro n
  have b : OBall faint (full (-(n : ℝ))) x (lo hot ^ (-(n : ℝ))) := by
    have a : OBall faint (full 0) x 1 := by simpa using hx
    simpa using discount a hh (Nat.cast_nonneg n)
  have m : OMB faint (full (-(n:ℝ))) (full 1) (drill t (n+1)) 1 := by
    simpa [Lane.wt] using (drill_shift t (n+1) faint).bound 1
  have y := m.ap₁ b
  refine sway (times y.norm 4) ?_
  filter_upwards [g, hx.fits, y.fits] with i g f v
  rw [← (drilled t (n+1) g f).2]
  exact ⟨wnorm_nonneg ..,
    (ball_atTime_one (v.self.wmono (temp_le_full zero_le_one)) _).wnorm_le⟩

end

/-! ## Time-frequency tails -/

open RM.MatOp hiding neg_mul mul_zero zero_mul one_mul mul_one

variable [Pace] [Span]

section
variable [UIdx]

def tailGate (t : ℝ) : COp WaveIx WaveIx :=
  diag fun i => if ceiling t < slam i.1.2 then 1 else 0

theorem tail_gate (t) (x : Wave) (i) :
    tailGate t x i = if ceiling t < slam i.1.2 then x i else 0 := by
  rw [tailGate, diag_ap]
  split <;> simp

theorem tail_at [TimeAPI] (t s) (x : Wave) :
    atTime (tailGate t x) s = tail t (atTime x s) := by
  let f : Slot → ℂ := fun i => if ceiling t < slam i.1 then 1 else 0
  have e : tailGate t = fiberOp (fun _ => diag f) := (fiberOp_diag (fun _ => f)).symm
  rw [e, atTime_rowFin (.diag _)]
  funext i
  rw [diag_ap, tail]
  simp only [f]
  split <;> simp

theorem tail_cross [JointAPI] (t) (x : Wave) :
    gate (tailGate t x) = tailGate t (gate x) := by
  rw [tailGate, ←mul_diag_ap, ←diag_mul_ap]
  apply congrArg (fun T : COp WaveIx WaveIx => T x)
  apply MatOp.ext
  intro j i
  rw [mul_diag_get, diag_mul_get]
  by_cases e : gate.get j i = 0
  · simp [e]
  rw [(gate_support e).1, mul_comm]

theorem tail_high {hot} {x : Wave} (h : high hot x) (t) : high hot (tailGate t x) := by
  intro i
  rw [tail_gate]
  split
  · exact h i
  simp

end

theorem tail_ball {x : Hy Wave} (hx : OBall faint 1 x 1) (t : Hy ℝ) :
    OBall faint 1 (tailGate t x) 1 := by
  apply hx.dom
  intro i
  refine sway (.refl _) ?_
  filter_upwards with j
  rw [tail_gate, Wt.one_apply, one_mul, one_mul]
  refine ⟨norm_nonneg _, ?_⟩
  split
  · exact le_rfl
  simp

omit [Span] in
theorem halo [UIdx] (w : Wrap) {t s} (h : arc s t ≤ 1/100) (hs : foldTime s ∈ hours) :
    foldTime t ∈ Icc (-0.1) (2.1 * noon) := by
  change 0 ≤ fold s ∧ fold s ≤ 2 * noon at hs
  rw [arc_comm, arc] at h
  obtain ⟨l, u⟩ := abs_le.mp h
  have b : |fold s + fold (t-s)| < Period.len / 2 := by
    have a : 2 * noon < Period.len / 4 := w.room
    rw [abs_lt]
    constructor <;> rarith [hs.1, hs.2, l, u, a, w.late]
  change fold t ∈ _
  have f := fold_self b
  rw [fold_add_fold, fold_fold_add, add_sub_cancel] at f
  rw [f]
  constructor <;> linarith only [hs.1, hs.2, l, u, w.late]

variable [Kit] [Harness.Lower] [Press] [WGeo.Yard] [Cups] [BaseAPI] [TimeAPI] [JointAPI]

section
variable [UIdx] {hot : Bool} {v : Veil} {φ : Signal}

omit [Span] in
theorem early_gap (h : Setup hot v φ) {t} (ht : foldTime t ∉ Icc (-0.1) (2.1 * noon)) :
    Gap t (pre hot v φ) :=
  fun s hs => by rw [h.slice, h.early.vanishes (fun g => ht (halo h.wrap hs g))]

end

variable [Sparse] [Timing] [Lamp] [Recipe]

namespace Stove
variable {hot : Bool} {v : Hy Veil} {φ : Hy Signal} {q : Hy ℝ} {Y : Hy (ℝ → Tool)}
variable (h : Stove hot v φ q Y)
include h

omit [Lamp] [Recipe] in
theorem high_gap (t : Hy ℝ) :
    Ev (Gap t (tailGate t (pre hot v φ))) := by
  have e : Ev (1/100 ≤ d ^ (-4 : ℝ)) := by price []
  filter_upwards [h.forge.setup, shield hot h.fire.full, e] with j g a b s hs
  rw [tail_at, g.slice]
  funext i
  rw [tail, Pi.zero_apply]
  split
  · rename_i ht
    by_cases f : foldTime s ∈ hours
    · rw [fade_eq _ f, Pi.smul_apply]
      suffices z : core hot v φ (foldTime s) i = 0 by rw [z, smul_zero]
      by_contra! y
      obtain ⟨p, u, w⟩ := g.shop.seen f y
      have l : arc (fold s) t ≤ d ^ (-4 : ℝ) := by rw [arc_fold_left]; exact hs.trans b
      rarith [a _ f t l p u, (abs_le.mp w).2, ht]
    rw [g.early.vanishes f]; rfl
  · rfl

omit [Lamp] [Recipe] [BaseAPI] [TimeAPI] [Sparse] [Timing] in
theorem high_pre : Ev (high hot (pre hot v φ)) :=
  h.forge.setup.mono fun g => high_of (fun _ e => g.shop.spectrum e)

variable [ConeAPI]

theorem early_tail (t : Hy ℝ) (ht : Ev (foldTime t ∉ Icc (-0.1) (2.1 * noon))) :
    wnorm 1 (atTime (output hot v φ) t) ≺[coarse] 1 := by
  simp only [Recipe.out]
  exact invisible h.forge.before
    ((h.forge.setup.and ht).mono fun ⟨s, e⟩ => early_gap s e) h.high_pre

theorem high_tail (t : Hy ℝ) :
    wnorm 1 (tail t (atTime (output hot v φ) t)) ≺[coarse] 1 := by
  simp only [← tail_at, Recipe.out, ← tail_cross]
  exact invisible (tail_ball h.forge.before t) (h.high_gap t)
    (h.high_pre.mono fun g => tail_high g _)

end Stove

/-! ## The flame contract -/

omit [Span] in
theorem cooked [Stage] [Harness.Path] [Harness.Precise] [PressAPI]
    [CupsAPI] [Marker] [EnergyAPI] [GraphAPI] [RecoveryAPI] [ConeAPI] [KitBasic] :
    FlameAPI where
  flame h := by
    obtain ⟨_, s⟩ := stove h
    exact s.flame s.early_tail s.high_tail
  flicker := flicker

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Para.cooked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para
