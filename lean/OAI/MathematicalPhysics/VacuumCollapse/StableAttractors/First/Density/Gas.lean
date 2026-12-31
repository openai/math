module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Packing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Similarity.CycleSimilarityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstReductionGasIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra

/-!
# Colored gas and linear response

For mode density.

* Colored gas fields ``Color.Spectrum``, ``Color.IsGas``.
* ``Ctx.adv`` and ``Ctx.carry``: variation of gas transport.
* ``Ctx.residual`` (transport) and ``Ctx.defect`` (Einstein);
  conservation law ``Ctx.conserve``; admissible response ``Ctx.Ready``.
* Moment estimates, short bands, and the pulse property.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density

set_option autoImplicit false
set_option synthInstance.maxSize 512

open scoped Accelerate FastCLM
open Switchboard

open Set Filter Topology Function Red

/-! ## Gas on ray space -/

abbrev PhasePt (d : ℕ) := X d × X 3

/-- Working domain (may still be dark). -/
def Live {d} (z : PhasePt d) := z.1 ≠ 0 ∧ z.2 ≠ 0

def unitSet (d) : Set (PhasePt d) := {z | len z.1 = 1 ∧ len z.2 = 1}

/-- Scale position (exponential shrinking convention) and momentum. -/
def squeeze {d} (t a : ℝ) (z : PhasePt d) : PhasePt d :=
  (Real.exp (-t) • z.1, a • z.2)

variable {d : ℕ} {z : PhasePt d}

theorem unit_compact (d) : IsCompact (unitSet d) :=
  (isCompact_shell d).prod (isCompact_shell _)

theorem unit_live (hz : z ∈ unitSet d) : Live z :=
  ⟨ne_zero_of_mem_shell hz.1, ne_zero_of_mem_shell hz.2⟩

theorem Live.ev (hz : Live z) : ∀ᶠ u in 𝓝 z, Live u :=
  (continuousAt_fst.eventually_ne hz.1).and (continuousAt_snd.eventually_ne hz.2)

theorem Live.lenX (hz : Live z) : 0 < len z.1 := len_pos.mpr hz.1

theorem Live.lenP (hz : Live z) : 0 < len z.2 := len_pos.mpr hz.2

theorem live_squeeze {a : ℝ} (ha : 0 < a) (t) :
    Live (squeeze t a z) ↔ Live z := by
  simp [Live, squeeze, Real.exp_ne_zero, ha.ne']

theorem Live.scale (hz : Live z) {a : ℝ} (ha : 0 < a) (t) :
    Live (squeeze t a z) := (live_squeeze ha t).mpr hz

theorem Live.unit (hz : Live z) :
    ∃ u ∈ unitSet d, ∃ (t a : ℝ), 0 < a ∧ z = squeeze t a u := by
  refine ⟨(ang z.1, ang z.2), ⟨len_ang hz.1, len_ang hz.2⟩,
    -Real.log (len z.1), len z.2, hz.lenP, ?_⟩
  simp [squeeze, Real.exp_log hz.lenX, len_smul_ang]

def whirl (q : X 4) (z : RayPt) : RayPt := (Spin.actT q z.1, Spin.act q z.2)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalize momentum weight so size can be controlled globally. -/
def lit (w : ℕ) (f : PhasePt d → E) (z : PhasePt d) := len z.2 ^ w • f z

theorem lit_unit {w : ℕ} {f : PhasePt d → E} (h : len z.2 = 1) :
    lit w f z = f z := by simp [lit, h]

theorem lit_scale {w : ℕ} {f g : PhasePt d → E}
    {t a : ℝ} (ha : 0 < a) (h : f (squeeze t a z) = a⁻¹ ^ w • g z) :
    lit w f (squeeze t a z) = lit w g z := by
  rw [lit, h, smul_smul, squeeze, len_smul, abs_of_pos ha, ← mul_pow]
  rw [mul_comm a, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  rfl

theorem Live.lit {w : ℕ} {k : ℕ∞} {f : PhasePt d → E} (hz : Live z)
    (hf : CAt k f z) : CAt k (lit w f) z :=
  (((contDiffAt_len hz.2).comp z contDiffAt_snd).pow _).smul hf

omit [NormedSpace ℝ E] in
theorem unit_bound {f : PhasePt d → E} (hf : ∀ u, Live u → ContinuousAt f u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ unitSet d, ‖f u‖ ≤ M := by
  obtain ⟨m, h⟩ := (unit_compact d).exists_bound_of_continuousOn
    (fun x hx => (hf x (unit_live hx)).continuousWithinAt)
  exact ⟨max m 0, le_max_right .., fun x hx => (h x hx).trans (le_max_left ..)⟩
end

namespace Color
variable (c : Color)

abbrev Scalar := c.V →L[ℝ] ℝ

def phaseCost := 1 + ‖c.J‖

theorem phaseCost_nonneg : 0 ≤ c.phaseCost := by unfold phaseCost; positivity

theorem phase_le (u : c.Scalar) (t) : ‖u.comp (c.phase t)‖ ≤ ‖u‖ * c.phaseCost :=
  (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg_left (norm_swing ..) (norm_nonneg _))

/-- Colored scalar on ray space, packaged pointwise as CLMs for estimates. -/
abbrev Spectrum (d) := PhasePt d → c.Scalar

/-- Colored gas field of momentum weight w. -/
structure IsGas (k : ℕ∞) (w : ℕ) (f : c.Spectrum d) : Prop where
  zero {z : PhasePt d} (hz : ¬ Live z) : f z = 0
  reg {z : PhasePt d} (hz : Live z) : CAt k f z
  scale {a : ℝ} (ha : 0 < a) (t z) :
    f (squeeze t a z) = a⁻¹ ^ w • (f z).comp (c.phase t)

def Rotates (f : c.Spectrum 4) : Prop :=
  ∀ ⦃q : X 4⦄, len q = 1 → ∀ ⦃z : RayPt⦄, z.1 ∈ through →
    f (whirl q z) = (f z).comp (c.act q)

/-- Curried form; test on a single color. -/
def test (f : c.Spectrum d) (v : c.V) (x : X d) (p : X 3) := f (x, p) v

def capture (u : c.V → X d → X 3 → ℝ) : c.Spectrum d :=
  fun z => liftL (fun v => u v z.1 z.2)

variable {c} {k : ℕ∞} {w : ℕ} {f g : c.Spectrum d}

theorem test_lin (f : c.Spectrum d) (v v' : c.V) (a b : ℝ) :
    c.test f (a • v + b • v') = a • c.test f v + b • c.test f v' := by
  funext x p
  simp only [test, Pi.add_apply, Pi.smul_apply, map_add, map_smul]

theorem gas_ext (h : ∀ v, c.test f v = c.test g v) : f = g :=
  funext fun _ => ContinuousLinearMap.ext fun v => congrFun (congrFun (h v) _) _

theorem test_add (f g : c.Spectrum d) (v) :
    c.test (f+g) v = c.test f v + c.test g v := rfl

theorem test_smul (f : c.Spectrum d) (v) (a : ℝ) :
    c.test (a • f) v = a • c.test f v := rfl

theorem test_capture {u : c.V → X d → X 3 → ℝ} (h : Linear u) (v) :
    c.test (c.capture u) v = u v := by
  funext x p
  apply liftL_apply
  exact fun _ _ _ _ => congrFun (congrFun (h ..) x) p

theorem gas_zero : c.IsGas (d := d) k w 0 where
  zero _ := rfl
  reg _ := contDiffAt_const
  scale _ _ _ := by simp

theorem IsGas.lower (hf : c.IsGas k w f) {j} (le : j ≤ k) : c.IsGas j w f :=
  {hf with reg := fun hz => (hf.reg hz).lower le}

theorem IsGas.add (hf : c.IsGas k w f) (hg : c.IsGas k w g) : c.IsGas k w (f + g) where
  zero hn := by rw [Pi.add_apply, hf.zero hn, hg.zero hn, add_zero]
  reg hz := (hf.reg hz).add (hg.reg hz)
  scale ha t z := by rw [Pi.add_apply, hf.scale ha, hg.scale ha, ← smul_add]; rfl

theorem IsGas.smul (hf : c.IsGas k w f) (t : ℝ) : c.IsGas k w (t • f) where
  zero hn := by rw [Pi.smul_apply, hf.zero hn, smul_zero]
  reg hz := (contDiffAt_const (c := t)).smul (hf.reg hz)
  scale ha r z := by rw [Pi.smul_apply, hf.scale ha, smul_comm]; rfl

theorem rotates_zero : c.Rotates 0 := fun _ _ _ _ => rfl

section
variable {f g : c.Spectrum 4}

theorem Rotates.add (hf : c.Rotates f) (hg : c.Rotates g) : c.Rotates (f + g) :=
  fun _ hq _ hz => by rw [Pi.add_apply, hf hq hz, hg hq hz]; rfl

theorem Rotates.smul (hf : c.Rotates f) (t : ℝ) : c.Rotates (t • f) :=
  fun _ hq _ hz => by rw [Pi.smul_apply, hf hq hz]; rfl

theorem Rotates.test (hf : c.Rotates f) {q : X 4} (hq : len q = 1)
    {x} (hx : x ∈ through) (v p) :
    c.test f v (Spin.actT q x) (Spin.act q p) = c.test f (c.act q v) x p :=
  DFunLike.congr_fun (hf hq (z := (x, p)) hx) v
end

namespace IsGas

variable (hf : c.IsGas k w f)
include hf

theorem regular (v) : RegularGas k w (c.test f v) where
  zeroX p := by rw [test, hf.zero (by simp [Live])]; rfl
  zeroP x := by rw [test, hf.zero (by simp [Live])]; rfl
  hom x p t ht := by
    have h := DFunLike.congr_fun (hf.scale ht 0 (x, p)) v
    simpa [test, squeeze, c.phase_zero] using! h
  reg x p hx hp := (hf.reg (z := (x, p)) ⟨hx, hp⟩).clm_apply (contDiffAt_const (c := v))

theorem dilation (v) (t : ℝ) (x p) :
    c.test f v (Real.exp (-t) • x) p = c.test f (c.phase t v) x p := by
  have h := DFunLike.congr_fun (hf.scale zero_lt_one t (x, p)) v
  simpa [test, squeeze] using! h

theorem lit_squeeze {a : ℝ} (ha : 0 < a) (t z) :
    lit w f (squeeze t a z) = (lit w f z).comp (c.phase t) :=
  lit_scale (g := fun z => (f z).comp (c.phase t)) ha (hf.scale ha t z)

theorem lit_dead {z} (hn : ¬ Live z) : lit w f z = 0 := by rw [lit, hf.zero hn, smul_zero]

theorem lit_le {a : ℝ} (ha : 0 < a) (t z) :
    ‖lit w f (squeeze t a z)‖ ≤ ‖lit w f z‖ * c.phaseCost := by
  rw [hf.lit_squeeze ha]
  exact c.phase_le ..

theorem bound : ∃ M : ℝ, ∀ z, ‖lit w f z‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := unit_bound (fun _ hz => (hf.reg hz).continuousAt)
  refine ⟨M * c.phaseCost, fun z => ?_⟩
  by_cases hz : Live z
  · obtain ⟨u, hu, t, a, ha, rfl⟩ := hz.unit
    apply (hf.lit_le ha t u).trans
    rw [lit_unit hu.2]
    exact mul_le_mul_of_nonneg_right (h u hu) c.phaseCost_nonneg
  · rw [hf.lit_dead hz, norm_zero]; exact mul_nonneg hM c.phaseCost_nonneg

theorem gas (le : 1 ≤ k) (v) : Gas w (c.test f v) :=
  let r := (hf.lower le).regular v
  ⟨r.zeroX, r.zeroP, r.hom, r.reg, by
    obtain ⟨M, hM⟩ := hf.bound
    refine ⟨M * ‖v‖, fun x p hp => ?_⟩
    have h := hM (x, p)
    rw [lit_unit (z := (x, p)) hp] at h
    exact (ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

end IsGas

end Color

namespace RegularGas
variable {f : X d → X 3 → ℝ} {w} {k : ℕ∞} (hf : RegularGas k w f)
include hf

theorem lower {j} (le : j ≤ k) : RegularGas j w f :=
  ⟨hf.toRepGas, fun _ _ hx hp => (hf.reg _ _ hx hp).lower le⟩

theorem zero {z} (hn : ¬ Live z) : f z.1 z.2 = 0 := by
  by_cases h : z.1 = 0
  · rw [h, hf.zeroX]
  · rw [show z.2 = 0 from by_contra fun k => hn ⟨h, k⟩, hf.zeroP]

theorem continuousP (x p) (hp : p ≠ 0) : ContinuousAt (f x) p := by
  by_cases hx : x = 0
  · rw [hx, show f 0 = fun _ => 0 from funext hf.zeroX]; exact continuousAt_const
  · exact (hf.reg _ _ hx hp).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

theorem diff (le : 1 ≤ k) {x p} (hx : x ≠ 0) (hp : p ≠ 0) :
    DifferentiableAt ℝ (uncurry f) (x, p) :=
  ((hf.lower le).reg _ _ hx hp).differentiableAt (by simp)

theorem thaw : Thaws k f f := thaws_const.mpr hf.reg
end RegularGas

theorem Color.gas_of {c : Color} {f : c.Spectrum 4} {k : ℕ∞} {w}
    (h : ∀ v, RegularGas k w (c.test f v))
    (scale : ∀ v t, Gear.scale (Real.exp (-t)) (c.test f v) = c.test f (c.phase t v)) :
    c.IsGas k w f where
  zero hn := ContinuousLinearMap.ext fun v => (h v).zero hn
  reg hz := atL fun v => (h v).reg _ _ hz.1 hz.2
  scale ha t z := by
    refine ContinuousLinearMap.ext fun v => ?_
    exact (congrFun (congrFun (scale v t) _) _).trans ((h _).hom z.1 z.2 _ ha)

namespace Ctx
variable (s : Ctx)

/-- Background brightness, also normalized in momentum. -/
def brightness (z : RayPt) := lit 4 (uncurry s.b) z

theorem lit_b {a : ℝ} (ha : 0 < a) (t z) :
    s.brightness (squeeze t a z) = s.brightness z :=
  lit_scale ha <| (congrFun (s.b_css _ (Real.exp_pos _)) _).trans (s.b_reg.hom _ _ _ ha)

theorem brightness_reg {z} (hz : Live z) : CAt (s.k 30) s.brightness z :=
  hz.lit (s.b_reg.reg _ _ hz.1 hz.2)

theorem brightness_zero {z} : s.brightness z = 0 ↔ s.b z.1 z.2 = 0 := by
  change len z.2 ^ 4 * s.b z.1 z.2 = 0 ↔ _
  by_cases hp : z.2 = 0
  · simp [hp, s.b_reg.zeroP]
  · simp [len_ne_zero.mpr hp]

theorem brightness_ne {z} : s.brightness z ≠ 0 ↔ s.b z.1 z.2 ≠ 0 :=
  not_congr s.brightness_zero

theorem live {z} (ho : s.brightness z ≠ 0) : Live z :=
  by_contra fun h => s.brightness_ne.mp ho (s.b_reg.zero h)

theorem brightness_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |s.brightness z| ≤ M := by
  obtain ⟨M, hM, h⟩ := unit_bound (fun _ hz => (s.brightness_reg hz).continuousAt)
  refine ⟨M, hM, fun z => ?_⟩
  by_cases hz : Live z
  · obtain ⟨u, hu, t, a, ha, rfl⟩ := hz.unit
    rw [s.lit_b ha]
    exact h u hu
  · rwa [s.brightness_zero.mpr (s.b_reg.zero hz), abs_zero]

theorem b_gas : Gas 4 s.b :=
  let r := s.b_reg.lower (s.low 1 30)
  ⟨r.zeroX, r.zeroP, r.hom, r.reg, by
    obtain ⟨M, _, h⟩ := s.brightness_bound
    refine ⟨M, fun x p hp => ?_⟩
    simpa [brightness, lit, hp] using h (x, p)⟩

theorem temporal_all : ∀ x, x ≠ 0 → Temporal (s.g x) :=
  fun _ hx => (s.temp hx).eventually_temporal.self_of_nhds

theorem temp1 {x} (hx : x ≠ 0) : TemporalAt 1 s.g x := (s.temp hx).of_le (s.low 1 30)

theorem frost {k} (le : k ≤ s.k 30) : Frost k s.g s.g :=
  frost_const.mpr (fun _ hx => (s.temp hx).smooth.lower le)

theorem scale_g (t) : Gear.scale (Real.exp (-t)) s.g = s.g :=
  funext (fun x => s.g_css x (Real.exp_pos _))

theorem scale_b (t) : Gear.scale (Real.exp (-t)) s.b = s.b :=
  funext (fun x => s.b_css x (Real.exp_pos _))

end Ctx

namespace Color
variable {c : Color} {k : ℕ∞} {h : c.Field}

theorem IsField.dilation (hh : c.IsField k h) (v t) :
    Gear.scale (Real.exp (-t)) (h v) = h (c.phase t v) := funext (hh.scale t v)

theorem IsField.frost (hh : c.IsField k h) (v) : Frost k (h v) (h v) :=
  frost_const.mpr (fun _ hx => hh.reg v hx)

theorem IsGas.gear {w} {f : c.Spectrum 4} (hf : c.IsGas k w f) (v t) :
    Gear.scale (Real.exp (-t)) (c.test f v) = c.test f (c.phase t v) :=
  funext fun x => funext (hf.dilation v t x)

end Color

/-! ## Covariance preliminaries -/
open Similarity

theorem live_whirl {q : X 4} (hq : len q = 1) {z} :
    Live (whirl q z) ↔ Live z := by
  simp only [Live, whirl, ← len_pos, Spin.len_actT_of_mem hq, Spin.len_act_of_mem hq]

theorem Live.whirl {q : X 4} (hq : len q = 1) {z : RayPt} (hz : Live z) :
    Live (whirl q z) := (live_whirl hq).mpr hz

def whirlL (q : X 4) : RayPt →L[ℝ] RayPt := (rot q).clm.prodMap (R q).clm

theorem whirlL_apply (q z) : whirlL q z = whirl q z :=
  Prod.ext (rot_mv q z.1) (R_mv q z.2)

theorem whirl_cont (q) : Continuous (whirl q) :=
  (show whirl q = _ from (funext (whirlL_apply q)).symm) ▸ (whirlL q).continuous

section
variable {q x : X 4} (hq : len q = 1) (hx : x ≠ 0)
include hq hx

theorem rot_ne : (P (R q)).mv x ≠ 0 := by rw [rot_mv]; exact Ctx.act_ne hq hx

theorem pullS_rot (f : Met) :
    pullS (R q) f x = (f (Spin.actT q x)).pull (rot q) := by
  rw [pullS, (spin hq).ratio_one hx, det_P, (spin hq).abs_det,
    (spin hq).P_inv_tp, rot_mv, one_pow, one_pow, mul_one, one_smul]

theorem pullB_rot (b : Br) (p) :
    pullB (R q) b x p = b (Spin.actT q x) (Spin.act q p) := by
  rw [pullB, (spin hq).ratio_one hx, rot_mv, (spin hq).inv_tp_one, R_mv, one_pow, one_mul]

end

theorem Color.IsField.pull {c : Color} {k} {h : c.Field} (hh : c.IsField k h)
    {q x : X 4} (hq : len q = 1) (hx : x ∈ through) (v) :
    pullG (R q) (h v) x = h (c.act q v) x := by
  rw [pullG, rot_mv]
  exact hh.rotates hq hx _

namespace Ctx
variable (s : Ctx)

theorem earlier_through {x} (hx : x ∈ s.earlier s.p.d) : x ∈ through := by
  rw [s.through_eq]
  exact s.earlier_past hx

theorem air_congr {a} {x} (hp : x ∈ s.past a)
    {f g : Met} (hf : CAt 1 f x) (hg : CAt 1 g x)
    (h : EqOn f g (s.past a)) : air f x = air g x :=
  Prod.ext (h hp) (funext (s.pastPd hp hf hg
    (.of_forall fun _ he => h (s.earlier_past he))))

section
variable {q : X 4} (hq : len q = 1) {x} (hp : x ∈ through)
include hq hp

theorem pull_g : pullG (R q) s.g x = s.g x := by rw [pullG, rot_mv]; exact s.g_rot hq hp

theorem pull_b (hx : x ≠ 0) : pullB (R q) s.b x = s.b x := by
  funext p
  rw [pullB_rot hq hx]
  exact s.b_rot hq hp _

theorem brightness_whirl (p) :
    s.brightness (whirl q (x, p)) = s.brightness (x, p) := by
  simp only [brightness, lit, whirl, uncurry_apply_pair, Spin.len_act_of_mem hq, s.b_rot hq hp]

theorem air_pull_g (hx : x ≠ 0) :
    air (pullG (R q) s.g) x = air s.g x := by
  rw [s.through_eq] at hp
  refine s.air_congr hp ((spin hq).temporalAt (s.temp1 (rot_ne hq hx))).smooth
    (s.temp1 hx).smooth ?_
  rw [← s.through_eq]
  exact fun _ hp => s.pull_g hq hp

theorem wind_whirl (hx : x ≠ 0) {p} (hn : p ≠ 0) :
    wind s.g (Spin.actT q x) (Spin.act q p) = whirl q (wind s.g x p) := by
  have t := s.temp1 (rot_ne hq hx)
  have e := (spin hq).push_wind t hn
  rw [wind_eq ((spin hq).temporalAt t) hn, s.air_pull_g hq hp hx,
    ← wind_eq (s.temp1 hx) hn, (spin hq).inv_tp_one] at e
  simp only [P_R_mv, R_mv] at e
  exact e.symm
end
end Ctx

theorem air_local {g h : Met} {x} (e : g =ᶠ[𝓝 x] h) : air g x = air h x :=
  Prod.ext e.eq_of_nhds (funext fun i => pd_congr i e)

theorem dtr_local {g g' h h' : Met} {b b' : Br} {x}
    (tg : TemporalAt 1 g x) (tg' : TemporalAt 1 g' x)
    (rh : CAt 1 h x)
    (eg : g =ᶠ[𝓝 x] g') (eh : h =ᶠ[𝓝 x] h') (eb : b =ᶠ[𝓝 x] b')
    {p} (hp : p ≠ 0) :
    dtr g h b x p = dtr g' h' b' x p := by
  have e : (fun z : RayPt => (len z.1)⁻¹ ^ 2 * b z.1 z.2) =ᶠ[𝓝 (x, p)]
      (fun z : RayPt => (len z.1)⁻¹ ^ 2 * b' z.1 z.2) := by
    filter_upwards [continuousAt_fst.eventually eb] with z hz
    rw [hz]
  rw [dtr_eq tg rh hp, dtr_eq tg' (rh.congr_of_eventuallyEq eh.symm) hp,
    air_local eg, air_local eh, e.fderiv_eq]

/-! ## Transport errors -/

namespace Ctx
variable (s : Ctx) {c : Color}

/-- Variation due to wind only. -/
def adv (h : c.Field) : c.Spectrum 4 := c.capture fun v => dtr s.g (h v) s.b

/-- Transport of the brightness variation. -/
def carry (f : c.Spectrum 4) : c.Spectrum 4 := c.capture fun v => tr s.g (c.test f v)

/-- Transport residual. -/
def residual (h : c.Field) (f : c.Spectrum 4) := s.adv h + s.carry f

variable {h h' : c.Field} (hh : c.IsField (s.k 8) h) (hh' : c.IsField (s.k 8) h')
  {f f' : c.Spectrum 4} (hf : c.IsGas (s.k 7) 4 f) (hf' : c.IsGas (s.k 7) 4 f')

include hh hh' in
theorem dtr_pair (v v') (a b : ℝ) :
    dtr s.g (a • h v + b • h' v') s.b =
      a • dtr s.g (h v) s.b + b • dtr s.g (h' v') s.b :=
  funext fun _ => funext fun _ => dtr_lin _ _ (s.temp1)
    ((hh.lower (s.low 1 8)).reg _) ((hh'.lower (s.low 1 8)).reg _)

include hf hf' in
theorem tr_pair (v v') (a b : ℝ) :
    tr s.g (a • c.test f v + b • c.test f' v') =
      a • tr s.g (c.test f v) + b • tr s.g (c.test f' v') :=
  funext fun _ => funext fun _ =>
    tr_lin _ _ ((hf.regular v).diff (s.low 1 7)) ((hf'.regular v').diff (s.low 1 7))

include hh in
theorem test_adv (v) : c.test (s.adv h) v = dtr s.g (h v) s.b :=
  Color.test_capture (fun _ _ _ _ => by rw [hh.lin, s.dtr_pair hh hh]) _

include hf in
theorem test_carry (v) : c.test (s.carry f) v = tr s.g (c.test f v) :=
  Color.test_capture (fun _ _ _ _ => by rw [Color.test_lin, s.tr_pair hf hf]) _

include hh hf in
theorem test_residual (v) :
    c.test (s.residual h f) v = dtr s.g (h v) s.b + tr s.g (c.test f v) := by
  rw [residual, Color.test_add, s.test_adv hh, s.test_carry hf]

include hh hh' hf hf' in
theorem residual_lin (a b : ℝ) :
    s.residual (a • h + b • h') (a • f + b • f') =
      a • s.residual h f + b • s.residual h' f' := by
  apply Color.gas_ext
  intro v
  rw [s.test_residual (hh.combo hh' _ _) ((hf.smul _).add (hf'.smul _))]
  simp only [Pi.add_apply, Pi.smul_apply, Color.test_add, Color.test_smul,
    s.dtr_pair hh hh', s.tr_pair hf hf', s.test_residual hh hf, s.test_residual hh' hf', smul_add]
  abel

include hh in
theorem adv_reg : c.IsGas (s.k 7) 4 (s.adv h) := by
  apply Color.gas_of
  · intro v
    rw [s.test_adv hh]
    refine ⟨s.b_reg.toRepGas.dtr, thaws_const.mp ?_⟩
    exact Thaws.dtr (s.b_reg.lower (s.le 8 30)).thaw (s.frost (s.le 8 30))
      s.temporal_all (hh.frost v)
  · intro v t
    rw [s.test_adv hh, s.test_adv hh, ← dtr_scale (Real.exp_pos _),
      s.scale_g, hh.dilation, s.scale_b]

include hf in
theorem carry_reg : c.IsGas (s.k 6) 4 (s.carry f) := by
  apply Color.gas_of
  · intro v
    rw [s.test_carry hf]
    refine ⟨(hf.regular v).toRepGas.tr, thaws_const.mp ?_⟩
    exact Thaws.tr (hf.regular v).thaw (s.frost (s.le 7 30)) s.temporal_all
  · intro v t
    rw [s.test_carry hf, s.test_carry hf, ← tr_scale (Real.exp_pos _),
      s.scale_g, hf.gear]

include hh hf in
theorem residual_reg : c.IsGas (s.k 6) 4 (s.residual h f) :=
  ((s.adv_reg hh).lower (s.le 6 7)).add (s.carry_reg hf)

include hh

theorem adv_val (x p v) : s.adv h (x, p) v = dtr s.g (h v) s.b x p :=
  congrFun (congrFun (s.test_adv hh v) x) p

theorem adv_rot_earlier {q x : X 4} (hq : len q = 1)
    (hx : x ≠ 0) (he : x ∈ s.earlier s.p.d) {p} (hp : p ≠ 0) :
    s.adv h (whirl q (x, p)) = (s.adv h (x, p)).comp (c.act q) := by
  have k := spin hq
  have t := s.temp1 (rot_ne hq hx)
  have r := hh.lower (s.low 1 8)
  have ev : ∀ᶠ y in 𝓝 x, y ∈ through :=
    ((s.open_earlier _).eventually_mem he).mono fun _ => s.earlier_through
  apply ContinuousLinearMap.ext; intro v
  rw [whirl, ContinuousLinearMap.comp_apply, s.adv_val hh, s.adv_val hh]
  have e := k.dtr_pull (b := s.b) t (r.reg v (rot_ne hq hx)) (.of_forall (hh.symm v)) p
  rw [k.ratio_one hx, k.inv_tp_one, rot_mv, R_mv, one_pow, one_mul] at e
  rw [← e]
  refine (dtr_local (s.temp1 hx) (k.temporalAt t) (r.reg _ hx) ?_ ?_ ?_ hp).symm
  · exact ev.mono fun _ hy => (s.pull_g hq hy).symm
  · exact ev.mono fun _ hy => (hh.pull hq hy _).symm
  · exact (ev.and (eventually_ne_nhds hx)).mono fun _ hy => (s.pull_b hq hy.1 hy.2).symm

theorem adv_rotates : c.Rotates (s.adv h) := by
  rintro q hq ⟨x, p⟩ he
  have r := s.adv_reg hh
  by_cases hz : Live (x, p)
  · rw [s.through_eq] at he
    have u : ContinuousAt (fun y => (y, p)) x := continuousAt_id.prodMk continuousAt_const
    refine s.pastEq he (f := fun y => s.adv h (whirl q (y, p)))
      (g := fun y => (s.adv h (y, p)).comp (c.act q)) ?_ ?_ ?_
    · exact ContinuousAt.comp (f := fun y => whirl q (y, p)) (r.reg (hz.whirl hq)).continuousAt
        ((whirl_cont q).continuousAt.comp (f := fun y => (y, p)) u)
    · exact ((r.reg hz).continuousAt.comp (f := fun y => (y, p)) u).clm_comp continuousAt_const
    exact (eventually_ne_nhds hz.1).mono fun _ hy he => s.adv_rot_earlier hh hq hy he hz.2
  · rw [r.zero hz, r.zero (mt (live_whirl hq).mp hz)]
    rfl

omit hh

abbrev Air := Mat 4 × Arr3 4

def raw (z : RayPt) := (len z.1)⁻¹ ^ 2 * s.b z.1 z.2

def gustD (z : RayPt) : Air →L[ℝ] RayPt :=
  fderiv ℝ (fun j => gust j z.2) (air s.g z.1)

/-- Reads variation due to wind from the first metric jet.
In particular, vanishes at dark points. -/
def recept (z : RayPt) : Air →L[ℝ] ℝ :=
  (len z.1)^3 • (fderiv ℝ s.raw z).comp (s.gustD z)

include hh in
theorem adv_eq {z : RayPt} (hz : Live z) (v) :
    s.adv h z v = s.recept z (air (h v) z.1) :=
  (s.adv_val hh _ _ v).trans
    (dtr_eq (s.temp1 hz.1) ((hh.lower (s.low 1 8)).reg _ hz.1) hz.2)

theorem raw_reg {z} (hz : Live z) : CAt 2 s.raw z :=
  ((((contDiffAt_len hz.1).comp z contDiffAt_fst).inv hz.lenX.ne').pow _).mul
    ((s.b_reg.reg _ _ hz.1 hz.2).lower (s.low 2 30))

theorem air_reg {x} (hx : x ≠ 0) : CAt (s.k 29) (air s.g) x := by
  have r := (s.temp hx).smooth
  exact (r.lower (s.le 29 30)).prodMk (contDiffAt_pi.mpr fun i => r.pd i le_rfl)

theorem gustD_reg {z} (hz : Live z) : CAt 1 s.gustD z := by
  let j (z : RayPt) := air s.g z.1
  have r : CAt 1 j z := ((s.air_reg hz.1).lower (s.low 1 29)).comp z contDiffAt_fst
  have k := gust_reg (j z) (s.temporal_all _ hz.1) hz.2
  have p : CAt 2 (uncurry (fun (u : RayPt) j => gust j u.2)) (z, j z) :=
    (k.lower le_top).comp (f := fun w : RayPt × Air => (w.2, w.1.2)) (z, j z)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact p.fderiv r le_rfl

theorem recept_cont {z} (hz : Live z) : ContinuousAt s.recept z := by
  have d : CAt 1 (fderiv ℝ s.raw) z := (s.raw_reg hz).fderiv_right le_rfl
  exact ((((contDiffAt_len hz.1).comp z contDiffAt_fst).pow 3).smul
    (d.clm_comp (s.gustD_reg hz))).continuousAt

theorem recept_dark (hb : ∀ x p, 0 ≤ s.b x p) {z} (hd : s.brightness z = 0) :
    s.recept z = 0 := by
  have m : IsLocalMin s.raw z := Eventually.of_forall fun u => by
    show s.raw z ≤ s.raw u
    rw [raw, s.brightness_zero.mp hd, mul_zero]
    exact mul_nonneg (sq_nonneg _) (hb ..)
  simp [recept, m.fderiv_eq_zero]

include hh

theorem adv_dark (hb : ∀ x p, 0 ≤ s.b x p) {z} (hd : s.brightness z = 0) :
    s.adv h z = 0 := by
  by_cases hz : Live z
  · apply ContinuousLinearMap.ext; intro v
    rw [s.adv_eq hh hz, s.recept_dark hb hd]
    rfl
  · exact (s.adv_reg hh).zero hz

theorem adv_quiet {a} (q : s.Quiet a h) {z : RayPt} (hp : z.1 ∈ s.past a) :
    s.adv h z = 0 := by
  by_cases hz : Live z
  · apply ContinuousLinearMap.ext; intro v
    have e := s.air_congr hp ((hh.lower (s.low 1 8)).reg v hz.1)
      (contDiffAt_const (c := 0)) (fun _ hp => q hp v)
    have : air (h v) z.1 = 0 := e.trans (Prod.ext rfl (funext (fun i => by simp [air, pd])))
    rw [s.adv_eq hh hz, this, map_zero]
    rfl
  · exact (s.adv_reg hh).zero hz

end Ctx

/-! ## Einstein residual including matter -/

theorem mom_local {g g' : Met} {b b' : Br} {x}
    (eg : g x = g' x) (eb : b x = b' x) : mom g b x = mom g' b' x := by
  rw [mom, mom, eg, eb]

theorem dmom_local {g g' h h' : Met} {b b' : Br} {x}
    (eg : g x = g' x) (eh : h x = h' x) (eb : b x = b' x) :
    dmom g h b x = dmom g' h' b' x := by
  unfold dmom
  exact pd_congr _ (.of_forall (fun _ => mom_local (by simp [eg, eh]) eb))

namespace Ctx
variable (s : Ctx) {c : Color}

def matter (h : c.Field) (f : c.Spectrum 4) : c.Field :=
  fun v => dmom s.g (h v) s.b + mom s.g (c.test f v)

/-- Einstein residual. -/
def defect (h : c.Field) (f : c.Spectrum 4) : c.Field :=
  s.einLin h - s.matter h f

theorem dmom_pair (g g' : Met) (a b : ℝ) :
    dmom s.g (a • g + b • g') s.b = a • dmom s.g g s.b + b • dmom s.g g' s.b := by
  funext x
  by_cases hx : x = 0
  · simp [hx, s.b_reg.toRepGas.dmom_zero]
  exact dmom_lin _ _ (s.temporal_all _ hx) (s.b_reg.continuousP _)

theorem dmom_zero : dmom s.g 0 s.b = 0 := by simpa using s.dmom_pair 0 0 0 0

variable {h h' : c.Field} (hh : c.IsField (s.k 8) h) (hh' : c.IsField (s.k 8) h')
  {f f' : c.Spectrum 4} (hf : c.IsGas (s.k 7) 4 f) (hf' : c.IsGas (s.k 7) 4 f')
  (hr : c.Rotates f)

include hf hf' in
theorem mom_pair (v v') (a b : ℝ) :
    mom s.g (a • c.test f v + b • c.test f' v') =
      a • mom s.g (c.test f v) + b • mom s.g (c.test f' v') := by
  have r := hf.regular v
  have r' := hf'.regular v'
  funext x
  by_cases hx : x = 0
  · have t := (r.toRepGas.smul a).add (r'.toRepGas.smul b)
    simp [hx, t.mom_zero, r.toRepGas.mom_zero, r'.toRepGas.mom_zero]
  exact mom_lin _ _ (s.temporal_all _ hx) (r.continuousP _) (r'.continuousP _)

include hf in
theorem matter_zero_x (h : c.Field) (v) : s.matter h f v 0 = 0 := by
  rw [matter, Pi.add_apply, s.b_reg.toRepGas.dmom_zero, (hf.regular v).toRepGas.mom_zero, add_zero]

include hh hf hr

theorem matter_reg : c.IsField (s.k 6) (s.matter h f) where
  lin u v a b := by
    simp only [matter, hh.lin u v a b, Color.test_lin, s.dmom_pair, s.mom_pair hf hf, smul_add]
    abel
  zero := s.matter_zero_x hf h
  symm _ _ := (dmom_symm _).add (mom_symm _)
  reg v x hx := by
    have t := s.frost (s.le 6 30)
    have a := (s.b_reg.lower (s.le 6 30)).thaw.dmom t s.temporal_all
      ((hh.lower (s.le 6 8)).frost v)
    have b := ((hf.lower (s.le 6 7)).regular v).thaw.mom t s.temporal_all
    exact (frost_const.mp a x hx).add (frost_const.mp b x hx)
  scale r v x := by
    change Gear.scale (Real.exp (-r)) (dmom s.g (h v) s.b) x +
      Gear.scale (Real.exp (-r)) (mom s.g (c.test f v)) x = _
    rw [← dmom_scale, ← mom_scale, s.scale_g, hh.dilation, s.scale_b, hf.gear]
    rfl
  rotates {q x} hq hp v := by
    by_cases hx : x = 0
    · have : Spin.actT q x = 0 := by rw [hx, ← rot_mv]; exact Mat.mv_zero _
      rw [this, hx, s.matter_zero_x hf, s.matter_zero_x hf, Mat.zero_pull]
    have t := s.temporal_all _ (rot_ne hq hx)
    have k := spin hq
    rw [matter, Pi.add_apply, Mat.add_pull, ← pullS_rot hq hx, ← pullS_rot hq hx,
      ← k.dmom_pull t s.b_reg.toRepGas (hh.symm _ _),
      ← k.mom_pull t (hf.regular v).toRepGas]
    exact congrArg₂ (· + ·)
      (dmom_local (s.pull_g hq hp) (hh.pull hq hp _) (s.pull_b hq hp hx))
      (mom_local (s.pull_g hq hp) (funext fun p =>
        (pullB_rot hq hx _ _).trans (hr.test hq hp _ _)))

theorem defect_reg : c.IsField (s.k 6) (s.defect h f) :=
  (s.einLin_reg hh).sub (s.matter_reg hh hf hr)

omit hr
include hh' hf' in
theorem defect_lin (a b : ℝ) :
    s.defect (a • h + b • h') (a • f + b • f') =
      a • s.defect h f + b • s.defect h' f' := by
  unfold defect
  rw [s.einLin_combo hh hh']
  funext v
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, matter,
    Color.test_add, Color.test_smul, s.dmom_pair, s.mom_pair hf hf', smul_sub, smul_add]
  abel

omit hf

theorem defect_quiet {a} (q : s.Quiet a h)
    (r : ∀ z : RayPt, z.1 ∈ s.past a → f z = 0) :
    s.Quiet a (s.defect h f) := by
  refine (s.einLin_quiet hh q).sub ?_
  intro x hx v
  have m0 : mom s.g 0 = 0 := by funext x; simp [mom]
  have e : c.test f v x = (0 : Br) x := funext fun p => by
    rw [Color.test, r _ hx]; rfl
  rw [matter, Pi.add_apply, dmom_local (h' := 0) rfl (q hx v) rfl,
    mom_local rfl e, s.dmom_zero, m0]
  exact add_zero _

end Ctx

theorem D_minus {g f f' : Met} (hf : COn 1 f {0}ᶜ) (hf' : COn 1 f' {0}ᶜ) :
    D g (f - f') = D g f - D g f' := by
  funext x
  simpa [sub_eq_add_neg] using! D_lin (g := g) 1 (-1) (hf x) (hf' x)

theorem dD_minus (g h f f' : Met) :
    dD g h (f - f') = dD g h f - dD g h f' := by
  funext x i
  simp only [Pi.sub_apply, dD_eq, mul_sub, Finset.sum_sub_distrib]

theorem Color.IsField.on {c : Color} {k} {f : c.Field} (hf : c.IsField k f) (v) :
    COn k (f v) {0}ᶜ := fun _ hx => hf.reg _ hx

theorem Color.IsField.good {c : Color} {k} {f : c.Field} (hf : c.IsField k f) (v) :
    Gear.C k (f v) := ⟨hf.zero v, hf.on v⟩

namespace Ctx
variable (s : Ctx) {c : Color}

/-- Conservation error from transport residual u (velocity moment). -/
def spill (u : Br) (x : X 4) : X 4 :=
  ∫ p, (Red.shell p * u x p) • Ray.vel (s.g x) 0 p

theorem dD_through {x} (hp : x ∈ through) (h : Met) : dD s.g h s.S x = 0 := by
  have : s.S x = 0 := by rw [S, Pi.sub_apply, s.einstein hp, sub_self]
  funext i
  simp [dD_eq, this]

/-- Linearized conservation identity, from dBianchi and the transport equation. -/
theorem conserve {h : c.Field} (hh : c.IsField (s.k 8) h)
    {f : c.Spectrum 4} (hf : c.IsGas (s.k 7) 4 f) (hr : c.Rotates f) (v) (x) :
    D s.g (s.defect h f v) x + dD s.g (h v) s.S x =
      -s.spill (c.test (s.residual h f) v) x := by
  have e : D s.g (s.einLin h v) x + dD s.g (h v) (E s.g) x = 0 :=
    dBianchi (fun hx => ((s.temp hx).of_le (s.low 4 30)).metricAt)
      ((hh.lower (s.low 4 8)).reg v) (fun _ => .of_forall (hh.symm v))
  have m : D s.g (s.matter h f v) x + dD s.g (h v) (mom s.g s.b) x =
      s.spill (c.test (s.residual h f) v) x := by
    rw [s.test_residual hh hf]
    exact D_dmom (fun hx => (s.temp hx).of_le (s.low 3 30))
      ((hh.lower (s.low 3 8)).reg v) (hh.symm v) s.b_gas
      (s.b_reg.lower (s.low 2 30)).reg (hf.gas (s.low 1 7) v) (congrFun s.tr_zero x)
  rw [defect, Pi.sub_apply,
    D_minus (((s.einLin_reg hh).lower (s.low 1 6)).on v)
      (((s.matter_reg hh hf hr).lower (s.low 1 6)).on v),
    S, dD_minus, Pi.sub_apply, Pi.sub_apply, ← m, eq_neg_of_add_eq_zero_left e]
  abel

/-! ## Budget and local-to-global framework -/

/-- Admissible color response (before gauge and cap are set). -/
structure Ready (a r : ℝ) (h : c.Field) (f : c.Spectrum 4) (u : c.Spectrum 3) : Prop where
  metric : c.IsField (s.k 8) h
  gas : c.IsGas (s.k 7) 4 f
  rotates : c.Rotates f
  launch : c.IsGas (s.k 7) 2 u
  launch_eq (x p) : f (X.cons 0 x, p) = (2*s.β x p) • u (x, p)
  quiet : s.Quiet a (s.defect h f)
  cost (z : RayPt) : ‖lit 4 (s.residual h f) z‖ ≤ r

/-- Evolution components of the defect in profile. -/
def out (h : c.Field) (f : c.Spectrum 4) := s.panel (s.defect h f)

def Has (a : ℝ) (g : ℝ → c.Panel) (r : ℝ) :=
  ∃ h f u, s.Ready a r h f u ∧ s.out h f = g

namespace Ready
variable {s} {a r r' : ℝ} {h h' : c.Field} {f f' : c.Spectrum 4}
  {u u' : c.Spectrum 3} (p : s.Ready a r h f u) (p' : s.Ready a r' h' f' u')
include p

theorem reg : c.IsField (s.k 6) (s.defect h f) := s.defect_reg p.metric p.gas p.rotates

theorem mono {a'} (le : a' ≤ a) : s.Ready a' r h f u :=
  {p with quiet := p.quiet.mono le}

include p'

theorem combo {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    s.Has a (b • s.out h f + d • s.out h' f') (b*r + d*r') := by
  have e := s.defect_lin p.metric p'.metric p.gas p'.gas b d
  refine ⟨_, _, _, ⟨p.metric.combo p'.metric b d,
    (p.gas.smul b).add (p'.gas.smul d), (p.rotates.smul b).add (p'.rotates.smul d),
    (p.launch.smul b).add (p'.launch.smul d), ?_, ?_, ?_⟩, ?_⟩
  · intro x p₀
    simp only [Pi.add_apply, Pi.smul_apply, p.launch_eq, p'.launch_eq]
    module
  · rw [e]; exact p.quiet.combo p'.quiet _ _
  · intro z
    rw [s.residual_lin p.metric p'.metric p.gas p'.gas, lit,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_add, smul_comm _ b, smul_comm _ d]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, norm_smul d, Real.norm_of_nonneg hb, Real.norm_of_nonneg hd]
    exact add_le_add (mul_le_mul_of_nonneg_left (p.cost z) hb)
      (mul_le_mul_of_nonneg_left (p'.cost z) hd)
  · funext y
    rw [out, e, s.panel_combo p.reg p'.reg]
    rfl
end Ready

theorem has_zero (a) {r} (hr : 0 < r) : s.Has (c := c) a 0 r := by
  have h : c.IsField (s.k 8) 0 := Color.isField_zero
  have f : c.IsGas (d := 4) (s.k 7) 4 0 := Color.gas_zero
  have e : s.defect (c := c) 0 0 = 0 := by simpa using s.defect_lin h h f f 0 0
  have k : s.residual (c := c) 0 0 = 0 := by simpa using s.residual_lin h h f f 0 0
  have q (x) : s.Quiet x (s.defect (c := c) 0 0) := by rw [e]; exact fun _ _ _ => rfl
  exact ⟨0, 0, 0, ⟨h, f, Color.rotates_zero, Color.gas_zero, by simp, q a,
    fun z => by simpa [k, lit] using hr.le⟩, funext fun y => (q y).panel le_rfl⟩

def budget (c : Color) : Budget c.Panel where
  Out := s.Has
  cont := by
    rintro _ _ _ ⟨_, _, _, p, rfl⟩
    exact (s.panel_reg p.reg (s.le 6 30)).continuous
  early := by
    rintro _ _ _ ⟨_, _, _, p, rfl⟩
    exact fun _ hy => p.quiet.panel hy
  mono := by
    rintro _ _ _ _ le ⟨_, _, _, p, rfl⟩
    exact ⟨_, _, _, p.mono le, rfl⟩
  zero hr := s.has_zero _ hr
  add := by
    rintro _ _ _ _ _ ⟨_, _, _, p, rfl⟩ ⟨_, _, _, p', rfl⟩
    simpa using p.combo p' zero_le_one zero_le_one
  scale := by
    rintro _ _ _ _ ⟨_, _, _, p, rfl⟩ h
    simpa using p.combo p h.le (le_refl 0)

end Ctx

/-! ## Moment estimates -/

open Red.Angular

private theorem test_tiny {c : Color} {f : ℋ (c.Spectrum 4)}
    {x : ℋ (X 4)} {p : ℋ (X 3)} (hp : Ev (p ∈ belt)) (t : Tiny (lit 4 f (x, p))) (v : c.V) :
    Tiny (c.test f v x p) := by
  have k : Tiny (f (x, p)) := by
    apply Tiny.of_le t.norm
    evt [hp]
    rw [lit, norm_smul, Real.norm_of_nonneg (pow_nonneg (len_nonneg _) _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hp.1)
  exact (k.ap (.const v) :)

theorem test_pack_tiny {c : Color} {f : ℋ (c.Spectrum 4)}
    (h : ∀ z : ℋ RayPt, Tiny (lit 4 f z)) (v : c.V) :
    LocalTiny (pack (c.test f v)) := by
  suffices H : ∀ (x : ℋ (X 4)) (p : ℋ (X 3)),
      Tiny (window (len p) * c.test f v x p) from fun _ _ _ _ => H _ _
  intro x p
  by_cases i : Ev (p ∈ belt)
  · have b := (Bound.of_mem compact i).post (window_spec.1.continuous.comp continuous_len)
    exact b.mul_tiny (test_tiny i (h (x, p)) v)
  · apply Tiny.of_eq
    evt [Ev.not_iff.mpr i] with n
    have e : window (len p) = 0 :=
      by_contra fun hn => n (Ioo_subset_Icc_self (window_spec.2.1 _ hn))
    rw [e, zero_mul]

namespace Ctx

variable (s : Ctx) {x : ℋ (X 4)} {x₀} (hx : x₀ ≠ 0) (cx : Cv x x₀)
include hx cx

theorem dmom_tiny {h : ℋ Met} (t : Tiny (h x)) :
    Tiny (dmom s.g h s.b x) := by
  -- Freeze h at x to appeal to zeroth-order continuity of dmom.
  have fh : Frost (s.k 30) (fun _ => h x) (0 : Met) := fun _ _ _ _ => CvJet.const t
  have v := (s.b_reg.thaw.dmom (s.frost le_rfl) s.temporal_all fh x₀ hx x cx).val
  rw [s.dmom_zero] at v
  exact Tiny.congr v (.all (dmom_local rfl rfl rfl))

variable {c : Color}

private theorem moment_tiny {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (c.Spectrum 4)} (tf : ∀ p : ℋ (X 3), Tiny (lit 4 f (x, p))) (v : c.V)
    (K : X 4 → E) (k : ∀ u, 0 < u 0 → ContinuousAt K u) :
    Tiny (∫ p, (Red.shell p * c.test f v x p) • K (Ray.vel (s.g x) 0 p)) := by
  simp_rw [mul_smul, ← Red.Angular.integral_eq]
  refine cv_integral_finite_zero ae_belt fun p hp => ?_
  obtain ⟨q, hq, cp⟩ := exists_cv_mem compact hp
  have m := s.temporal_all _ hx
  have n := (Ray.radicand_zero_pos m).mpr (Red.Angular.ne_zero hq)
  have g := cx.post (s.temp hx).smooth.continuousAt
  have a : Cv (Ray.vel (s.g x) 0 p) (Ray.vel (s.g x₀) 0 q) :=
    Cv.post (g.prodMk_nhds (cv_const.prodMk_nhds cp)) (Ray.vel_reg m n).continuousAt
  exact ((test_tiny hp (tf p) v).smul (.of_cv (a.post (k _ (Ray.vel_pos m n)))) :)

theorem matter_tiny {h : ℋ c.Field} (th : ∀ v : c.V, Tiny (h v x))
    {f : ℋ (c.Spectrum 4)} (tf : ∀ p : ℋ (X 3), Tiny (lit 4 f (x, p))) (v : c.V) :
    Tiny (s.matter h f v x) := by
  refine (s.dmom_tiny hx cx (th v)).add (y := mom s.g (c.test f v) x) ?_
  exact (s.moment_tiny hx cx tf v (fun u => fun i j => u i * u j / u 0) (fun u pos =>
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      ((continuous_apply i).continuousAt.mul (continuous_apply j).continuousAt).div
        (continuous_apply _).continuousAt pos.ne') :)

theorem conserve_tiny {a : ℋ ℝ} {h : ℋ c.Field} {f : ℋ (c.Spectrum 4)}
    {u : ℋ (c.Spectrum 3)} {r : ℋ ℝ}
    (hp : Ev (s.Ready a r h f u)) (tr : Tiny r) (v : c.V) :
    Tiny (D s.g (s.defect h f v) x + dD s.g (h v) s.S x) := by
  have t (p : ℋ (X 3)) : Tiny (lit 4 (s.residual h f) (x, p)) :=
    Tiny.of_le tr (hp.mono fun k => k.cost (x, p))
  refine (s.moment_tiny hx cx t v id (fun _ _ => continuousAt_id)).neg.congr ?_
  evt [hp]
  exact (s.conserve hp.metric hp.gas hp.rotates v x).symm

omit hx cx

theorem panel_tiny {k} {f : ℋ c.Field} (hf : Ev (c.IsField k f))
    {y : ℋ ℝ} {z} (cy : Cv y z) (t : ∀ v : c.V, Tiny (f v (s.sample y))) :
    Tiny (s.panel f y) := by
  have q : Tiny (s.samples f y) := tiny_clm fun v =>
    (t v).congr (hf.mono fun k => (s.samples_apply k _ v).symm)
  have d := cy.post (s.toStressReg (c := c)).continuous.continuousAt
  exact (((Bound.of_cv d).apTiny (q.map c.project)).map c.extract :)

end Ctx

/-! ## Input for the short-step gas construction -/

namespace Ctx
variable (s : Ctx) {c : Color}

def band (l z : ℝ) : Set (X 4) := s.past z \ s.earlier l

theorem band_tail {x : X 4} {l z} (hx : x ≠ 0) (h : x ∈ s.band l z) :
    x.tail ≠ 0 := fun hc => h.2 ((s.earlier_center hc).mpr
  (lt_of_le_of_ne ((s.past_center hc).mp h.1) (center_ne hx hc)))

theorem band_iff {x : X 4} {l z} (hx : x.tail ≠ 0) :
    x ∈ s.band l z ↔ s.p.yCoord x ∈ Icc l z := by
  rw [band, Set.mem_sdiff, s.past_iff hx, s.earlier_iff hx, not_lt, and_comm, mem_Icc]

theorem band_sample {l z y} : s.sample y ∈ s.band l z ↔ y ∈ Icc l z := by
  rw [s.band_iff (s.sample_tail y), s.y_sample]

theorem earlier_mono {a b} (le : a ≤ b) : s.earlier a ⊆ s.earlier b :=
  fun _ h => lt_of_lt_of_le h (mul_le_mul_of_nonneg_right
    (s.chart.slope_strict.monotone le) (len_nonneg _))

variable {l : ℋ ℝ} {z : ℝ}

theorem band_limit (hs : Short l z) {x : ℋ (X 4)} {x₀} (hx : x₀ ≠ 0)
    (cx : Cv x x₀) (hb : Ev (x ∈ s.band l z)) :
    x₀.tail ≠ 0 ∧ Near l z (s.p.yCoord x) ∧ s.p.yCoord x₀ = z := by
  let a := z - 1
  have hl : Ev (a ≤ l) := hs.cv.ev (le_mem_nhds (sub_lt_self _ zero_lt_one))
  have h : x₀ ∈ s.band a z := by
    apply cx.mem_closed ((s.closed_past z).sdiff (s.open_earlier a))
    evt [hl, hb]
    exact ⟨hb.1, fun k => hb.2 (s.earlier_mono hl k)⟩
  have t := s.band_tail hx h
  have near : Near l z (s.p.yCoord x) := by
    unfold Near
    evt [hb, cx.ev (ev_tail t)] with hb t
    exact (s.band_iff t).mp hb
  exact ⟨t, near, tendsto_nhds_unique (cx.post (s.yReg t).continuousAt) (hs.limit near)⟩

/-- Short-step metric pulse, generating bounded transport source in
the band and vanishing source at dark limits. -/
structure Pulse (l : ℋ ℝ) (z : ℝ) (h : ℋ c.Field) : Prop where
  ok : Ev (c.IsField (s.k 8) h ∧ ∃ a > l, s.Quiet a h)
  est : ∀ u : ℋ RayPt, Ev (u ∈ unitSet 4) → Ev (u.1 ∈ s.band l z) →
    Bound (lit 4 (s.adv h) u) ∧ (Tiny (s.brightness u) → Tiny (lit 4 (s.adv h) u))

end Ctx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density
