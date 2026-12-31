module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Sight

/-!
# Taper to normal coordinates at infinity

On the positive-radius side we want an actual local coordinate change,
from meridian to Weyl chart. On a matching annulus it must coincide
with `coordinates`, while near infinity (and through infinity on
the signed compactification) we want the oblate Schwarzschild change.
Here we interpolate, specifically constructing the rescaled jet
(`Stem`) so that we can form the metric on the signed compactification
with the secant estimates. We also estimate the effect of the
interpolation in the Kerr case. In the second part we obtain the actual
expansion through spin in reciprocal radius, culminating in
`Season.meridian`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Topology
open scoped FastInstances.Normed

section Taper
open SmoothBranching.Extensions

open Drum Orbit Egg Cal Pap Sight Scopeglass
open scoped Matrix

namespace Blend

def taper (s : ℝ) := Real.smoothTransition (14 * s - 1.65)

def stitch (q : Dial) (u v : Stem) : Stem :=
  u + taper q.1 • (v-u) -
    (0, 0, (deriv taper q.1 * q.1) • Matrix.vecMulVec (v.1-u.1) q.2)

def M (m : Mantle) := mass (dye m)
def J (m : Mantle) := spin (dye m)

def sprig (m : Mantle) (q : Dial) :=
  stitch q (pureOb (M m) 0 q) (bare m q)

def portrait (m : Mantle) (q : Dial) := look (dye m) (q.1, sprig m q)

def chart (m : Mantle) (x : P) :=
  reference (M m) x + taper (rad x)⁻¹ • (coordinates m x - reference (M m) x)

def width (m : Mantle) (x : P) := (sprig m (compass x)).2.1

lemma cd_taper : ContDiff ℝ ∞ taper :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma cd_stitch : ContDiff ℝ ∞ (fun b : Dial × Stem × Stem => stitch b.1 b.2.1 b.2.2) := by
  apply (contDiff_snd.fst.add ((cd_taper.comp contDiff_fst.fst).smul
    (contDiff_snd.snd.sub contDiff_snd.fst))).sub
  apply contDiff_const.prodMk
  apply contDiff_const.prodMk
  have hd := (contDiff_infty_iff_deriv.mp cd_taper).2
  apply ((hd.comp contDiff_fst.fst).mul contDiff_fst.fst).smul
  apply contDiff_matrix.mpr
  intro i j
  exact (contDiff_pi.mp (contDiff_snd.snd.fst.sub contDiff_snd.fst.fst) i).mul
    (contDiff_pi.mp contDiff_fst.snd j)

variable {m : Mantle} {a : ℝ} {q : Dial}

lemma sprig_low (m) (hs : q.1 < 0.11) : sprig m q = pureOb (M m) 0 q := by
  have h : taper =ᶠ[𝓝 q.1] fun _ => 0 := (gt_mem_nhds hs).mono fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [sprig, stitch, h.self_of_nhds, h.deriv_eq]

lemma sprig_high (m) (hs : 0.2 < q.1) : sprig m q = bare m q := by
  have h : taper =ᶠ[𝓝 q.1] fun _ => 1 := (lt_mem_nhds hs).mono fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [sprig, stitch, h.self_of_nhds, h.deriv_eq]

lemma stitch_self (q u) : stitch q u u = u := by simp [stitch]

lemma sprig_stock (h : Stock m a) (hq : Dome q) (hs : 0 < q.1) :
    sprig m q = stitch q (pureOb 1 0 q) (pureOb 1 (a^2) q) := by
  rw [sprig, M, h.mass, h.bare_pure hq hs]

lemma sprig_anchor (h : Stock m 0) (hq : Dome q) :
    sprig m q = pureOb 1 0 q := by
  rcases le_or_gt q.1 0 with hs|hs
  · rw [sprig_low _ (hs.trans_lt (by norm_num)), M, h.mass]
  rw [sprig_stock h hq hs, sq, zero_mul, stitch_self]

lemma portrait_anchor (h : Stock m 0) (hq : Dome q) (hs : 0 < q.1) :
    portrait m q = Yolk.seed q.1 0 q.2 := by
  rw [portrait, sprig_anchor h hq]
  simpa using h.fit q hq hs

lemma portrait_match (h : Record m) (hq : Dome q) (hs : 0.2 < q.1) :
    portrait m q = m (q.1⁻¹ • q.2) := by
  rw [portrait, sprig_high _ hs, h.bare_look hq ((by norm_num : (0:ℝ)<0.2).trans hs)]

end Blend

open Blend

lemma compact_dome : IsCompact {q | Dome q} := by
  simp only [Dome, abs_le]
  exact isCompact_Icc.prod (isCompact_rad_eq _)

lemma Blur.pow {a : Hy ℝ} {b : ℝ} (h : a ≈ₛ b) (n : ℕ) : a^n ≈ₛ b^n :=
  h.map (continuousAt_id.pow n)

/-! ### Secant estimates -/

variable {c : Warp} {q : Dial} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Season
variable {m : Hy (Run → Mantle)} (h : Season c m)
include h

lemma weave_bare (hq : Dome q) (hs : 0 < q.1) :
    Weave False c (fun i => bare (m i)) q := by
  have hz := (by norm_num : (3.8:ℝ) < 4.184).trans_le (hq.rad_lower hs)
  have hw : Weave False c (fun _ (p : Dial) => p.1⁻¹ • p.2) q :=
    .analytic ((contDiffAt_fst.inv hs.ne').smul contDiffAt_snd)
  exact (Weave.id.fst.smul ((h.swell.standard hz).comp hw .self)).pair
    (((h.area_static.swell.standard hz).comp hw .self).pair
     ((h.jac_static.swell.standard hz).comp hw .self))

variable [EE.Theory] [RegTheory]

lemma weave_M {Q : Prop} {x : E} : Weave Q c (fun i _ => M (m i)) x :=
  h.prism.weave_mass.mono (fun _ => trivial)

lemma weave_J {Q : Prop} {x : E} : Weave Q c (fun i _ => J (m i)) x :=
  h.prism.weave_spin.mono (fun _ => trivial)

lemma anchor_M : M (m 0) ≈ₛ 1 :=
  Blur.self.congr (h.stock_zero.mono fun h => h.mass.symm)

lemma weave_pure {Q : Prop} (hq : Dome q) :
    Weave Q c (fun i => pureOb (M (m i)) 0) q :=
  have aux {a : Hy (Run → ℝ)} (ha : Weave Q c (fun i _ => a i) q) (hb : a 0 ≈ₛ 1) :
      Weave Q c (fun i => pureOb (a i) 0) q :=
    (ha.pair .id).mapAt (g := fun b => pureOb b.1 0 b.2)
      (hb.pair .self)
      (cd_shaped (contDiffAt_fst.mul contDiffAt_snd.fst)
        (contDiffAt_const.mul (contDiffAt_snd.fst.pow 2)) contDiffAt_snd.snd hq.good)
  aux h.weave_M h.anchor_M

lemma weave_sprig (hq : Dome q) :
    Weave (q.1 < 0.11) c (fun i => sprig (m i)) q := by
  rcases lt_or_ge q.1 0.11 with hq'|hq'
  · exact (h.weave_pure hq).congr fun _ _ hp =>
      (hp.fst.lt .self hq').mono fun hs => (sprig_low _ hs).symm
  have hb := h.weave_bare hq (lt_of_lt_of_le (by norm_num) hq')
  exact ((Weave.id.pair ((h.weave_pure hq).pair hb)).map
    (fun b => stitch b.1 b.2.1 b.2.2)
    (by simpa [sheen] using cd_stitch)).mono (not_lt.mpr hq')

lemma anchor_sprig (hq : Dome q) : sprig (m 0) q ≈ₛ pureOb 1 0 q :=
  Blur.self.congr (h.stock_zero.mono fun h => (sprig_anchor h hq).symm)

lemma weave_portrait (hq : Dome q) :
    Weave (q.1 < 0.11) c (fun i => portrait (m i)) q :=
  ((h.prism.weave_look hq.clear).mono (fun _ => trivial)).comp
    (Weave.id.fst.pair (h.weave_sprig hq)) (Blur.self.pair (h.anchor_sprig hq))

/-- To estimate against the reference chart, vary the squared spin
variable independently on each side of the interpolation. -/
private def dual (b : ℝ × ℝ × Dial) : ℝ × Stem :=
  let q := b.2.2
  (q.1, stitch q (shaped (1*q.1) b.1 q.2) (shaped (1*q.1) b.2.1 q.2))

private lemma weave_dual (hq : Dome q) :
    Weave False c (fun i => look (dye (m i)) ∘ dual) (0, 0, q) := by
  have g := hq.good; rw [zero_mul] at g
  have w : Weave False c (fun _ => dual) (0, 0, q) :=
    Weave.id.snd.snd.fst.pair
      ((Weave.id.snd.snd.pair ((Weave.analytic (cd_shaped
          (contDiffAt_const.mul contDiffAt_snd.snd.fst) contDiffAt_fst
          contDiffAt_snd.snd.snd g)).pair (.analytic (cd_shaped
          (contDiffAt_const.mul contDiffAt_snd.snd.fst) contDiffAt_snd.fst
          contDiffAt_snd.snd.snd g)))).map (fun b => stitch b.1 b.2.1 b.2.2)
          (by simpa [sheen] using cd_stitch))
  refine ((h.prism.weave_look hq.clear).mono (fun _ => trivial)).comp w ?_
  simpa [dual, stitch_self, pureOb] using Blur.self

/-- Cost of interpolation on the Kerr sheet. -/
lemma portrait_sharp {x : Hy Dial} (hx : Ev (Dome x)) (hs : Ev (0 < x.1)) :
    ‖portrait (m 1) x - Yolk.seed x.1 (c.ε 0*x.1) x.2‖ ≲ (c.ε 0)^2*x.1^2 := by
  obtain ⟨q, hq, hb⟩ := Blur.compact compact_dome hx
  let d : Hy ℝ := (c.ε 0)^2*x.1^2
  have hd : d ≈ₛ 0 := by
    simpa using ((blur_zero.mpr (c.tiny 0)).pow 2).mul (hb.fst.pow 2)
  refine (Bound.of_ev_eq ?_).trans ((((h.weave_dual hq).leg 1).lip
    (Blur.self.pair (hd.pair hb)) (hd.pair (hd.pair hb))).trans (.of_ev_eq (.of_forall ?_)))
  · filter_upwards [hx, hs, h.stock_one] with _ hx hs hm
    simp only [Function.comp_apply, portrait, sprig_stock hm hx hs, ← hm.fit x hx hs, dual, stitch_self,
      pureOb, zero_mul]
    rfl
  · intro _
    have hd : 0 ≤ d := by unfold d; positivity
    change ‖((0:ℝ), d, x) - (d, d, x)‖ = d
    rw [Prod.norm_def]
    simp [abs_of_nonneg hd, hd]

end Season

/-! ### On the physical side -/

def Range {d : ℕ} (x : V d) : Prop := (0.239:ℝ)⁻¹ < rad x

namespace Range
variable {d : ℕ} {x : V d} (hx : Range x)
include hx

lemma pos : 0 < rad x := lt_trans (by norm_num) hx
lemma ne : x ≠ 0 := rad_pos_iff.mp hx.pos
lemma inv : 0 < (rad x)⁻¹ := inv_pos.mpr hx.pos
lemma small : (rad x)⁻¹ < (0.239:ℝ) :=
  (inv_lt_of_inv_lt₀ (by norm_num)) hx

lemma germ : ∀ᶠ y in 𝓝 x, Range y :=
  continuous_rad.continuousAt.eventually (lt_mem_nhds hx)

omit hx in
lemma of_ray {s : ℝ} {n : V d} (hs : 0 < s) (hu : s < 0.239) (hn : rad n = 1) :
    Range (s⁻¹ • n) := by
  rw [Range, rad_smul, abs_of_pos (inv_pos.mpr hs), hn, mul_one]
  exact inv_strictAnti₀ hs hu

end Range

lemma Range.flip {x : P} (hx : Range x) (f : Flip ℝ) : Range (f.run x) := by
  rwa [Range, f.rad_run]

lemma Range.dome {x : P} (hx : Range x) : Dome (compass x) :=
  ⟨(abs_of_pos hx.inv).trans_le hx.small.le, rad_dir hx.ne⟩

lemma un_compass {d} (x : V d) : (compass x).1⁻¹ • (compass x).2 = x := by
  simp [compass]

structure Almanac (m : Mantle) : Prop extends Record m where
  mass : M m ∈ Set.Ioo 0 2
  coords {x} : Range x → ContDiffAt ℝ ∞ (coordinates m) x
  run {x} : Range x → ∀ f : Flip ℝ, coordinates m (f.run x) = f.run (coordinates m x)
  clear {q : Dial} : Dome q → Clear q.1 (sprig m q)
  sprig_cd {q : Dial} : Dome q → ContDiffAt ℝ ∞ (sprig m) q

namespace Season
variable [EE.Theory] [RegTheory] {m : Hy (Run → Mantle)} (h : Season c m)
include h

lemma blur_M (i) : M (m i) ≈ₛ 1 :=
  (h.weave_M (Q := True) (x := (0:ℝ))).blur h.anchor_M i .self

lemma almanac (i) : Ev (Almanac (m i)) := by
  have ex : Ev (∀ x, Range x → ContDiffAt ℝ ∞ (coordinates (m i)) x ∧
      ∀ f : Flip ℝ, coordinates (m i) (f.run x) = f.run (coordinates (m i) x)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hz : Far 3.8 x := ⟨0.239⁻¹, by norm_num, hx.mono fun h => le_of_lt h⟩
    exact (h.swell.cd (by norm_num) i hz).and (h.coordinates_run i hz)
  have e : Ev (∀ q : Dial, Dome q → Clear q.1 (sprig (m i) q) ∧
      ContDiffAt ℝ ∞ (sprig (m i)) q) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨q, hq, hb⟩ := Blur.compact compact_dome hx
    have w := h.weave_sprig hq
    exact ((hb.fst.pair (w.blur (h.anchor_sprig hq) i hb)).ev hq.clear.open).and
      (((w.leg i).cd hb).mono fun h => h.of_le sheen_ge)
  filter_upwards [h.record i,
    (h.blur_M i).ev (Ioo_mem_nhds zero_lt_one one_lt_two), ex, e] with _ r b x q
  exact ⟨r, b, fun hx => (x _ hx).1, fun hx => (x _ hx).2,
    fun hq => (q _ hq).1, fun hq => (q _ hq).2⟩

end Season

namespace Blend

lemma reference_flip (f : Flip ℝ) (b x) :
    reference b (f.run x) = f.run (reference b x) := by
  simp only [reference, ob, f.rad_run]
  ext i; fin_cases i <;> exact mul_left_comm _ _ _

lemma bare_compass (m x) : bare m (compass x) =
    ((rad x)⁻¹ • coordinates m x, area (m x), jacmat (coordinates m) x) := by
  simp only [bare, un_compass]; rfl

lemma pure_compass (b x) :
    (pureOb b 0 (compass x)).1 = (rad x)⁻¹ • reference b x :=
  cast_smul _

lemma sprig_chart (m x) :
    (sprig m (compass x)).1 = (rad x)⁻¹ • chart m x := by
  simp [sprig, stitch, bare_compass, pure_compass]
  rw [← smul_sub, smul_comm (taper _), ← smul_add]; rfl

lemma chart_width (m x) :
    chart m x 0 = width m x * x 0 := by
  simp only [width, sprig, stitch, bare_compass]
  let l := (pureOb (M m) 0 (compass x)).2.1
  let t := taper (rad x)⁻¹
  change l * x 0 + t * (x 0 * area (m x) - l * x 0) =
    (l + t * (area (m x)-l)-0) * x 0
  ring

def mix := taper ∘ (fun x : P => (compass x).1)

lemma cd_mix {x} (hx : x ≠ 0) : ContDiffAt ℝ ∞ mix x :=
  cd_taper.contDiffAt.comp _ ((cd_compass hx).fst.of_le le_top)

lemma pd_mix {x} (hx : x ≠ 0) (i) :
    pd i mix x = -(deriv taper (rad x)⁻¹ * ((rad x)⁻¹)^2 * dir x i) := by
  have h := (cd_compass hx).differentiableAt (by simp)
  rw [mix, pd_comp (cd_taper.differentiable (by simp) _) h.fst, pd_fst h, pd_compass hx,
    fderiv_eq_smul_deriv]
  simp only [Prod.smul_fst, point, compass, smul_eq_mul]
  ring

end Blend

namespace Almanac
variable {m : Mantle} {x : P} (h : Almanac m)
include h

lemma safe (hx : Range x) : Egg.Safe (M m) 0 x :=
  ⟨hx.pos, good_of le_rfl hx.pos ((by linarith [h.mass.2] :
    2*M m ≤ 0.239⁻¹).trans_lt hx)⟩

lemma chart_cd (hx : Range x) : ContDiffAt ℝ ∞ (chart m) x :=
  (h.safe hx).cd.add ((cd_mix hx.ne).smul ((h.coords hx).sub (h.safe hx).cd))

lemma width_cd (hx : Range x) : ContDiffAt ℝ ∞ (width m) x :=
  (h.sprig_cd hx.dome).snd.fst.comp x ((cd_compass hx.ne).of_le le_top)

lemma jac (hx : Range x) :
    jacmat (chart m) x = (sprig m (compass x)).2.2 := by
  have rf : DifferentiableAt ℝ (reference (M m)) x :=
    (h.safe hx).cd.differentiableAt one_ne_zero
  have cf := (h.coords hx).differentiableAt (by simp)
  have mf := (cd_mix hx.ne).differentiableAt (by simp)
  have e : (pureOb (M m) 0 (compass x)).2.2 = jacmat (reference (M m)) x :=
    (h.safe hx).jac_eq.symm
  simp [sprig, stitch, bare_compass, pure_compass, e]
  ext i j
  rw [jacmat_apply]
  change pd j (reference (M m) + mix • (coordinates m - reference (M m))) x i = _
  rw [pd_add rf (mf.smul (cf.sub rf)), pd_smul mf (cf.sub rf), pd_sub cf rf, pd_mix hx.ne]
  simp [jacmat_apply, Matrix.vecMulVec, mix, compass]
  ring

lemma det (hx : Range x) : 0 < (jacmat (chart m) x).det := by
  rw [h.jac hx]
  exact (h.clear hx.dome).det

lemma target (hx : Range x) : 3 < rad (chart m x) := by
  have e := (h.clear hx.dome).range
  rw [sprig_chart, rad_smul, abs_of_pos hx.inv, abs_of_pos (show 0 < (compass x).1 from hx.inv),
    mul_comm] at e
  exact (mul_lt_mul_iff_right₀ hx.inv).mp e

lemma script (hx : Range x) : Ink.Script (dye m) (chart m x) :=
  h.kit.script ((by norm_num : (2.95:ℝ)<3).trans (h.target hx))

lemma physical (hx : Range x) :
    portrait m (compass x) =
      EE.pull (double (angular (width m x)) (jacmat (chart m) x))
        (cloak (dye m (chart m x))) := by
  have r : (compass x).1⁻¹ • (sprig m (compass x)).1 = chart m x := by
    rw [sprig_chart]; exact inv_smul_smul₀ hx.inv.ne' _
  have hp : 0 < (compass x).1 := hx.inv
  rw [portrait, look_real h.kit hp (by rw [r]; exact (h.target hx).le), r, h.jac hx]
  rfl

lemma wrap (hx : Range x) :
    Wrap (chart m) (cloak ∘ dye m) (portrait m ∘ compass) x where
  smooth := hx.germ.mono fun _ hz => h.chart_cd hz
  det := (h.det hx).ne'
  rule := ⟨_, (h.clear hx.dome).width.ne', chart_width m x, (h.physical hx).symm⟩

lemma air [EE.Theory] (hx : Range x) : Air (portrait m ∘ compass) x :=
  (h.script hx).air.wrap (hx.germ.mono fun _ hz => h.wrap hz)

lemma chart_flip (hx : Range x) (f : Flip ℝ) :
    chart m (f.run x) = f.run (chart m x) := by
  rw [chart, chart, reference_flip, h.run hx, f.rad_run,
    ← f.cl_run, map_add, map_smul, map_sub]

lemma jac_flip (hx : Range x) (f : Flip ℝ) :
    jacmat (chart m) (f.run x) = f.plate * jacmat (chart m) x * f.plate :=
  f.jac_run ((h.chart_cd hx).differentiableAt (by simp))
    ((h.chart_cd (hx.flip f)).differentiableAt (by simp))
    (hx.germ.mono fun _ hz => h.chart_flip hz f)

lemma jac_axis (hx : Range x) (hp : x 0 = 0) :
    jacmat (chart m) x 0 0 = width m x := by
  rw [jacmat_apply, ← pd_apply ((h.chart_cd hx).differentiableAt (by simp))]
  simp only [chart_width]
  have d : DifferentiableAt ℝ (fun y : P => y 0) x := by fun_prop
  change pd 0 (width m * fun y => y 0) x = _
  rw [pd_mul ((h.width_cd hx).differentiableAt (by simp)) d]
  simp [hp, pd_proj]

lemma width_flip (hx : Range x) (f : Flip ℝ) :
    width m (f.run x) = width m x := by
  by_cases hp : x 0 = 0
  · rw [← h.jac_axis (hx.flip f) (by simp [hp]), h.jac_flip hx,
      Flip.plate, Matrix.mul_diagonal, Matrix.diagonal_mul, h.jac_axis hx hp]
    change f.p * _ * f.p = _
    linear_combination width m x * f.p2
  · apply mul_right_cancel₀ (show f.run x 0 ≠ 0 from mul_ne_zero f.p_ne hp)
    rw [← chart_width, h.chart_flip hx, Flip.run_p, Flip.run_p, chart_width, mul_left_comm]

lemma jac_cross (hx : Range x) (hp : x 0 = 0) :
    jacmat (chart m) x 1 0 = 0 := by
  have a : Flip.west.run x = x := by ext i; fin_cases i <;> simp [Flip.west, hp]
  have b := h.jac_flip hx Flip.west
  rw [a] at b
  have c := congrArg (fun a : Block => a 1 0) b
  simp [Flip.plate, Flip.west] at c
  linarith

end Almanac

/-! ### Parity and regularity at axis -/

structure Neat (g : Mantle) (n : P) : Prop where
  symm : (g n).IsSymm
  mixed : Orbit.mixed (g n) = 0
  axis : n 0 = 0 → g n 1 1 = g n 2 2
  flip (f : Flip ℝ) : g (f.run n) = EE.pull f.robe (g n)

lemma Pap.cloak_sign (f : Flip ℝ) (v) :
    cloak (sign f v) = EE.pull f.robe (cloak v) := by
  rw [cloak, stone, cloak, stone, Flip.robe, double_pull, f.hat_p, angular_fiber]
  simp only [sign]
  congr 1
  · simp only [sq f.p, f.p2, one_mul, fiber, mul_pow]
    rw [mul_left_comm v.1, mul_assoc]
  · simp [EE.pull]

lemma Sight.Kit.axis_k {v} (h : Kit v) {x : P} (hx : 3 ≤ rad x) (hp : x 0 = 0) :
    Ink.k v x = 0 := by
  change (v x).2.2 = _
  rw [← h.fresco_compass hx]
  simp [fresco, knot, compass, dir, hp]

lemma mixed_double (a b : Block) : mixed (double a b) = 0 := block_fb ..

lemma double_axis {a b : Block} (e : a 1 1 = b 0 0) :
    double a b 1 1 = double a b 2 2 := e

lemma Pap.stone_pull (u : ℝ) (j : Block) (F B k) :
    EE.pull (double (angular u) j) (stone F B k) =
      double !![-F, u*F*B; u*F*B, u^2 * (F⁻¹-F*B^2)]
        ((F⁻¹ * Real.exp (2*k)) • (jᵀ*j)) := by
  rw [stone, double_pull, angular_fiber]
  simp [EE.pull]

lemma Pap.stone_axis {u : ℝ} {j : Block} (F) (hu : j 0 0 = u) (hj : j 1 0 = 0) :
    let g := EE.pull (double (angular u) j) (stone F 0 0)
    g 1 1 = g 2 2 := by
  rw [stone_pull]
  apply double_axis
  simp [Matrix.mul_apply, Fin.sum_univ_two, hu, hj, sq, mul_comm]

lemma Blend.portrait_symm (m q) : (portrait m q).IsSymm := by
  rw [portrait, look, glass, cloak, stone_pull]
  apply double_symm
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [Matrix.IsSymm]

lemma Blend.portrait_mixed (m q) : mixed (portrait m q) = 0 := by
  rw [portrait, look, glass, cloak, stone_pull, mixed_double]

lemma Drum.Flip.glass (f : Flip ℝ) (u : ℝ) (j : Block) :
    f.robe * double (angular u) (f.plate*j*f.plate) = double (angular u) j * f.robe := by
  rw [robe, double_mul, double_mul, ← mul_assoc, ← mul_assoc, f.plate_sq, one_mul]
  congr 1
  simp [hat, angular, mul_comm]

namespace Almanac
variable {m : Mantle} {x : P} (h : Almanac m)
include h

lemma neat_compass (hx : Range x) : Neat (portrait m ∘ compass) x where
  symm := portrait_symm ..
  mixed := portrait_mixed ..
  axis hp := by
    have hy : chart m x 0 = 0 := by rw [chart_width, hp, mul_zero]
    have hb := (h.script hx).zero hy
    have hk := h.kit.axis_k (h.target hx).le hy
    unfold Ink.B at hb
    unfold Ink.k at hk
    rw [Function.comp_apply, h.physical hx, cloak, hb, hk]
    exact stone_axis _ (h.jac_axis hx hp) (h.jac_cross hx hp)
  flip f := by
    simp only [Function.comp_apply]
    rw [h.physical (hx.flip f), h.physical hx, h.width_flip hx, h.jac_flip hx,
      h.chart_flip hx, ((h.script hx).parity f).1, cloak_sign, ← pull_mul, f.glass, pull_mul]

lemma neat {s : ℝ} (hs : s ∈ Set.Ioo 0 0.239) {n : P} (hn : rad n = 1) :
    Neat (fun z => portrait m (s, z)) n where
  symm := portrait_symm ..
  mixed := portrait_mixed ..
  axis hp := by
    have e := (h.neat_compass (Range.of_ray hs.1 hs.2 hn)).axis (by simp [hp])
    simpa only [Function.comp_apply, compass_ray hs.1 hn] using e
  flip f := by
    have e := (h.neat_compass (Range.of_ray hs.1 hs.2 hn)).flip f
    have hn' := (f.rad_run n).trans hn
    simpa only [Function.comp_apply, f.run_smul, compass_ray hs.1 hn, compass_ray hs.1 hn'] using e

end Almanac

/-! ### Comparison up to spin

Use dimensionless variables u=M s and j=J s².
-/

namespace Basecoat

def tile (u j : ℝ) (n : P) : Quad :=
  let d := delta u 0
  let t := -2*j*n 0
  double !![-d, t; t, 1] (panel d⁻¹ n)

def ground (M J : ℝ) (q : Dial) := tile (M*q.1) (J*q.1^2) q.2

lemma cd_tile {u j : E → ℝ} {n : E → P} {x}
    (hu : ContDiffAt ℝ ω u x) (hj : ContDiffAt ℝ ω j x) (hn : ContDiffAt ℝ ω n x)
    (hd : delta (u x) 0 ≠ 0) :
    ContDiffAt ℝ ω (fun y => tile (u y) (j y) (n y)) x :=
  have hf : ContDiffAt ℝ ω (fun y => delta (u y) 0) x :=
    (contDiffAt_const.sub (contDiffAt_const.mul hu)).add contDiffAt_const
  have ht := ((contDiffAt_const (c := (-2:ℝ))).mul hj).mul (contDiffAt_pi.mp hn 0)
  cd_double (cd_two hf.neg ht ht contDiffAt_const) (cd_panel (hf.inv hd) hn)

lemma tile_zero (u n) : tile u 0 n = Yolk.seed u 0 n := by
  simp [tile, Yolk.seed, Yolk.shell, Yolk.sig, delta]
  rw [add_comm, sub_eq_add_neg]

lemma ground_anchor (q) : ground 1 0 q = Yolk.seed q.1 0 q.2 := by
  simp [ground, tile_zero]

lemma panel_flip (f : Flip ℝ) (d n) :
    EE.pull f.plate (panel d n) = panel d (f.run n) := by
  simp only [EE.pull, panel, f.plate_transpose, mul_add, mul_one, add_mul, f.plate_sq,
    mul_smul_comm, smul_mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  rw [← Matrix.mulVec_transpose, f.plate_transpose, f.plate_vec]

lemma tile_neat (u j n) : Neat (tile u j) n where
  symm := by
    apply double_symm
    · ext a b; fin_cases a <;> fin_cases b <;> rfl
    · simp [Matrix.IsSymm, panel, Matrix.transpose_vecMulVec]
  mixed := mixed_double ..
  axis hp := by
    apply double_axis
    simp [panel, Matrix.vecMulVec, hp]
  flip f := by
    simp only [tile, Flip.robe, double_pull, f.hat_p, panel_flip, f.run_p]
    congr 1
    ext a b
    rw [angular, pull_diag]
    fin_cases a <;> fin_cases b <;> simp [f.p2] <;> ring

/-- Interpolation formula for Kerr at u=s, j=a s², letting
d=(a s)² vary. -/
def veil (b : ℝ × ℝ × Dial) : Quad :=
  let d := b.1
  let a := b.2.1
  let s := b.2.2.1
  let n := b.2.2.2
  let g := 1 + d * (n 1)^2
  let q := 2*s/g
  let t := -q*(a*s)*n 0
  double !![-1+q, t; t, 1 + d + q*d*(n 0)^2] (g • panel (delta s d)⁻¹ n)

lemma veil_seed (a q) : veil (a^2*q.1^2, a, q) = Yolk.seed q.1 (a*q.1) q.2 := by
  rw [← mul_pow]; rfl

lemma veil_ground (a q) : veil (0, a, q) = ground 1 a q := by
  simp [veil, ground, tile, delta]
  rw [show -1+2*q.1 = 2*q.1-1 by ring, show 2*q.1*(a*q.1) = 2*(a*q.1^2) by ring]

lemma cd_veil (hq : Dome q) : ContDiffAt ℝ ω veil (0, 0, q) := by
  let p := ((0:ℝ), (0:ℝ), q)
  have hd := contDiffAt_fst (𝕜 := ℝ) (n := ω) (p := p)
  have ha := (contDiffAt_snd (𝕜 := ℝ) (n := ω) (p := p)).fst
  have hx := (contDiffAt_snd (𝕜 := ℝ) (n := ω) (p := p)).snd
  have hn := contDiffAt_pi.mp hx.snd
  have hg := (contDiffAt_const (c := 1)).add (hd.mul ((hn 1).pow 2))
  have hs := (contDiffAt_const (c := 2)).mul hx.fst
  have hf := hs.div hg (by simp [p])
  have hi := (((contDiffAt_const (c := 1)).sub hs).add hd).inv (by simpa [p] using
    (sub_pos.mpr hq.small).ne')
  have ht := (hf.neg.mul (ha.mul hx.fst)).mul (hn 0)
  exact cd_double (cd_two (contDiffAt_const.add hf) ht ht
    ((contDiffAt_const.add hd).add ((hf.mul hd).mul ((hn 0).pow 2))))
    (hg.smul (cd_panel hi hx.snd))

lemma seed_sharp {a : Hy ℝ} (ha : a ≈ₛ 0) {x : Hy Dial} (hx : Ev (Dome x)) :
    ‖Yolk.seed x.1 (a*x.1) x.2 - ground 1 a x‖ ≲ a^2*x.1^2 := by
  obtain ⟨q, hq, hb⟩ := Blur.compact compact_dome hx
  have hd : a^2*x.1^2 ≈ₛ 0 := by simpa using (ha.pow 2).mul (hb.fst.pow 2)
  simp only [← veil_seed, ← veil_ground]
  refine ((Silk.analytic (P := True) (cd_veil hq)).lip (hd.pair (ha.pair hb))
    (Blur.self.pair (ha.pair hb))).trans (.of_ev_eq (.of_forall ?_))
  intro _
  have h : 0 ≤ a^2*x.1^2 := by positivity
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, sub_zero, norm_zero, Real.norm_eq_abs,
    abs_of_nonneg h, max_eq_left h]

end Basecoat

open Basecoat
namespace Blend

def residue (m : Mantle) (q : Dial) :=
  portrait m q - ground (M m) (J m) q

lemma residue_anchor {m} (h : Stock m 0) (hq : Dome q) (hs : 0 < q.1) :
    residue m q = 0 := by
  rw [residue, portrait_anchor h hq hs, M, J, h.mass, h.spin, ground_anchor, sub_self]

end Blend

namespace Season
variable [EE.Theory] [RegTheory] {m : Hy (Run → Mantle)} (h : Season c m)
include h

lemma anchor_J : J (m 0) ≈ₛ 0 :=
  Blur.self.congr (h.stock_zero.mono fun h => h.spin.symm)

omit h [EE.Theory] [RegTheory] in
private lemma groundwork {Q : Prop} {a b : Hy (Run → ℝ)}
    (ha : Weave Q c (fun i _ => a i) q) (hb : Weave Q c (fun i _ => b i) q)
    (ha' : a 0 ≈ₛ 1) (hb' : b 0 ≈ₛ 0) (hq : Dome q) :
    Weave Q c (fun i => ground (a i) (b i)) q := by
  apply ((ha.pair hb).pair .id).mapAt (g := fun b => ground b.1.1 b.1.2 b.2)
    ((ha'.pair hb').pair .self)
  apply cd_tile (contDiffAt_fst.fst.mul contDiffAt_snd.fst)
    (contDiffAt_fst.snd.mul (contDiffAt_snd.fst.pow 2)) contDiffAt_snd.snd
  simpa only [zero_mul] using hq.good.pos.ne'

lemma weave_ground {Q : Prop} (hq : Dome q) :
    Weave Q c (fun i => ground (M (m i)) (J (m i))) q :=
  groundwork h.weave_M h.weave_J h.anchor_M h.anchor_J hq

lemma weave_residue (hq : Dome q) :
    Weave (q.1 < 0.11) c (fun i => residue (m i)) q :=
  (h.weave_portrait hq).sub (h.weave_ground hq)

lemma residue_sharp {x : Hy Dial} (hx : Ev (Dome x)) (hs : Ev (0 < x.1)) :
    ‖residue (m 1) x‖ ≲ (c.ε 0)^2*x.1^2 := by
  apply Bound.trans _ ((h.portrait_sharp hx hs).add (seed_sharp (blur_zero.mpr (c.tiny 0)) hx))
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [h.stock_one] with _ h
  rw [residue, M, J, h.mass, h.spin]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end Season

namespace Neat
variable {g k : Mantle} {n : P}

lemma sub (hg : Neat g n) (hk : Neat k n) :
    Neat (fun x => g x - k x) n where
  symm := hg.symm.sub hk.symm
  mixed := show Orbit.mixed (g n) - Orbit.mixed (k n) = 0 by rw [hg.mixed, hk.mixed, sub_zero]
  axis hp := congrArg₂ (· - ·) (hg.axis hp) (hk.axis hp)
  flip f := by simp [hg.flip, hk.flip, EE.pull, mul_sub, sub_mul]

lemma scale (hg : Neat g n) (a : ℝ) :
    Neat (fun x => a • g x) n where
  symm := hg.symm.smul _
  mixed := show a • Orbit.mixed (g n) = 0 by rw [hg.mixed, smul_zero]
  axis hp := congrArg (a * ·) (hg.axis hp)
  flip f := by simp [hg.flip, EE.pull]

lemma congr (hg : Neat g n) (he : ∀ x, rad x = rad n → g x = k x) :
    Neat k n where
  symm := he n rfl ▸ hg.symm
  mixed := he n rfl ▸ hg.mixed
  axis hp := he n rfl ▸ hg.axis hp
  flip f := by rw [← he n rfl, ← he _ (f.rad_run n), hg.flip]

end Neat

/-! ### Continuing through s=0 -/

open _root_.Set

def span := Ioo (-0.08:ℝ) 0.239
def through := Ioo (-0.08:ℝ) 0.08

lemma dome_of_span {s n} (hs : s ∈ span) (hn : rad n = 1) :
    Dome (s, n) :=
  ⟨abs_le.mpr ⟨le_trans (by norm_num) hs.1.le, hs.2.le⟩, hn⟩

lemma through_span : through ⊆ span :=
  Ioo_subset_Ioo le_rfl (by norm_num)

lemma extend_span {f g : ℝ → E} {s} (hs : s ∈ span)
    (hf : ∀ t ∈ through, ContDiffAt ℝ ω f t)
    (hg : ∀ t ∈ through, ContDiffAt ℝ ω g t)
    (he : ∀ t ∈ Ioo 0 0.239, f t = g t) :
    f s = g s := by
  rcases lt_or_ge 0 s with h|h
  · exact he s ⟨h, hs.2⟩
  have hx : 0.04 ∈ through := ⟨by norm_num, by norm_num⟩
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun t ht => (hf t ht).analyticAt)
    (fun t ht => (hg t ht).analyticAt)
    isPreconnected_Ioo hx
    (Eventually.mono (p := fun t => t ∈ Ioo 0 0.239)
      (Ioo_mem_nhds (by norm_num) (by norm_num)) he)
    ⟨hs.1, h.trans_lt (by norm_num)⟩

lemma neat_extend {g : ℝ → Mantle} {s n} (hn : rad n = 1)
    (ha : ∀ z, rad z = 1 → ∀ t ∈ through, ContDiffAt ℝ ω (fun u => g u z) t)
    (he : ∀ t ∈ Ioo 0 0.239, Neat (g t) n) (hs : s ∈ span) :
    Neat (g s) n where
  symm := extend_span hs (fun t ht => (ha n hn t ht).matrix_transpose)
    (ha n hn) (fun t ht => (he t ht).symm)
  mixed := extend_span hs (fun t ht => cd_mixed (ha n hn t ht))
    (fun _ _ => contDiffAt_const) (fun t ht => (he t ht).mixed)
  axis hp := extend_span hs
    (fun t ht => (ha n hn t ht).matrix_elem 1 1)
    (fun t ht => (ha n hn t ht).matrix_elem 2 2)
    (fun t ht => (he t ht).axis hp)
  flip f := extend_span (g := fun t => EE.pull f.robe (g t n))
    hs (ha _ ((f.rad_run n).trans hn))
    (fun t ht => (contDiffAt_const.matrix_mul (ha n hn t ht)).matrix_mul contDiffAt_const)
    (fun t ht => (he t ht).flip f)

end Taper

/-!
## Two terms at infinity

We compute the asymptotic metric on the meridian. In our tapered
chart the deviation from Schwarzschild plus linear spin is cubic
in reciprocal radius. We first prove convergence of the deviation
divided by s² along each meridian ray, using the oblate metric
calculation and the coefficients of the Ernst potentials.
Then a regular division argument gives smooth estimates with
secants on the remaining coefficient `glint`. We also obtain
structural properties of this remainder, including the elementary
flatness needed at the axis.
-/

open Drum Egg Cal Pap Sight Scopeglass Blend Basecoat Set
open scoped Matrix

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {c : Warp} {Q : Prop}

/-! ### Repeated division -/

namespace Pin
variable (p : Pin E)

def fade (f : E → F) (k : ℕ) (x : E) : Prop :=
  Tendsto (fun t : ℝ => (t^k)⁻¹ • f (x + t • p.d)) (𝓝[>] 0) (𝓝 0)

def peel : ℕ → (E → F) → E → F
| 0, f => f
| n+1, f => peel n (p.div f)

lemma peel_eq {x : E} (hx : p.q x ≠ 0) (n) (f : E → F) :
    p.peel n f x = ((p.q x)^n)⁻¹ • f x := by
  induction n generalizing f with
  | zero => simp [peel]
  | succ n ih => rw [peel, ih, p.div_of_ne hx, smul_smul, pow_succ, mul_inv]

variable {p} {f : E → F} {k : ℕ} {x : E}

lemma fade.div (h : p.fade f (k+1) x) (hx : p.q x = 0) :
    p.fade (p.div f) k x := by
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e : p.q (x + t • p.d) = t := by simp [hx, p.qd]
  rw [p.div_of_ne (e.trans_ne (show 0 < t from ht).ne'), e, smul_smul, pow_succ, mul_inv]

lemma fade.zero (h : p.fade f k x) (hc : ContinuousAt f x) : f x = 0 := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have a : Tendsto (fun t : ℝ => x + t • p.d) (𝓝[>] 0) (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.add (ht.smul (tendsto_const_nhds (x := p.d)))
  have b := (ht.pow k).smul h
  rw [smul_zero] at b
  apply tendsto_nhds_unique (hc.tendsto.comp a)
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact smul_inv_smul₀ (pow_ne_zero k (show 0 < t from ht).ne') _

end Pin

lemma Weave.peel [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {p : Pin E} {f : Hy (Run → E → F)} {a} (hf : Weave Q c f a)
    {k : ℕ} (hz : ∀ i, ∀ x : Hy E, x ≈ₛ a →
      Ev (p.q x = 0 → p.fade (f i) k x)) :
    Weave Q c (fun i => p.peel (k+1) (f i)) a := by
  induction k generalizing f
  all_goals
    have w : Weave Q c (fun i => p.div (f i)) a := by
      refine hf.div_pin fun i x hx => ?_
      filter_upwards [hz i x hx, (hf.leg i).cd hx] with _ h c
      exact fun hp => (h hp).zero c.continuousAt
  case zero => exact w
  case succ k ih =>
    exact ih w (fun i x hx => (hz i x hx).mono (fun h hp => (h hp).div hp))

open Orbit in
lemma double_zero : double (0 : Block) 0 = 0 := by
  apply block_ext <;>
    simp [double, block_ff, block_fb, block_bf, block_bb]

open Orbit in
lemma double_gap (a b c d : Block) (t : ℝ) :
    t • (double a b - double c d) = double (t • (a-c)) (t • (b-d)) := by
  apply block_ext <;>
    simp [double, Matrix.submatrix_sub, Matrix.submatrix_smul, block_ff, block_fb, block_bf, block_bb]

namespace Glint

/-! ### Algebra of the second-order coefficient -/

def slope := dslope Real.exp 0

lemma exp_eq (t) : Real.exp t = 1 + t * slope t := by
  have e := sub_smul_dslope Real.exp 0 t
  rw [Real.exp_zero, sub_zero, smul_eq_mul] at e
  rw [slope, e, add_sub_cancel]

lemma slope_zero : slope 0 = 1 := by simp [slope]

def stripe (n : P) (z : ℝ × ℝ × ℝ × ℝ × ℝ) :=
  let (f, t, h, g, r) := z
  double !![-f, t; t, h] (g • panel r n)

lemma stripe_zero (n r) : stripe n (0, 0, 0, 0, r) = 0 := by
  rw [stripe]
  simp only [neg_zero, zero_smul]
  convert double_zero using 2
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma cd_stripe (n) : ContDiff ℝ ω (stripe n) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    cd_double (cd_two contDiffAt_fst.neg contDiffAt_snd.fst
      contDiffAt_snd.fst contDiffAt_snd.snd.fst)
      (contDiffAt_snd.snd.snd.fst.smul (cd_panel contDiffAt_snd.snd.snd.snd contDiffAt_const))

/-- Coefficients of s² (a=M² n₀², i=−2J n₀). -/
def row (a i d L s f b k u : ℝ) :=
  (u, L*f*b-i, -u/f-d*f*s^2*b^2,
    (-u + a + (d+s^2*a) * (2*k * slope (2*(s^2*k)))) / f,
    d⁻¹)

variable {s f L d : ℝ}

private lemma fiber (hs : s ≠ 0) (hf : f ≠ 0) (i u b : ℝ)
    (hd : L^2 = d) (hu : f = d+s^2*u) :
    (s^2)⁻¹ •
      (!![-f, L*f*(s^2*b); L*f*(s^2*b), L^2*(f⁻¹-f*(s^2*b)^2)] -
       !![-d, s^2*i; s^2*i, 1]) =
      !![-u, L*f*b-i; L*f*b-i, -u/f-d*f*s^2*b^2] := by
  rw [hd]
  ext j l
  fin_cases j <;> fin_cases l <;> simp <;> field_simp
  · linarith
  · linear_combination -hu

private lemma pane (hs : s ≠ 0) (hf : f ≠ 0) (a d k u : ℝ)
    (hu : f = d+s^2*u) (p : Block) :
    (s^2)⁻¹ • ((f⁻¹ * Real.exp (2*(s^2*k))) • (d+s^2*a) • p - p) =
      ((-u + a + (d+s^2*a) * (2*k * slope (2*(s^2*k)))) / f) • p := by
  nth_rw 2 [← one_smul ℝ p]
  rw [smul_smul, ← sub_smul, smul_smul, exp_eq]
  congr 1
  field_simp
  linear_combination -hu

private lemma stripe_pay {n : P} {M J : ℝ}
    (hs : s ≠ 0) (hf : f ≠ 0) (hg : Good (M*s) 0) (hn : rad n = 1)
    (b k u) (hu : f = delta (M*s) 0 + s^2*u) :
    (s^2)⁻¹ •
      (EE.pull (glass (pureOb M 0 (s, n))) (stone f (s^2*b) (s^2*k)) -
       ground M J (s, n)) =
      stripe n (row (M^2*(n 0)^2) (-2*J*n 0) (delta (M*s) 0)
        (l (M*s) 0) s f b k u) := by
  simp only [glass, pureOb, shaped, zero_mul, ground, tile, row, stripe]
  rw [stone_pull, hg.jac_sq hn, hg.weight_eq hn, double_gap,
    show -2*(J*s^2)*n 0 = s^2*(-2*J*n 0) by ring,
    show ((M*s)^2-0)*(n 0)^2 = s^2*(M^2*(n 0)^2) by ring,
    fiber hs hf _ _ _ hg.l_sq hu, pane hs hf _ _ _ _ hu]

private lemma stripe_limit (n) (a i : ℝ)
    {d L f b k u : ℝ → ℝ}
    (hd : Tendsto d (𝓝 0) (𝓝 1))
    (hl : Tendsto L (𝓝 0) (𝓝 1))
    (hf : Tendsto f (𝓝 0) (𝓝 1))
    (hb : Tendsto b (𝓝 0) (𝓝 i))
    (hk : Tendsto k (𝓝 0) (𝓝 (-a/2)))
    (hu : Tendsto u (𝓝 0) (𝓝 0)) :
    Tendsto (fun s => stripe n (row a i (d s) (L s) s (f s) (b s) (k s) (u s))) (𝓝 0) (𝓝 0) := by
  have hs : Tendsto (fun s : ℝ => s^2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).pow 2
  have hp : Tendsto (fun s => slope (2*(s^2*k s))) (𝓝 0) (𝓝 1) := by
    rw [← slope_zero]
    refine (show ContinuousAt slope 0 from
      continuousAt_dslope_same.mpr Real.differentiableAt_exp).tendsto.comp
        (f := fun s => 2*(s^2*k s)) ?_
    simpa using (hs.mul hk).const_mul 2
  rw [← stripe_zero n 1]
  apply (cd_stripe n).continuous.continuousAt.tendsto.comp
  have hi := ((hl.mul hf).mul hb).sub_const i
  have hj := (hu.neg.div hf one_ne_zero).sub (((hd.mul hf).mul hs).mul (hb.pow 2))
  have hg := ((hu.neg.add_const a).add
    ((hd.add (hs.mul_const a)).mul ((hk.const_mul 2).mul hp))).div hf one_ne_zero
  rw [show (-0+a+(1+0*a)*(2*(-a/2)*1))/1 = 0 by ring] at hg
  simpa only [row, one_mul, sub_self, neg_zero, div_one, zero_mul, mul_zero, inv_one, Pi.div_apply]
    using hu.prodMk_nhds (hi.prodMk_nhds (hj.prodMk_nhds
      (hg.prodMk_nhds (hd.inv₀ one_ne_zero))))

/-! ### Along a ray -/

namespace Ray
variable (v : Dye) (n : P)

def w (s : ℝ) := (pureOb (mass v) 0 (s, n)).1
def y (s : ℝ) := sight s (w v n s)
def R (s : ℝ) := rad (w v n s)

def correction (s : ℝ) :=
  (-2*mass v+s*(mass v)^2*(n 1)^2)/(1+R v n s)

def heat (s : ℝ) := flare v (y v n s)

/-- Coefficient of s² for heat minus δ -/
def hiss (s : ℝ) :=
  2*mass v*correction v n s / R v n s -
    2*(tremor v (y v n s)).re/(R v n s)^2

def b (s : ℝ) := bow v (y v n s)/(R v n s)^2
def k (s : ℝ) := knot v (y v n s)/(R v n s)^2

variable {n}

lemma corr (hn : rad n = 1) {s} (hg : Good (mass v*s) 0) :
    R v n s - 1 = s * correction v n s := by
  have e : (R v n s)^2 = 1 - 2*(mass v*s) + (mass v*s)^2*(n 1)^2 := by
    simp [R, w, pureOb, shaped, rad_cast_sq hg, hn, delta]
  have hp : 0 < 1+R v n s := add_pos_of_pos_of_nonneg one_pos (rad_nonneg _)
  rw [correction, ← mul_div_assoc, eq_div_iff hp.ne']
  linear_combination e

lemma hiss_eq (hn : rad n = 1) {s} (hg : Good (mass v*s) 0) (hr : R v n s ≠ 0) :
    heat v n s = delta (mass v*s) 0 + s^2 * hiss v n s := by
  rw [heat, flare, light_eq, hiss, delta, show (y v n s).1 = s / R v n s from rfl]
  field_simp
  linear_combination 2*mass v*s*R v n s*(corr v hn hg)

lemma cloak_eq (s) : cloak (fresco v (y v n s)) =
    stone (heat v n s) (s^2*b v n s) (s^2*k v n s) := by
  simp only [cloak, fresco, heat, b, k]
  rw [show (y v n s).1 = s / R v n s from rfl, div_pow, div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc]

lemma w_limit (hn : rad n = 1) : Tendsto (w v n) (𝓝 0) (𝓝 n) :=
  (continuous_fst.tendsto _).comp (pureOb_limit (mass v) 0 hn)

lemma R_limit (hn : rad n = 1) : Tendsto (R v n) (𝓝 0) (𝓝 1) :=
  hn ▸ continuous_rad.continuousAt.tendsto.comp (w_limit v hn)

lemma y_limit (hn : rad n = 1) : Tendsto (y v n) (𝓝 0) (𝓝 (0, n)) := by
  have h : ContDiffAt ℝ ω (fun q : Dial => sight q.1 q.2) (0, n) :=
    cd_sight contDiffAt_fst contDiffAt_snd (rad_pos_iff.mp (hn.symm ▸ one_pos))
  rw [← sight_unit 0 hn]
  exact h.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds (w_limit v hn))

lemma correction_limit (hn : rad n = 1) :
    Tendsto (correction v n) (𝓝 0) (𝓝 (-mass v)) := by
  have h := (((tendsto_id (x := 𝓝 (0:ℝ))).mul_const ((mass v)^2)).mul_const ((n 1)^2)).const_add
    (-2*mass v)
  have e := h.div ((R_limit v hn).const_add 1) (by norm_num)
  rwa [show (-2*mass v+0*(mass v)^2*(n 1)^2)/(1+1) = -mass v by ring] at e

variable {v} (h : Kit v)
include h

lemma heat_limit (hn : rad n = 1) : Tendsto (heat v n) (𝓝 0) (𝓝 1) := by
  have c : ContinuousAt (flare v) (0, n) :=
    continuousAt_const.add (continuousAt_fst.mul (h.ready (front_zero hn)).light.continuousAt)
  rw [← flare_zero v n]
  exact c.tendsto.comp (y_limit v hn)

lemma hiss_limit (hn : rad n = 1) : Tendsto (hiss v n) (𝓝 0) (𝓝 0) := by
  have hr := R_limit v hn
  have ht := (h.ready (front_zero hn)).tremor.tendsto.comp (y_limit v hn)
  rw [h.tremor_zero] at ht
  have hi : Tendsto (fun s => (tremor v (y v n s)).re) (𝓝 0) (𝓝 (-(mass v)^2)) :=
    (Complex.continuous_re.tendsto _).comp ht
  have e := (((correction_limit v hn).const_mul (2*mass v)).div hr one_ne_zero).sub
    ((hi.const_mul 2).div (hr.pow 2) (by norm_num))
  rwa [show 2*mass v*(-mass v)/1 - 2*(-(mass v)^2)/1^2 = 0 by ring] at e

lemma b_limit (hn : rad n = 1) :
    Tendsto (b v n) (𝓝 0) (𝓝 (-2*spin v*n 0)) := by
  have e := ((h.ready (front_zero hn)).bow.tendsto.comp (y_limit v hn)).div
    ((R_limit v hn).pow 2) (by norm_num)
  rwa [h.bow_zero hn, one_pow, div_one] at e

lemma k_limit (hn : rad n = 1) :
    Tendsto (k v n) (𝓝 0) (𝓝 (-((mass v)^2*(n 0)^2)/2)) := by
  have e := ((h.ready (front_zero hn)).knot.tendsto.comp (y_limit v hn)).div
    ((R_limit v hn).pow 2) (by norm_num)
  rwa [h.knot_zero hn, one_pow, div_one, div_mul_eq_mul_div, neg_mul] at e

lemma limit (hn : rad n = 1) :
    Tendsto (fun s => (s^2)⁻¹ • (look v (s, pureOb (mass v) 0 (s, n)) -
      ground (mass v) (spin v) (s, n))) (𝓝[>] 0) (𝓝 0) := by
  have hd : Tendsto (fun s => delta (mass v*s) 0) (𝓝 0) (𝓝 1) := by
    unfold delta
    simpa using ((((tendsto_id (x := 𝓝 (0:ℝ))).const_mul (mass v)).const_mul 2).const_sub 1)
  have hl := hd.sqrt
  rw [Real.sqrt_one] at hl
  have ht := heat_limit h hn
  apply ((stripe_limit n _ _ hd hl ht (b_limit h hn) (k_limit h hn)
    (hiss_limit h hn)).mono_left nhdsWithin_le_nhds).congr'
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hd.eventually (lt_mem_nhds zero_lt_one),
    ht.eventually (lt_mem_nhds zero_lt_one),
    (R_limit v hn).eventually (lt_mem_nhds zero_lt_one)] with s hd hf hr
  intro hs
  have hg : Good (mass v*s) 0 := ⟨hd, by unfold delta at hd; linarith⟩
  rw [look]
  change _ = _ • (EE.pull _ (cloak (fresco v (y v n s))) - _)
  rw [cloak_eq, stripe_pay (show 0 < s from hs).ne' hf.ne' hg hn _ _ _
    (hiss_eq v hn hg hr.ne')]
  rfl

end Ray

lemma limit {m : Mantle} (h : Almanac m) {n : P} (hn : rad n = 1) :
    Tendsto (fun s => (s^2)⁻¹ • residue m (s, n)) (𝓝[>] 0) (𝓝 0) := by
  refine (Ray.limit h.kit hn).congr' (eventually_nhdsWithin_of_eventually_nhds ?_)
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 0.11)] with s hs
  rw [residue, portrait, sprig_low m (q := (s, n)) hs]; rfl

/-! ### Regular division -/

def focus (q : Dial) := (q.1, dir q.2)

lemma focus_unit {q} (h : rad q.2 = 1) : focus q = q := by simp [focus, dir, h]

lemma cd_focus {q} (hq : q.2 ≠ 0) : ContDiffAt ℝ ω focus q :=
  contDiffAt_fst.prodMk ((contDiffAt_dir hq).comp q contDiffAt_snd)

/-- First normalize direction, then divide by s³. -/
def raw (m : Mantle) := Pin.time.peel 3 (residue m ∘ focus)

lemma raw_eq (m) {q : Dial} (hq : rad q.2 = 1) (hs : q.1 ≠ 0) :
    raw m q = (q.1^3)⁻¹ • residue m q := by
  rw [raw, Pin.peel_eq (p := Pin.time) hs, Function.comp_apply, focus_unit hq]
  rfl

end Glint

open Glint

lemma Glint.fade {m : Mantle} (h : Almanac m) {q : Dial} (hs : q.1 = 0) (hq : q.2 ≠ 0) :
    Pin.time.fade (residue m ∘ focus) 2 q := by
  simpa [Pin.fade, focus, Pin.time, hs] using Glint.limit h (rad_dir hq)

/-- The cubic metric remainder, with direction normalized. -/
def glint (m : Mantle) := Glint.raw m ∘ focus

namespace Season
variable [EE.Theory] [RegTheory] {m : Hy (Run → Mantle)} (h : Season c m)
include h

lemma weave_raw {q : Dial} (hq : Dome q) :
    Weave (q.1 < 0.11) c (fun i => Glint.raw (m i)) q := by
  have hn : q.2 ≠ 0 := rad_pos_iff.mp (hq.2.symm ▸ one_pos)
  apply Weave.peel (k := 2)
  · exact (h.weave_residue hq).comp (.analytic (cd_focus hn))
      (by rw [focus_unit hq.2]; exact .self)
  · intro i x hx
    filter_upwards [h.almanac i, hx.snd.ne hn] with _ h hn
    exact fun hs => Glint.fade h hs hn

lemma weave_glint {q : Dial} (hs : |q.1| ≤ 0.239) (hn : q.2 ≠ 0) :
    Weave (q.1 < 0.11) c (fun i => glint (m i)) q :=
  (h.weave_raw (q := focus q) ⟨hs, rad_dir hn⟩).comp
    (.analytic (cd_focus hn)) .self

end Season

/-! ### Interface for meridian and Cartesian output

The remainder `error` as well as the two scalar parameters
are controlled in both secants. The remainder vanishes
on the Schwarzschild sheet; on the Kerr sheet with spin a we
also have the sharper pointwise estimate ≲ a²/s.
-/

structure Folio (d : ℕ) where
  mass : ℝ
  spin : ℝ
  error : ℝ × V d → Quad

variable {d : ℕ}

structure Folio.Anchor (F : Folio d) : Prop where
  mass : F.mass = 1
  spin : F.spin = 0
  zero {s n} : s ∈ span → rad n = 1 → F.error (s, n) = 0

structure Binding (c : Warp) (f : Hy (Run → Folio d)) : Prop where
  anchor : Ev ((f 0).Anchor)
  one : Ev ((f 1).mass = 1 ∧ (f 1).spin = c.ε 0)
  params : Weave True c (fun i _ => ((f i).mass, (f i).spin)) (0:ℝ)
  error {q : ℝ × V d} : q.1 ∈ span → q.2 ≠ 0 →
    Weave (q.1 ∈ through) c (fun i => (f i).error) q
  sharp {q : Hy (ℝ × V d)} : Ev (q.1 ∈ Ioo 0 0.239 ∧ rad q.2 = 1) →
    ‖q.1 • (f 1).error q‖ ≲ (c.ε 0)^2

def Band (r : ℝ) : Prop := r ∈ Icc 4.19 4.5

lemma Band.range {x : V d} (hx : Band (rad x)) : Range x :=
  lt_of_lt_of_le (by norm_num) hx.1

lemma Band.lower {x : V d} (hx : Band (rad x)) : 0.2 < (compass x).1 :=
  lt_of_lt_of_le (by norm_num) (inv_anti₀ hx.range.pos hx.2)

namespace Folio

def edge (f : Folio 2) (q : Dial) := ground f.mass f.spin q + q.1^3 • f.error q

structure Margin (f : Folio 2) (m : Mantle) : Prop where
  neat {s n} : s ∈ span → n ≠ 0 → Neat (fun z => f.error (s, z)) n
  air {x} : Range x → Air (f.edge ∘ compass) x
  band {x} : Band (rad x) → f.edge (compass x) = m x

end Folio

structure Meridian (c : Warp) (m : Hy (Run → Mantle)) (f : Hy (Run → Folio 2)) : Prop
    extends Binding c f where
  margin (i : Run) : Ev ((f i).Margin (m i))

def leaf (m : Mantle) : Folio 2 where
  mass := M m
  spin := J m
  error := glint m

lemma Air.congr {m k : Mantle} {x} (hm : Air m x) (he : m =ᶠ[𝓝 x] k) : Air k x := by
  intro hp y hy
  subst x
  apply (hm hp y rfl).congr
  have t := (niceV_real.mp (nice_project y)).differentiableAt.continuousAt
  filter_upwards [t.eventually he] with z hz
  rw [column, column, hz]

lemma glint_eq (m) {q : Dial} (hq : rad q.2 = 1) (hs : q.1 ≠ 0) :
    glint m q = (q.1^3)⁻¹ • residue m q := by
  rw [glint, Function.comp_apply, focus_unit hq, Glint.raw_eq m hq hs]

lemma leaf_edge (m) {q : Dial} (hq : rad q.2 = 1) (hs : q.1 ≠ 0) :
    (leaf m).edge q = portrait m q := by
  rw [Folio.edge]
  change ground (M m) (J m) q + q.1^3 • glint m q = _
  rw [glint_eq m hq hs, smul_inv_smul₀ (pow_ne_zero _ hs), residue, add_sub_cancel]

lemma leaf_compass (m) {x : P} (hx : Range x) :
    (leaf m).edge (compass x) = portrait m (compass x) :=
  leaf_edge m hx.dome.2 hx.inv.ne'

lemma Neat.glint_event {m : Mantle} (h : Almanac m) {s n} (hn : rad n = 1)
    (hs : s ∈ Ioo 0 0.239) :
    Neat (fun z => glint m (s, z)) n :=
  (((h.neat hs hn).sub (tile_neat (M m*s) (J m*s^2) n)).scale ((s^3)⁻¹)).congr
    fun x he => (glint_eq m (q := (s, x)) (he.trans hn) hs.1.ne').symm

lemma Neat.direction {g : Mantle} {n : P} (h : Neat g (dir n)) :
    Neat (fun z => g (dir z)) n where
  symm := h.symm
  mixed := h.mixed
  axis hp := h.axis (by simp [dir, hp])
  flip f := by rw [dir, f.rad_run, ← f.run_smul]; exact h.flip f

lemma Neat.glint_direction {m s n} (hn : n ≠ 0)
    (h : Neat (fun z => glint m (s, z)) (dir n)) :
    Neat (fun z => glint m (s, z)) n := by
  refine h.direction.congr fun x he => ?_
  have hx := rad_pos_iff.mp (he.symm ▸ rad_pos_iff.mpr hn)
  rw [glint, Function.comp_apply, focus_unit (rad_dir hx)]
  rfl

namespace Glint
variable {m : Mantle}

def Lucid (g : Dial → Quad) : Prop :=
  ∀ n, rad n = 1 → ∀ t ∈ through, ContDiffAt ℝ ω (fun s => g (s, n)) t

lemma margin [EE.Theory] (h : Almanac m) (ha : Lucid (glint m)) :
    (leaf m).Margin m where
  neat hs hn := Neat.glint_direction hn (neat_extend (rad_dir hn) ha
    (fun _ => Neat.glint_event h (rad_dir hn)) hs)
  air hx := (h.air hx).congr (hx.germ.mono fun _ hz => (leaf_compass m hz).symm)
  band hx := by
    rw [leaf_compass m hx.range, portrait_match h.toRecord hx.range.dome hx.lower, un_compass]

lemma anchor (h : Stock m 0) (ha : Lucid (glint m)) :
    (leaf m).Anchor where
  mass := h.mass
  spin := h.spin
  zero {s n} hs hn := by
    apply extend_span hs (ha n hn) (g := fun _ => 0) (fun _ _ => contDiffAt_const)
    intro t ht
    have hr : t ∈ span := ⟨lt_trans (by norm_num) ht.1, ht.2⟩
    rw [glint_eq m (q := (t, n)) hn ht.1.ne',
      residue_anchor h (dome_of_span hr hn) ht.1, smul_zero]

end Glint

lemma damp_span {s} (hs : s ∈ span) : |s| ≤ 0.239 :=
  abs_le.mpr ⟨le_trans (by norm_num) hs.1.le, hs.2.le⟩

namespace Season
variable [EE.Theory] [RegTheory] {m : Hy (Run → Mantle)} (h : Season c m)
include h

omit h [EE.Theory] [RegTheory] in
private lemma lucid_of {g : Hy (Dial → Quad)}
    (h : ∀ q, Dome q → Silk (q.1 < 0.11) g q) : Ev (Lucid g) := by
  refine ev_forall.mpr fun n => ev_imp.mpr fun hn =>
    ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  have hx : Ev (Dome (t, n)) := by
    filter_upwards [hn, ht] with _ hn ht
    exact dome_of_span (through_span ht) hn
  obtain ⟨q, hq, hb⟩ := Blur.compact compact_dome hx
  have ha : q.1 < 0.11 := (hb.fst.le .self (ht.mono fun h => h.2.le)).trans_lt (by norm_num)
  filter_upwards [(h q hq).cd hb] with _ h
  rw [sheen_of ha] at h
  exact h.comp t (contDiffAt_id.prodMk contDiffAt_const)

lemma lucid (i) : Ev (Lucid (glint (m i))) :=
  lucid_of fun _ hq => (h.weave_glint hq.1 (rad_pos_iff.mp (hq.2.symm ▸ one_pos))).leg i

lemma glint_sharp {q : Hy Dial} (hq : Ev (q.1 ∈ Ioo 0 0.239 ∧ rad q.2 = 1)) :
    ‖q.1 • glint (m 1) q‖ ≲ (c.ε 0)^2 := by
  have hx : Ev (Dome q) :=
    hq.mono fun h => ⟨(abs_of_pos h.1.1).trans_le h.1.2.le, h.2⟩
  have hp := hq.mono fun h => h.1.1
  have hr : (q.1^2)⁻¹ ≲ (q.1^2)⁻¹ := .rfl
  refine (Bound.of_ev_eq ?_).trans ((hr.mul (h.residue_sharp hx hp)).trans (.of_ev_eq ?_))
  · filter_upwards [hq] with _ h
    have e : q.1 * (q.1^3)⁻¹ = (q.1^2)⁻¹ := by
      have := h.1.1; field_simp
    rw [glint_eq _ h.2 h.1.1.ne', smul_smul, e, norm_smul,
      Real.norm_of_nonneg (inv_nonneg_of_nonneg (sq_nonneg _))]
  · exact hp.mono fun hp => by field_simp

lemma meridian : Meridian c m (fun i => leaf (m i)) where
  anchor := (h.stock_zero.and (h.lucid 0)).mono fun h => Glint.anchor h.1 h.2
  one := h.stock_one.mono fun h => ⟨h.mass, h.spin⟩
  params := h.weave_M.pair h.weave_J
  error hs hn := (h.weave_glint (damp_span hs) hn).mono fun ht =>
    ht.2.trans (by norm_num)
  sharp := h.glint_sharp
  margin i := ((h.almanac i).and (h.lucid i)).mono fun h => Glint.margin h.1 h.2

end Season

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl
