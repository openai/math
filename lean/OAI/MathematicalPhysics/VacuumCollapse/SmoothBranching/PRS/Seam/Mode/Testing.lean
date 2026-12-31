module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Mode.Setup.Bounds
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Linearized balances and mode test

PRS I.D.5, one complex mode in EF gauge (see `Column`, `Rig`).

Strong solutions off-horizon have classical transport. We take moments there.
Fluctuations carry the time factor exp(−λs); to avoid any need for differentiable
dependence on solution parameters we calculate directly with linearized quantities.

The constraint defects can be written in terms of the **fluxes**
of moments. Their continuity across the horizon is clear thanks to
the bounds in `Bounds`. By transport (with a compact integration range
in z locally away from the horizon), the fluxes have y derivatives expressible
entirely in terms of the other fields, no derivatives of moments needed.
This gives a regular propagation system for the three defects either side.
From zero defects at the seam we obtain global vanishing. In the Minkowski
core this gives pure gauge data.

Finally we prove `Testing` in full:
* the pure problem (no seam controls), solvable if the primary passes the
  kernel test;
* the augmented problem, solvable whether or not it passes.

In both cases surjectivity follows from injectivity via a Fredholm argument.
For the augmented problem, we ask the core readings to vanish and the
profile to equal the prediction from `Chart`. In the kernel this kills the
gas data at the turns and at a cut just above the horizon. Balances kill
the core data entirely. The Volterra arguments of `Bounds` then give global
vanishing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Mode

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Interval FastInstances

section

open Sphere

namespace Setup

variable {s : Setup} {h : Column} {y z : ℝ}

def good (s : Setup) : Set ℝ := {y | y ∈ s.I ∧ y ≠ s.c}

lemma around (hy : y ∈ s.good) : ∀ᶠ y in 𝓝 y, y ∈ s.good :=
  (s.near hy.1).and (eventually_ne_nhds hy.2)

namespace Strong

variable (H : s.Strong h)
include H

lemma along (hy : y ∈ s.good) : h.Along s.r s.lam y :=
  ⟨H.rows _ hy.1 hy.2, fun z hz => (H.phase _ hy.1 hy.2 z hz).transport⟩

lemma u (hy : y ∈ s.good) : ContDiffAt ℝ 1 h.u y :=
  c1 ((around hy).mono fun _ ht => ⟨(H.along ht).du, (H.low _ ht.1).d⟩)

lemma regular (hy : y ∈ s.good) : h.Regular y := by
  exact
    { u := H.u hy
      v := (H.low _ hy.1).v
      w := (H.low _ hy.1).w
      g := fun z hz => (H.phase _ hy.1 hy.2 z hz).smooth
      d := by
        refine c1 (df := fun t => 2*(s.r.l t : ℂ) * h.d t - h.D s.r t) ?_
        filter_upwards [around hy] with t ht
        exact ⟨(H.along ht).dd, ((continuousAt_const.mul
          (s.dl ht.1).continuousAt.ofReal).mul (H.low _ ht.1).d).sub (H.deltaD ht.1 ht.2)⟩
      p := by
        refine c1 (df := h.B s.r) ?_
        filter_upwards [around hy] with t ht
        have a := H.low _ ht.1
        exact ⟨(H.along ht).dp, (((continuousAt_const.mul a.d).mul
          (s.frozen ht.1).dP.continuousAt.ofReal).add ((continuousAt_const.mul
          (s.dl ht.1).continuousAt.ofReal).mul a.p)).neg.sub ((H.deltaC ht.1).div_const _)⟩ }

end Strong

/-! ## Transport of quadratic quantities -/

namespace Rules

abbrev Field := ℝ → ℝ → ℂ

def dy (f : Field) (y z : ℝ) := deriv (fun t => f t z) y
def dz (f : Field) (y z : ℝ) := deriv (f y) z

abbrev Joint (f : Field) (y z : ℝ) := ContDiffAt ℝ 1 (Function.uncurry f) (y, z)

variable {f g : Field}

lemma Joint.left (hf : Joint f y z) : ContDiffAt ℝ 1 (fun t => f t z) y :=
  hf.comp y (contDiffAt_id.prodMk contDiffAt_const)

lemma Joint.right (hf : Joint f y z) : ContDiffAt ℝ 1 (f y) z :=
  hf.comp z (contDiffAt_const.prodMk contDiffAt_id)

lemma Joint.hy (hf : Joint f y z) : HasDerivAt (fun t => f t z) (dy f y z) y :=
  (hf.left.differentiableAt one_ne_zero).hasDerivAt

lemma Joint.hz (hf : Joint f y z) : HasDerivAt (f y) (dz f y z) z :=
  (hf.right.differentiableAt one_ne_zero).hasDerivAt

def dir (Q K : ℂ) (f : Field) (y z : ℝ) := Q * dy f y z - K * z * dz f y z

lemma dir_add (hf : Joint f y z) (hg : Joint g y z) (Q K : ℂ) :
    dir Q K (f+g) y z = dir Q K f y z + dir Q K g y z := by
  have a : dy (f+g) y z = _ := (hf.hy.add hg.hy).deriv
  have b : dz (f+g) y z = _ := (hf.hz.add hg.hz).deriv
  unfold dir; rw [a, b]; ring

lemma dir_mul (hf : Joint f y z) (hg : Joint g y z) (Q K : ℂ) :
    dir Q K (f*g) y z = dir Q K f y z * g y z + f y z * dir Q K g y z := by
  have a : dy (f*g) y z = _ := (hf.hy.mul hg.hy).deriv
  have b : dz (f*g) y z = _ := (hf.hz.mul hg.hz).deriv
  unfold dir; rw [a, b]; ring

/-- Background and fluctuation. -/
structure Twins where
  base : Field
  wave : Field

open Twins

def couple (F G : Twins) : Twins := ⟨F.base * G.base, F.wave * G.base + F.base * G.wave⟩

def speed (s : Setup) (y z : ℝ) : ℂ := s.r.q y + (z : ℂ)^2/2

/-- Both background transport and its linearization with a multiplicative source. -/
structure Carries (s : Setup) (h : Column) (y z : ℝ) (F : Twins) (a b : ℂ) : Prop where
  base : Joint F.base y z
  wave : Joint F.wave y z
  base_dir : dir (speed s y z) (s.r.k y) F.base y z = a * F.base y z
  wave_dir : dir (speed s y z) (s.r.k y) F.wave y z + dir (h.v y) (h.w y) F.base y z =
    (s.lam+a) * F.wave y z + b * F.base y z

lemma Joint.prod (hf : Joint f y z) (hg : Joint g y z) : Joint (f*g) y z :=
  hf.mul hg

lemma Carries.mul {F G : Twins} {a b a' b' : ℂ}
    (hf : Carries s h y z F a b) (hg : Carries s h y z G a' b') :
    Carries s h y z (couple F G) (a+a') (b+b') := by
  refine ⟨hf.base.prod hg.base, (hf.wave.prod hg.base).add (hf.base.prod hg.wave), ?_, ?_⟩
  · simp only [couple, dir_mul hf.base hg.base, Pi.mul_apply, hf.base_dir, hg.base_dir]
    ring
  · simp only [couple, dir_add (hf.wave.prod hg.base) (hf.base.prod hg.wave),
      dir_mul hf.wave hg.base, dir_mul hf.base hg.wave, dir_mul hf.base hg.base,
      Pi.add_apply, Pi.mul_apply, hf.base_dir, hg.base_dir]
    linear_combination G.base y z * hf.wave_dir + F.base y z * hg.wave_dir

/-! ### The transported fields -/

def photons (s : Setup) (h : Column) : Twins := ⟨fun y z => s.r.f y z, h.g⟩

lemma expand_dir {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : ℝ × ℝ →L[ℝ] X) (a b : ℝ) :
    L (a, b) = a • L (1, 0) + b • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr
  <;> simp

lemma photons_carry (H : s.Strong h) (hy : y ∈ s.good) (hz : 0 < z) :
    Carries s h y z (photons s h) 1 0 := by
  have gas := H.phase y hy.1 hy.2 z hz
  have F := s.frozen hy.1
  have f := (F.df z hz).hasFDerivAt
  have dy' := (hasDerivAt_id' y).prodMk (hasDerivAt_const _ z)
  have dz' := (hasDerivAt_const _ y).prodMk (hasDerivAt_id' z)
  have yy := f.comp_hasDerivAt y dy'
  have zz := f.comp_hasDerivAt z dz'
  have Y : dy (photons s h).base y z = Pair.fy s.r y z := yy.ofReal_comp.deriv
  have Z : dz (photons s h).base y z = Pair.fz s.r y z := zz.ofReal_comp.deriv
  refine ⟨liftC ((s.f_smooth hy.1 hz).of_le (by norm_num)), gas.smooth, ?_, ?_⟩
  · have t := F.transport z hz
    rw [expand_dir, smul_eq_mul, smul_eq_mul] at t
    have tc := congrArg Complex.ofReal t
    push_cast at tc
    rw [dir, Y, Z, speed]
    unfold Pair.fy Pair.fz photons
    linear_combination tc
  · have g := (gas.smooth.differentiableAt one_ne_zero).hasFDerivAt
    have gy := g.comp_hasDerivAt y dy'
    have gz := g.comp_hasDerivAt z dz'
    have gy' : dy (photons s h).wave y z = _ := gy.deriv
    have gz' : dz (photons s h).wave y z = _ := gz.deriv
    have tr := gas.transport
    rw [expand_dir, Complex.real_smul, Complex.real_smul] at tr
    push_cast at tr
    rw [dir, dir, Y, Z, gy', gz', speed]
    unfold photons
    linear_combination tr

lemma dir_left {f : ℝ → ℂ} {D : ℂ} (hf : HasDerivAt f D y) (Q K : ℂ) (z : ℝ) :
    dir Q K (fun t _ => f t) y z = Q * D := by
  simp [dir, dy, dz, hf.deriv]

def radius (s : Setup) (h : Column) : Twins :=
  ⟨fun y _ => s.r.R y, fun y _ => -h.u y * s.r.R y⟩

lemma radius_carry (H : s.Strong h) (hy : y ∈ s.good) (z : ℝ) :
    Carries s h y z (radius s h)
      (-speed s y z * s.r.l y)
      (s.lam * h.u y - h.v y * s.r.l y - speed s y z * h.d y) := by
  have sm : ContDiffAt ℝ 1 s.r.R y :=
    c1 (df := fun t => -s.r.l t * s.r.R t)
      ((s.near hy.1).mono fun _ ht => ⟨(s.frozen ht).dR,
        (s.dl ht).continuousAt.neg.mul (s.frozen ht).dR.continuousAt⟩)
  have d := (s.frozen hy.1).dR.ofReal_comp
  push_cast at d
  refine ⟨(liftC sm).comp (y, z) contDiffAt_fst,
    ((H.u hy).neg.mul (liftC sm)).comp (y, z) contDiffAt_fst, ?_, ?_⟩
  · simp only [radius, dir_left d]
    ring
  · simp only [radius, dir_left d, dir_left ((H.along hy).du.fun_neg.fun_mul d)]
    ring

def factorZ (i : ℤ) : Twins := ⟨fun _ z => ((z^i : ℝ) : ℂ), fun _ _ => 0⟩

lemma factor_carry (s : Setup) (h : Column) (i : ℤ) (y : ℝ) (hz : 0 < z) :
    Carries s h y z (factorZ i) (-(i:ℂ) * s.r.k y) (-(i:ℂ) * h.w y) := by
  have sm : ContDiffAt ℝ 1 (fun z : ℝ => z^i) z :=
    c1 (df := fun t => i*t^(i-1))
      ((eventually_ne_nhds hz.ne').mono fun t ht => ⟨hasDerivAt_zpow i t (.inl ht),
        continuousAt_const.mul (continuousAt_id.zpow₀ _ (.inl ht))⟩)
  have dd (Q K : ℂ) :
      dir Q K (factorZ i).base y z = -(i:ℂ)*K * (factorZ i).base y z := by
    simp only [dir, factorZ, dy, dz, deriv_const,
      (hasDerivAt_zpow i z (.inl hz.ne')).ofReal_comp.deriv]
    rw [zpow_sub₀ hz.ne', zpow_one]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hz.ne']
    ring
  refine ⟨(liftC sm).comp (y, z) contDiffAt_snd, contDiffAt_const, dd _ _, ?_⟩
  rw [dd]
  simp [dir, factorZ, dy, dz]

/-! ### Flux of a transported pair -/

def Y (s : Setup) (h : Column) (F : Twins) (y z : ℝ) :=
  h.v y * F.base y z + speed s y z * F.wave y z

def Z (s : Setup) (h : Column) (F : Twins) (y z : ℝ) :=
  -(z : ℂ) * (h.w y * F.base y z + (s.r.k y : ℂ) * F.wave y z)

variable {a b : ℂ} {F : Twins}

lemma Carries.Y_joint (c : Carries s h y z F a b) (H : s.Solution h) (hy : y ∈ s.I) :
    Joint (Y s h F) y z :=
  (((H.low _ hy).v.comp (y, z) contDiffAt_fst).mul c.base).add
    ((((liftC (s.q_smooth hy)).comp (y, z) contDiffAt_fst).add
      (((liftC contDiffAt_snd).pow 2).div_const _)).mul c.wave)

lemma Carries.Z_right (c : Carries s h y z F a b) : ContDiffAt ℝ 1 (Z s h F y) z :=
  (liftC contDiffAt_id).neg.mul
    ((contDiffAt_const.mul c.base.right).add (contDiffAt_const.mul c.wave.right))

lemma Carries.div (c : Carries s h y z F a b) (H : s.Solution h) (hy : y ∈ s.good) :
    dy (Y s h F) y z + dz (Z s h F) y z =
    (s.lam+a-2*s.r.k y)*F.wave y z + (b-2*h.w y)*F.base y z := by
  have ds : HasDerivAt (fun t => speed s t z) (-(s.r.k y : ℂ)) y := by
    have f := (s.frozen hy.1).dq.ofReal_comp
    push_cast at f
    exact f.add_const _
  have y' : dy (Y s h F) y z = _ :=
    (((H.rows _ hy.1 hy.2).dv.mul c.base.hy).add (ds.mul c.wave.hy)).deriv
  have z' : dz (Z s h F) y z = _ :=
    ((hasDerivAt_id' z).ofReal_comp.fun_neg.mul
      ((c.base.hz.const_mul _).fun_add (c.wave.hz.const_mul _))).deriv
  rw [y', z', Complex.ofReal_one]
  have t := c.wave_dir
  unfold dir at t
  linear_combination t

/-! ### Density per dz: R² f² z^(j−1) and fluctuation -/

def density (s : Setup) (h : Column) (j : ℤ) : Twins :=
  let p := couple (radius s h) (photons s h)
  couple (couple p p) (factorZ (j-1))

end Rules

def rate (s : Setup) (j : ℤ) (y : ℝ) : ℂ := 2*(s.r.P y : ℂ) - (j+1:ℂ)*s.r.k y

def potential (s : Setup) (h : Column) (y : ℝ) : ℂ :=
  s.lam*h.u y - (s.r.q y * h.d y + h.v y * s.r.l y)

def drate (s : Setup) (h : Column) (j : ℤ) (y : ℝ) : ℂ :=
  2*s.potential h y - (j+1:ℂ)*h.w y

open Rules

lemma Strong.carry_density (H : s.Strong h) (hy : y ∈ s.good) (hz : 0 < z) (j : ℤ) :
    Carries s h y z (density s h j)
      (s.rate j y + 2*s.r.k y - (z:ℂ)^2*s.r.l y)
      (s.drate h j y + 2*h.w y - (z:ℂ)^2*h.d y) := by
  have p := (radius_carry H hy z).mul (photons_carry H hy hz)
  simp only [density]
  convert (p.mul p).mul (factor_carry s h (j-1) y hz) using 1
  · unfold speed rate Radial.P
    push_cast
    ring
  · unfold speed drate potential
    push_cast
    ring

lemma density_next (s : Setup) (h : Column) (j : ℤ) (y) (hz : 0 < z) :
    (density s h (j+2)).base y z = (z:ℂ)^2 * (density s h j).base y z ∧
    (density s h (j+2)).wave y z = (z:ℂ)^2 * (density s h j).wave y z := by
  simp only [density]
  generalize couple (radius s h) (photons s h) = p
  generalize couple p p = q
  simp only [couple, Pi.mul_apply, Pi.add_apply, factorZ,
    show j+2-1 = 2+(j-1) by omega, zpow_add₀ hz.ne', zpow_ofNat]
  push_cast
  constructor <;> ring

lemma density_zero (h : Column) (j : ℤ) (hf : s.r.f y z = 0) :
    (density s h j).base y z = 0 ∧ (density s h j).wave y z = 0 := by
  simp [density, couple, photons, hf]

/-! ## Compact integration over momentum -/

def M (s : Setup) (j : ℤ) (y : ℝ) : ℂ :=
  (((s.r.R y)^2 * Radial.moment j (s.r.f y) : ℝ) : ℂ)

def delta (s : Setup) (h : Column) (j : ℤ) (y : ℝ) : ℂ :=
  h.moment s.r j y - 2*h.u y * s.M j y

variable {a : ℝ}

def window (a : ℝ) := Icc a 10000

structure Range (s : Setup) (a y : ℝ) : Prop where
  mem : y ∈ s.good
  pos : 0 < a
  lt : a < 10000
  contains : ∀ z, s.r.f y z ≠ 0 → z ∈ Ioo a 10000

lemma Range.positive (r : s.Range a y) (hz : z ∈ window a) : 0 < z := r.pos.trans_le hz.1

lemma window_near (hy : y ∈ s.good) : ∃ a, ∀ᶠ t in 𝓝 y, s.Range a t := by
  obtain ⟨a, p, b⟩ := exists_between (lt_min (show (0:ℝ)<10000 by norm_num)
    (div_pos (abs_pos.mpr (s.q_ne hy.1 hy.2)) (show (0:ℝ)<6000 by norm_num)))
  refine ⟨a, ?_⟩
  obtain ⟨b, q⟩ := lt_min_iff.mp b
  filter_upwards [around hy, ((s.q_smooth hy.1).continuousAt.abs.div_const 6000)
    (Ioi_mem_nhds q)] with t ht (g : a < |s.r.q t|/6000)
  exact ⟨ht, p, b, fun z nz => ⟨by linarith [s.momentum ht.1 nz],
    ((s.frozen ht.1).support _ nz).2⟩⟩

structure Collect (a : ℝ) (f : ℝ → ℂ) (x : ℂ) : Prop where
  ok : IntegrableOn f (window a)
  eq : ∫ z in window a, f z = x

namespace Collect
variable {f g : ℝ → ℂ} {x w : ℂ}

lemma add (hf : Collect a f x) (hg : Collect a g w) :
    Collect a (fun z => f z + g z) (x+w) :=
  ⟨hf.ok.integrable.add hg.ok, by rw [integral_add hf.ok hg.ok, hf.eq, hg.eq]⟩

lemma sub (hf : Collect a f x) (hg : Collect a g w) :
    Collect a (fun z => f z - g z) (x-w) :=
  ⟨hf.ok.integrable.sub hg.ok, by rw [integral_sub hf.ok hg.ok, hf.eq, hg.eq]⟩

lemma scale (hf : Collect a f x) (c : ℂ) : Collect a (fun z => c*f z) (c*x) :=
  ⟨hf.ok.integrable.const_mul _, by rw [integral_const_mul, hf.eq]⟩

lemma integral_eq (hf : Collect a f x) (h : EqOn g f (window a)) :
    ∫ z in window a, g z = x :=
  (setIntegral_congr_fun measurableSet_Icc h).trans hf.eq

end Collect

lemma reduce (r : s.Range a y) (f : ℝ → ℂ) (off : ∀ z, s.r.f y z = 0 → f z = 0) :
    ∫ z in Ioi 0, f z = ∫ z in window a, f z := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    measurableSet_Ioi (fun _ hz => r.positive hz) ?_
  exact fun z hz => off z (not_ne_iff.mp (fun n =>
    hz.2 (Ioo_subset_Icc_self (r.contains z n))))

lemma Strong.mass (H : s.Strong h) (r : s.Range a y) (j : ℤ) :
    Collect a ((density s h j).base y) (s.M j y) := by
  constructor
  · exact ContinuousOn.integrableOn_compact isCompact_Icc fun z hz =>
      (H.carry_density r.mem (r.positive hz) j).base.right.continuousAt.continuousWithinAt
  · rw [M, Radial.moment, ← integral_const_mul, ← integral_complex_ofReal, reduce r]
    · refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
      simp only [density, couple, radius, photons, factorZ, Pi.mul_apply,
        zpow_sub₀ (r.positive hz).ne', zpow_one]
      push_cast
      ring
    · intro z h; simp [h]

lemma Strong.fluctuation (H : s.Strong h) (r : s.Range a y) (j : ℤ) :
    Collect a ((density s h j).wave y) (s.delta h j y) := by
  have self : Collect a ((density s h j).wave y) (∫ z in window a, (density s h j).wave y z) :=
    ⟨ContinuousOn.integrableOn_compact isCompact_Icc (fun z hz =>
      (H.carry_density r.mem (r.positive hz) j).wave.right.continuousAt.continuousWithinAt), rfl⟩
  refine ⟨self.ok, ?_⟩
  rw [delta, eq_sub_iff_add_eq, Column.moment, ← integral_const_mul, reduce r]
  · symm
    refine (self.add ((H.mass r j).scale _)).integral_eq fun z hz => ?_
    simp only [density, couple, radius, photons, factorZ, Pi.mul_apply, Pi.add_apply,
      zpow_sub₀ (r.positive hz).ne', zpow_one]
    push_cast
    ring
  · intro z h; simp [h]

lemma Collect.ftc (f : ℝ → ℂ) (g : ∀ z ∈ window a, ContDiffAt ℝ 1 f z)
    (le : a ≤ 10000) (left : f a = 0) (right : f 10000 = 0) :
    Collect a (deriv f) 0 := by
  have cont : ContinuousOn (deriv f) (window a) :=
    fun z hz => ((g z hz).derivWithin (show 0+1 ≤ 1 by simp)).continuousAt.continuousWithinAt
  refine ⟨cont.integrableOn_compact isCompact_Icc, ?_⟩
  rw [window, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f), right, left, sub_self]
  · rw [uIcc_of_le le]
    exact fun z hz => ((g z hz).differentiableAt one_ne_zero).hasDerivAt
  · exact cont.intervalIntegrable_of_Icc le

def flux (s : Setup) (h : Column) (j : ℤ) (y : ℝ) : ℂ :=
  h.v y * s.M j y + s.r.q y * s.delta h j y + (1/2) * s.delta h (j+2) y

lemma Strong.flux (H : s.Strong h) (r : s.Range a y) (j : ℤ) :
    s.flux h j y = ∫ z in window a, Y s h (density s h j) y z := by
  symm
  refine ((((H.mass r j).scale _).add ((H.fluctuation r j).scale _)).add
    ((H.fluctuation r (j+2)).scale _)).integral_eq fun z hz => ?_
  beta_reduce
  rw [(density_next s h j y (r.positive hz)).2, Y, speed]
  ring

lemma Strong.flux_deriv (H : s.Strong h) (hy : y ∈ s.good) (j : ℤ) :
    HasDerivAt (s.flux h j)
      ((s.lam+s.rate j y) * s.delta h j y - s.r.l y * s.delta h (j+2) y
        + s.drate h j y * s.M j y - h.d y * s.M (j+2) y) y := by
  obtain ⟨a, r⟩ := window_near hy
  have R := r.self_of_nhds
  let F := density s h j
  have joint z (hz : z ∈ window a) : Joint (Y s h F) y z :=
    (H.carry_density hy (R.positive hz) j).Y_joint H.toSolution hy.1
  refine ((hasDerivAt_setIntegral_compact (μ := volume) (f := Y s h F)
    isCompact_Icc joint).congr_deriv ?_).congr_of_eventuallyEq
    (r.mono fun _ ht => H.flux ht j)
  have off z (hz : z ∉ Ioo a 10000) : Z s h F y z = 0 := by
    obtain ⟨b, w⟩ := density_zero h j (not_ne_iff.mp (mt (R.contains z) hz))
    simp [Z, F, b, w]
  have cancel : Collect a (dz (Z s h F) y) 0 :=
    Collect.ftc _ (fun z hz => (H.carry_density hy (R.positive hz) j).Z_right)
      R.lt.le (off _ (by simp)) (off _ (by simp))
  refine Eq.trans ?_ (sub_zero _)
  change ∫ z in window a, dy (Y s h F) y z = _
  refine ((((((H.fluctuation R j).scale _).sub ((H.fluctuation R (j+2)).scale _)).add
    ((H.mass R j).scale _)).sub ((H.mass R (j+2)).scale _)).sub cancel).integral_eq fun z hz => ?_
  beta_reduce
  obtain ⟨b, w⟩ := density_next s h j y (R.positive hz)
  rw [b, w, eq_sub_iff_add_eq]
  exact ((H.carry_density hy (R.positive hz) j).div H.toSolution hy).trans (by ring)

/-! ## Defects and their propagation -/

variable (s h)

def e (y : ℝ) : ℂ := s.potential h y - h.p y

def f (y : ℝ) : ℂ :=
  (-s.lam-s.r.k y)*h.d y
    + 2*(s.r.q y : ℂ)*s.r.l y*h.d y
    + h.v y*s.r.l y*s.r.l y
    - h.w y*s.r.l y
    - h.A s.r y
    - s.flux h (-2) y

def g (y : ℝ) : ℂ :=
  (-s.lam+s.r.k y+2*(s.r.P y : ℂ))*h.p y
    + h.w y*s.r.P y
    - s.r.q y*h.A s.r y
    + h.v y*(1/2-2*(s.r.l y : ℂ)*s.r.P y)
    - (1/2)*s.flux h 0 y

lemma flux_left (y) :
    s.flux h (-2) y =
      h.v y * s.r.D y + s.r.q y * h.D s.r y + (1/2)*h.C s.r y := rfl

lemma flux_right (y) :
    s.flux h 0 y =
      h.v y * s.r.C y + s.r.q y * h.C s.r y + (1/2)*h.U s.r y := rfl

/-- Three balance defects. Vanishing off-horizon is equivalent (under
the radial equations) to `Column.Balances`. -/
def faults (y : ℝ) := (s.e h y, s.f h y, s.g h y)

lemma baseF (hy : y ∈ s.I) :
    s.r.q y*((s.r.l y : ℂ)^2-s.r.D y) - (s.r.k y : ℂ)*s.r.l y +
      (1-2*(s.r.A y : ℂ)-s.r.C y)/2 = 0 := by
  have h := (s.frozen hy).dP.unique ((hasDerivAt_const y (1 : ℝ)).sub
    ((s.frozen hy).dq.mul (s.dl hy)))
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  linear_combination hc

namespace Solution

variable {s h} (H : s.Solution h)
include H

lemma faults_cont (hy : y ∈ s.I) : ContinuousAt (s.faults h) y := by
  have u := (H.low _ hy).u
  have v := (H.low _ hy).v.continuousAt
  have w := (H.low _ hy).w.continuousAt
  have d := (H.low _ hy).d
  have p := (H.low _ hy).p
  have q := (s.frozen hy).dq.continuousAt.ofReal
  have k := (s.frozen hy).dk.continuousAt.ofReal
  have l := (s.dl hy).continuousAt.ofReal
  have P := (s.frozen hy).dP.continuousAt.ofReal
  have A : ContinuousAt (h.A s.r) y :=
    ((continuousAt_const.mul d).mul P).add ((continuousAt_const.mul l).mul p)
  have L : ContinuousAt (s.flux h (-2)) y :=
    ((v.mul (s.D_cont hy).ofReal).add (H.qD hy)).add (continuousAt_const.mul (H.deltaC hy))
  have R : ContinuousAt (s.flux h 0) y :=
    ((v.mul (s.C_cont hy).ofReal).add (q.mul (H.deltaC hy))).add
      (continuousAt_const.mul (H.deltaU hy))
  have ed : ContinuousAt (s.e h) y :=
    ((continuousAt_const.mul u).sub ((q.mul d).add (v.mul l))).sub p
  have fd : ContinuousAt (s.f h) y :=
    ((((((continuousAt_const.sub k).mul d).add (((continuousAt_const.mul q).mul l).mul d)).add
      ((v.mul l).mul l)).sub (w.mul l)).sub A).sub L
  have gd : ContinuousAt (s.g h) y :=
    ((((((continuousAt_const.add k).add (continuousAt_const.mul P)).mul p).add (w.mul P)).sub
      (q.mul A)).add (v.mul (continuousAt_const.sub ((continuousAt_const.mul l).mul P)))).sub
      (continuousAt_const.mul R)
  exact ed.prodMk (fd.prodMk gd)

lemma faults_zero (hy : y ∈ s.good) : s.faults h y = 0 ↔ h.Balances s.r s.lam y := by
  have ef : s.f h y =
      (-s.lam*h.d y + s.r.q y * deriv h.d y + h.v y * deriv s.r.l y)
      - (h.w y * s.r.l y + s.r.k y * h.d y - h.B s.r y) := by
    rw [f, flux_left, (H.rows _ hy.1 hy.2).dd.deriv, (s.dl hy.1).deriv, Column.B]
    push_cast
    ring
  have eg : s.g h y =
      (-s.lam*h.p y + s.r.q y * h.B s.r y + h.v y * deriv s.r.P y)
      - (-h.w y * s.r.P y - s.r.k y * h.p y - 2*(s.r.P y : ℂ) * h.p y + h.U s.r y / 4) := by
    rw [g, flux_right, (s.frozen hy.1).dP.deriv, Radial.A, Column.B]
    push_cast
    ring
  rw [faults, Prod.mk_eq_zero, Prod.mk_eq_zero, ef, eg, sub_eq_zero, sub_eq_zero, e, potential]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨by linear_combination -a, b, c⟩
  · intro h
    exact ⟨by linear_combination -h.rEq, h.lEq, h.PEq⟩

lemma deriv_e (hy : y ∈ s.good) : HasDerivAt (s.e h) (-s.f h y) y := by
  have r := H.rows _ hy.1 hy.2
  refine (((r.du.const_mul _).sub (((s.frozen hy.1).dq.ofReal_comp.mul r.dd).add
    (r.dv.mul (s.dl hy.1).ofReal_comp))).sub r.dp).congr_deriv ?_
  rw [f, flux_left, Column.B]
  push_cast
  ring

lemma deriv_A (hy : y ∈ s.good) :
    HasDerivAt (h.A s.r)
      (2*(2*(s.r.l y : ℂ)*h.d y - h.D s.r y)*s.r.P y
        + 2*h.d y*((1-2*(s.r.A y : ℂ)-s.r.C y)/2)
        + (2*((s.r.l y : ℂ)^2-s.r.D y)*h.p y + 2*(s.r.l y : ℂ)*h.B s.r y)) y := by
  have r := H.rows _ hy.1 hy.2
  refine (((r.dd.const_mul 2).mul (s.frozen hy.1).dP.ofReal_comp).add
    (((s.dl hy.1).ofReal_comp.const_mul 2).mul r.dp)).congr_deriv ?_
  push_cast
  rfl

end Solution

namespace Strong

variable {s h} (H : s.Strong h)
include H

lemma left_deriv (hy : y ∈ s.good) :
    HasDerivAt (s.flux h (-2))
      ((s.lam+(2*(s.r.P y : ℂ) + s.r.k y)) * h.D s.r y - s.r.l y * h.C s.r y +
        (2*s.potential h y + h.w y) * s.r.D y - h.d y * s.r.C y) y := by
  refine (H.flux_deriv hy (-2)).congr_deriv ?_
  norm_num [rate, drate]
  rfl

lemma right_deriv (hy : y ∈ s.good) :
    HasDerivAt (s.flux h 0)
      ((s.lam+(2*(s.r.P y : ℂ) - s.r.k y)) * h.C s.r y - s.r.l y * h.U s.r y +
        (2*s.potential h y - h.w y) * s.r.C y - h.d y * s.r.U y) y := by
  refine (H.flux_deriv hy 0).congr_deriv ?_
  norm_num [rate, drate]
  rfl

lemma deriv_f (hy : y ∈ s.good) :
    HasDerivAt (s.f h) (2*(s.r.l y : ℂ)*s.f h y - 2*(s.r.D y : ℂ)*s.e h y) y := by
  have r := H.rows _ hy.1 hy.2
  have q := (s.frozen hy.1).dq.ofReal_comp
  have k := (s.frozen hy.1).dk.ofReal_comp
  have l := (s.dl hy.1).ofReal_comp
  refine (((((((k.const_sub (-s.lam)).fun_mul r.dd).add
    (((q.const_mul 2).fun_mul l).fun_mul r.dd)).add ((r.dv.fun_mul l).fun_mul l)).sub
    (r.dw.fun_mul l)).sub (H.deriv_A hy)).sub (H.left_deriv hy)).congr_deriv ?_
  have base := s.baseF hy.1
  rw [f, e, flux_left, Column.B, Column.A]
  unfold Radial.A at base ⊢
  push_cast at base ⊢
  linear_combination 2*h.d y * base

lemma deriv_g (hy : y ∈ s.good) :
    HasDerivAt (s.g h)
      (-2*(s.r.l y : ℂ)*s.g h y - 2*(s.r.P y : ℂ)*s.f h y - s.r.C y*s.e h y) y := by
  have r := H.rows _ hy.1 hy.2
  have q := (s.frozen hy.1).dq.ofReal_comp
  have k := (s.frozen hy.1).dk.ofReal_comp
  have l := (s.dl hy.1).ofReal_comp
  have p := (s.frozen hy.1).dP.ofReal_comp
  refine (((((((k.const_add (-s.lam)).fun_add (p.const_mul 2)).mul r.dp).add
    (r.dw.mul p)).sub (q.mul (H.deriv_A hy))).add
    (r.dv.mul (((l.const_mul 2).fun_mul p).const_sub (1/2)))).sub
    ((H.right_deriv hy).const_mul (1/2))).congr_deriv ?_
  have base := s.baseF hy.1
  have constraint := congrArg Complex.ofReal (s.frozen hy.1).constraint
  rw [g, f, e, flux_right, flux_left, Column.B, Column.A]
  unfold Radial.A at base constraint ⊢
  push_cast at base constraint ⊢
  linear_combination -2*h.p y * base - 2*h.d y * constraint

lemma pass (ma : a ∈ s.I) (my : y ∈ s.I) (cut : a = s.c ∨ y = s.c)
    (z : s.faults h a = 0) : s.faults h y = 0 := by
  have sub := s.uIcc ma my
  let F (t : ℝ) (x : ℂ × ℂ × ℂ) :=
    (-x.2.1, 2*(s.r.l t : ℂ)*x.2.1 - 2*(s.r.D t : ℂ)*x.1,
     -2*(s.r.l t : ℂ)*x.2.2 - 2*(s.r.P t : ℂ)*x.2.1 - s.r.C t*x.1)
  obtain ⟨L, p, b⟩ : ∃ L, 0 ≤ L ∧ ∀ t ∈ [[a, y]], ∀ x, ‖F t x‖ ≤ L*‖x‖ := by
    apply homogeneous isCompact_uIcc
    · intro t ht x
      have i := sub ht
      have l := (s.dl i).continuousAt
      have p := (s.frozen i).dP.continuousAt
      have d := s.D_cont i
      have c := s.C_cont i
      unfold Function.uncurry
      dsimp [F]
      fun_prop
    · rintro t ⟨e, f, g⟩ r
      simp [F, Complex.real_smul]
      constructor <;> ring
  refine volterra (fun t ht => (H.faults_cont (sub ht)).continuousWithinAt) z p ?_
  intro t ht M m
  have i := interior_subset ht
  have g : t ∈ s.good := by
    refine ⟨sub i, ?_⟩
    rintro rfl
    change s.c ∈ interior (Icc (min a y) (max a y)) at ht
    rw [interior_Icc] at ht
    change s.c ∈ uIoo a y at ht
    rcases cut with rfl | rfl <;> simp at ht
  exact ⟨F t (s.faults h t), (H.deriv_e g).prodMk ((H.deriv_f g).prodMk (H.deriv_g g)),
    (b t i _).trans (by gcongr; exact m _ right_mem_uIcc)⟩

lemma zero (hy : y ∈ s.I) : s.faults h y = 0 :=
  H.pass s.c_mem hy (.inl rfl)
    (H.pass s.m_mem s.c_mem (.inr rfl) ((H.faults_zero ⟨s.m_mem, s.c_lt_m.ne'⟩).mpr H.seam))

lemma balances (hy : y ∈ s.good) : h.Balances s.r s.lam y :=
  (H.faults_zero hy).mp (H.zero hy.1)

end Strong

/-! ## Pure gauge in the core -/

lemma flat : s.r.CoreAt (-4) := s.valid.core _ _ (by norm_num)

lemma flux_flat (j : ℤ) : s.flux h j (-4) = 0 := by
  simp [flux, M, delta, Column.moment, Radial.moment, s.flat.f]

lemma frequency : 1+s.lam ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith [s.right]

namespace Strong

variable {s h} (H : s.Strong h)
include H

lemma core_data (a b : ℂ) (u : h.u (-4) = -a+b/4) (v : h.v (-4) = (s.lam+3)*b + 8*s.lam*a) :
    h.d (-4) = b/16 + s.lam*a/4 ∧
    -h.w (-4) = -b + (s.lam-3)*s.lam*a ∧
    h.p (-4) = -8*h.d (-4) := by
  have z := H.zero s.core_mem
  norm_num [faults, e, f, g, potential, Column.A, Radial.P, s.flat.q, s.flat.k, s.flat.l,
    flux_flat, u, v] at z
  obtain ⟨E, F, G⟩ := z
  have p : h.p (-4) = -8*h.d (-4) := by
    apply mul_left_cancel₀ s.frequency
    linear_combination -G - 8*F
  have d : h.d (-4) = b/16 + s.lam*a/4 := by
    linear_combination E/12 + p/12
  refine ⟨d, ?_, p⟩
  rw [p, d] at F
  linear_combination 4*F

lemma core : h.Core s.lam := by
  let b := (h.v (-4) + 8*s.lam*h.u (-4))/(3*(1+s.lam))
  let a := b/4 - h.u (-4)
  have u : h.u (-4) = -a+b/4 := by dsimp [a]; ring
  have v : h.v (-4) = (s.lam+3)*b + 8*s.lam*a := by
    dsimp [a, b]
    field_simp [s.frequency]
    ring
  obtain ⟨d, w, -⟩ := H.core_data a b u v
  exact ⟨a, b, u, v, d, w⟩

lemma core_zero (u : h.u (-4) = 0) (v : h.v (-4) = 0) : h.Vanish (-4) := by
  have t := H.core_data 0 0 (by simp [u]) (by simp [v])
  simp at t
  exact ⟨u, v, t.2.1, t.1, by simp [t.2.2, t.1]⟩

end Strong
end Setup

/-! ## Fredholm arguments -/

namespace Fredholm

open ContinuousLinearMap Metric Module

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

lemma lift (N : Submodule ℂ X) (x : X ⧸ N) (h : ‖x‖ ≤ 1) :
    ∃ y ∈ closedBall (0:X) 2, N.mkQL y = x := by
  obtain ⟨y, q, n⟩ := QuotientAddGroup.exists_norm_mk_lt
    (S := N.toAddSubgroup) x zero_lt_one
  exact ⟨y, mem_closedBall_zero_iff.mpr (n.le.trans
    ((add_le_add_left h 1).trans (by norm_num))), q⟩

variable [CompleteSpace X]

lemma closed_range (T K : X →L[ℂ] X) (tx : ∀ x, T x = x - K x)
    (k : IsCompactOperator K) :
    IsClosed (range T) := by
  let N := T.ker
  have : IsClosed (N : Set X) := T.isClosed_ker
  let U := N.liftQL T le_rfl
  let Q := N.mkQL
  suffices ∃ C, AntilipschitzWith C U by
    obtain ⟨C, c⟩ := this
    have sur : Function.Surjective Q := N.mkQ_surjective
    simpa only [← show U ∘ Q = T by rfl, sur.range_comp]
      using c.isClosed_range U.uniformContinuous
  obtain ⟨S, s, sub⟩ := k.image_closedBall_subset_compact 2
  let cost x := ‖T x‖ + |1-‖Q x‖|
  obtain ⟨p, _, min⟩ := s.exists_isMinOn ⟨_, sub ⟨0, by simp, rfl⟩⟩
    (show Continuous cost by unfold cost; fun_prop).continuousOn
  have pos : 0 < cost p := by
    by_cases h : T p = 0
    · have q : Q p = 0 := (Submodule.Quotient.mk_eq_zero N).mpr h
      simp [cost, h, q]
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (abs_nonneg _)
  have unit (z) (h : ‖z‖ = 1) : cost p ≤ (‖K‖ + 1) * ‖U z‖ := by
    obtain ⟨x, b, rfl⟩ := lift N z h.le
    have d : |1-‖Q (K x)‖| ≤ ‖T x‖ := by
      change ‖Q x‖ = 1 at h
      rw [← h, tx]
      exact (abs_norm_sub_norm_le _ _).trans
        (by rw [← map_sub]; exact Submodule.Quotient.norm_mk_le _ _)
    refine (min (sub ⟨x, b, rfl⟩)).trans ?_
    have commute : T (K x) = K (T x) := by rw [tx, tx, map_sub]
    change ‖T (K x)‖ + |1-‖Q (K x)‖| ≤ _
    rw [commute, add_mul, one_mul]
    exact add_le_add (K.le_opNorm _) d
  refine ⟨⟨(‖K‖ + 1)/(cost p), by positivity⟩, U.antilipschitz_of_bound ?_⟩
  intro z
  by_cases h : z = 0
  · simp [h]
  have hz := norm_pos_iff.mpr h
  have a := unit (((‖z‖:ℂ)⁻¹) • z) (by simp [norm_smul, h])
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm] at a
  change ‖z‖ ≤ (‖K‖+1) / cost p * _
  field_simp at a ⊢
  linarith only [a]

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- A dense linear subspace of controls suffices: the pure residual
range is closed of finite codimension. -/
lemma restrict (A : X × B →L[ℂ] X) (K : X →L[ℂ] X) (k : IsCompactOperator K)
    (tx : ∀ x, A (x, 0) = x - K x)
    (D : Submodule ℂ B) (d : Dense (D : Set B)) (x : X) (b : B) :
    ∃ u ∈ D, ∃ z, A (z, u) = A (x, b) := by
  let T := A.comp (inl ℂ _ _)
  let N := T.range
  have : IsClosed (N : Set X) := closed_range T K tx k
  let Q := N.mkQL
  have pure z : Q (A (z, 0)) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr ⟨z, rfl⟩
  have : FiniteDimensional ℂ (X ⧸ N) := by
    obtain ⟨S, s, sub⟩ := k.image_closedBall_subset_compact 2
    apply FiniteDimensional.of_isCompact_closedBall ℂ zero_lt_one (c := 0)
    refine (s.image Q.continuous).of_isClosed_subset isClosed_closedBall ?_
    intro y hy
    obtain ⟨z, m, rfl⟩ := lift N y (mem_closedBall_zero_iff.mp hy)
    have p := pure z
    rw [tx, map_sub, sub_eq_zero] at p
    exact ⟨_, sub ⟨z, m, rfl⟩, p.symm⟩
  let G := (Q.comp A).comp (inr ℂ _ _)
  let S := D.map G.toLinearMap
  have c := S.closed_of_finiteDimensional.preimage G.continuous
  have mem : G b ∈ S := c.closure_subset (closure_mono (show (D : Set B) ⊆ G ⁻¹' S from
    fun u m => ⟨u, m, rfl⟩) (d b))
  obtain ⟨u, m, h⟩ := mem
  have delta : Q (A (0, b-u)) = 0 := by
    change G (b-u) = _
    rw [map_sub, sub_eq_zero]
    exact h.symm
  obtain ⟨z, e⟩ := (Submodule.Quotient.mk_eq_zero N).mp delta
  refine ⟨u, m, x+z, ?_⟩
  change A (z, 0) = _ at e
  rw [show (x+z, u) = (x, u) + (z, (0:B)) by simp, map_add, e, ← map_add]
  simp

lemma alternative (K : X →L[ℂ] X) (k : IsCompactOperator K)
    (zero : ∀ x, K x = x → x = 0) (y : X) : ∃ x, x - K x = y := by
  rcases k.hasEigenvalue_or_mem_resolventSet one_ne_zero with bad | good
  · obtain ⟨x, t⟩ := bad.exists_hasEigenvector
    rw [End.hasEigenvector_iff, End.mem_genEigenspace_one, one_smul] at t
    exact (t.2 (zero x t.1)).elim
  · rw [spectrum.mem_resolventSet_iff, map_one, isUnit_iff_bijective] at good
    exact good.2 y

/-- Enough that the augmented problem have trivial kernel. -/
lemma augment [CompleteSpace B] (U : X × B →L[ℂ] X) (P : X × B →L[ℂ] B)
    (k : IsCompactOperator (fun x => U (x, 0))) (p : IsCompactOperator P)
    (zero : ∀ x b, U (x, b) = x → P (x, b) = b → x = 0 ∧ b = 0)
    (D : Submodule ℂ B) (d : Dense (D : Set B)) (y : X) :
    ∃ b ∈ D, ∃ x, x - U (x, b) = y := by
  let F := (((inl ℂ X B).comp (U.comp (inl ℂ _ _))).comp (fst ℂ X B))
    + (((U.comp (inr ℂ _ _)).prod (.id ℂ B)).comp P)
  have kF : IsCompactOperator F :=
    ((k.clm_comp (inl ℂ X B)).comp_clm (fst ℂ X B)).add
      (p.clm_comp ((U.comp (inr ℂ _ _)).prod (.id ℂ B)))
  have act (x) (b) : F (x, b) = (U (x, P (x, b)), P (x, b)) := by
    change (U (x, 0), (0:B)) + (U (0, P (x, b)), P (x, b)) = _
    rw [Prod.mk_add_mk, ← map_add]
    simp
  have inj z (h : F z = z) : z = 0 := by
    rcases z with ⟨x, b⟩
    rw [act, Prod.mk.injEq] at h
    exact Prod.mk_eq_zero.mpr (zero x b (by simpa only [h.2] using h.1) h.2)
  obtain ⟨⟨x, b⟩, sol⟩ := alternative F kF inj (y, 0)
  rw [act, Prod.mk_sub_mk, Prod.mk.injEq] at sol
  rw [← sol.1]
  exact restrict (fst ℂ X B - U) (U.comp (inl ℂ _ _)) k (fun _ => rfl) D d x (P (x, b))

end Fredholm

/-! ## The mode test -/

namespace Setup

variable {s : Setup} {h : Column}

lemma Solution.end_empty (H : s.Solution h) (I : Set ℝ) [(𝓝[I] s.c).NeBot]
    (hz : ∀ y ∈ s.I, y ∈ I → Empty h y) : Empty h s.c := by
  have ev : ∀ᶠ y in 𝓝[I] s.c, Empty h y := by
    filter_upwards [(s.near s.c_mem).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] using hz
  refine ⟨state_zero.mp (tendsto_nhds_unique_of_eventuallyEq
    (H.cont s.c_mem).continuousWithinAt tendsto_const_nhds
    (ev.mono fun y t => state_zero.mpr t.1)), fun z p => ?_⟩
  have g : ContinuousAt (fun y => h.g y z) s.c :=
    ((H.low _ s.c_mem).g z p).tendsto.comp (continuousAt_id.prodMk_nhds continuousAt_const)
  exact tendsto_nhds_unique_of_eventuallyEq g.continuousWithinAt
    tendsto_const_nhds (ev.mono fun y t => t.2 z p)

lemma Solution.zeroAt (H : s.Solution h) (hz : Empty h s.c) : h.ZeroAt s.c := by
  have c := H.low _ s.c_mem
  obtain ⟨⟨u, v, w, d, p⟩, g⟩ := hz
  constructor
  · rw [← u]; exact c.u.continuousWithinAt
  · rw [← v]; exact c.v.continuousAt.continuousWithinAt
  · rw [← w]; exact c.w.continuousAt.continuousWithinAt
  · rw [← d]; exact c.d.continuousWithinAt
  · rw [← p]; exact c.p.continuousWithinAt
  · intro z hz
    rw [← g z hz]
    apply (c.g z hz).tendsto.mono_left
    rw [nhds_prod_eq]
    exact prod_mono nhdsWithin_le_nhds le_rfl

lemma primary (s : Setup) {y} (m : y ∈ Ico (-4) s.c) : y ∈ s.good :=
  ⟨s.base ⟨m.1, (m.2.trans s.c_lt_m).le⟩, m.2.ne⟩

lemma Strong.kernel (H : s.Strong h) (hz : Empty h s.c) :
    h.Kernel s.r s.lam s.c (s.p.ehi s.i) where
  along _ m := H.along (s.primary m)
  balances _ m := H.balances (s.primary m)
  regular _ m := H.regular (s.primary m)
  core := H.core
  horizon := H.zeroAt hz
  band y m _ p nz := by
    rcases H.active (s.primary m).1 p nz with b | b
    · exact b
    · have e := pos (H.left_packet (s.primary m).1 m.2 p nz)
      linarith [(s.tighter _ b).1]

/-- The pure problem: with no seam data, the solution is empty on the bridge.
This qualifies it for the kernel test on the primary. -/
lemma Solution.unique (H : s.Solution h)
    (test : KernelTest s.r s.c (s.p.ehi s.i) s.lam)
    (seam : Empty h s.m) : ∀ y ∈ s.I, h.Vanish y := by
  have right y m l := H.bridge_unique s.m_mem (b := y) m s.c_lt_m l seam
  have horizon := H.end_empty (Ioi s.c) right
  have strong : s.Strong h := by
    refine H.upgrade ?_ s.m_mem s.c_lt_m ?_
    · intro e he
      refine contDiffAt_const (c := (0:ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [packet_near he] with t ht
      rw [traceGas, s.flank_c]
      exact horizon.2 _ (tip ht).1
    · intro e _
      exact seam.2 _ (s.bridge_ray e s.m_mem s.c_lt_m).pos
  have van := test _ (strong.kernel horizon)
  intro y hy
  rcases lt_trichotomy s.c y with l | e | l
  · exact (right y hy l).1
  · exact e ▸ horizon.1
  rcases le_or_gt y (-4) with b | b
  · obtain ⟨u, v⟩ := van (-4) ⟨le_rfl, s.core_lt⟩
    exact (H.vacuum hy b (strong.core_zero u v)).1
  obtain ⟨u, v⟩ := van y ⟨b.le, l⟩
  have near := (eventually_mem_set.mpr (Ioo_mem_nhds b l)).mono
    (fun t m => van t (Ioo_subset_Ico_self m))
  have r := H.rows _ hy l.ne
  have d := r.du.unique ((hasDerivAt_const y (0:ℂ)).congr_of_eventuallyEq
    (near.mono fun _ m => m.1))
  have w := r.dv.unique ((hasDerivAt_const y (0:ℂ)).congr_of_eventuallyEq
    (near.mono fun _ m => m.2))
  refine ⟨u, v, neg_eq_zero.mp w, d, ?_⟩
  simpa [u, v, d] using (strong.balances ⟨hy, l.ne⟩).rEq.symm

/-! ### Pure rig -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

lemma pure_surj [CompleteSpace X] (R : Rig s X)
    (test : KernelTest s.r s.c (s.p.ehi s.i) s.lam) (y : X) :
    ∃ x, x - R.update (x, 0) = y := by
  refine Fredholm.alternative (R.update.comp (.inl ℂ _ _)) R.compact ?_ y
  intro x fixed
  obtain ⟨h, q⟩ := R.response x 0 fixed
  have H : s.Solution h := ⟨q.weak⟩
  have v := q.pure rfl
  refine (q.detect (H.unique test ⟨v, ?_⟩)).1
  intro z hz
  rw [q.injected z hz, v.2.1]
  simp

/-! ### Augmented rig -/

open scoped BoundedContinuousFunction in
lemma slots_complete (s : Setup) : CompleteSpace ↥(slots s.r s.m) := by
  refine IsClosed.completeSpace_coe (hs := ?_)
  change IsClosed {b : ℝ →ᵇ ℂ | ∀ z, s.r.f s.m z = 0 → b z = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const

open ContinuousLinearMap

def coreRead (s : Setup) : s.Readings →L[ℂ] ℂ × ℂ :=
  let y : Icc (-4) s.m := ⟨-4, le_rfl, s.core_m.le⟩
  (snd ℂ _ _).prod ((fst ℂ _ _).comp ((ContinuousMap.evalCLM ℂ y).comp (fst ℂ _ _)))

lemma controlled [CompleteSpace X] (R : Rig s X) (D : Submodule ℂ s.Controls)
    (dense : Dense (D : Set s.Controls)) (y : X) :
    ∃ u ∈ D, ∃ x, x - R.update (x, u) = y := by
  obtain ⟨a, m, boundary⟩ := s.boundary
  obtain ⟨L, profile⟩ := pay_clm m
  let finite : X × s.Controls →L[ℂ] ℂ × ℂ := (fst ℂ _ _).comp (snd ℂ _ _)
  have small : IsCompactOperator finite := by
    refine ⟨_, isCompact_closedBall 0 1, finite.continuous.continuousAt ?_⟩
    rw [map_zero]
    exact Metric.closedBall_mem_nhds _ zero_lt_one
  let P := ((inl ℂ _ _).comp finite) + (s.coreRead.prod L).comp R.readout
  have compact : IsCompactOperator P :=
    (small.clm_comp (inl ℂ _ _)).add (R.compact_readout.clm_comp (s.coreRead.prod L))
  have := s.slots_complete
  refine Fredholm.augment _ _ R.compact compact ?_ D dense y
  intro x u fixed aug
  let r := R.readout (x, u)
  change (u.1, 0) + (s.coreRead r, L r) = u at aug
  rw [Prod.mk_add_mk, zero_add] at aug
  have core : s.coreRead r = 0 :=
    add_left_cancel (a := u.1) ((congrArg Prod.fst aug).trans (add_zero _).symm)
  have slot : u.2 = L r := congrArg Prod.snd aug.symm
  obtain ⟨h, q⟩ := R.response x u fixed
  have H : s.Solution h := ⟨q.weak⟩
  obtain ⟨turn, cut⟩ := q.driven m fun z => by rw [slot]; exact profile _ _
  have start : h.Vanish (-4) := by
    have ma := s.base ⟨(s.core_lt.trans m.1).le, m.2⟩
    let p : Icc (-4) s.m := ⟨-4, le_rfl, s.core_m.le⟩
    change ((R.readout (x, u)).2, ((R.readout (x, u)).1 p).1) = 0 at core
    rw [q.center, q.interval, Prod.mk_eq_zero] at core
    exact (H.upgrade (H.tipSmooth turn) ma m.1 cut).core_zero core.1 core.2
  have left y m l := H.flank_unique (b := y) m l start turn
  have middle := H.end_empty (Iio s.c) left
  have all y (m : y ∈ s.I) : h.Vanish y := by
    rcases lt_trichotomy y s.c with l | e | l
    · exact (left y m l).1
    · rw [e]; exact middle.1
    · exact (boundary h H middle cut y m l).1
  have rz : R.readout (x, u) = 0 := by
    apply Prod.ext
    · apply ContinuousMap.ext
      intro y
      obtain ⟨-, v, w, -⟩ := all y (s.base y.2)
      rw [q.interval, v, w]
      rfl
    · exact q.center.trans start.1
  obtain ⟨x0, u0⟩ := q.detect all
  exact ⟨x0, Prod.ext u0 (slot.trans (by rw [show r = 0 from rz, map_zero]; rfl))⟩

end Setup

theorem testing : Testing :=
  ⟨fun R => ⟨Setup.pure_surj R, Setup.controlled R⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Seam.Mode.testing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Mode
