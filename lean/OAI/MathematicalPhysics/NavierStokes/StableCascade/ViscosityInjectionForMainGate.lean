module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Booth
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ShellMeasurement.ViscositySensorReadings
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Entrance
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import Mathlib.Analysis.Complex.Liouville


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ShellMeasurement

open Analysis.AsymptoticField MemoryGeometry _root_.MeasureTheory Filter Set Metric
open scoped FastCol FastVector
open LocalizedVorticity.SDK
open LocalizedVorticity.Glass (tips)

/-! ## Finite-room test -/

abbrev Chart := ℂ → ℂ → ℂ → ℝ → ℂ

/-- Variation of the viscosity multiplier. -/
def ζ (E : ℝ) (z : ℂ) : ℂ := (E ^ (-4.5 : ℝ)) • z

/-- SDK holomorphic test; a map from the open unit disk to itself. -/
def SelfTest (s : ℂ → ℂ) : Prop :=
  Test .hol s ∧ MapsTo s disk disk

/-- Requirements on the Glass readout `f`. Parameters in order:
* seed signal, parameterized as 1 + s here
* viscosity change
* environmental velocity

We insist on the sharp signal readings only at zero environmental velocity.
-/
structure Tuned (E : ℝ) (f : Chart) : Prop where
  bound (s) (hs : s ∈ disk) (z) (hz : z ∈ disk) (w) (hw : w ∈ disk) (j) :
    ∀ t ∈ tips j, ‖f s z w t‖ ≤ E ^ (0.2 : ℝ)
  first (s) (hs : s ∈ disk) :
    ∀ t ∈ tips 0, ‖f s 0 0 t - (1 + s)‖ ≤ 0.01
  signal (s) (hs : s ∈ disk) (z) (hz : z ∈ disk) :
    ∀ t ∈ tips 0, ∀ u ∈
      tips 1, ∀ v ∈ tips 2,
      ‖(E : ℂ) ^ 12 / 6 * (f s z 0 v - f s z 0 u) -
        (1 + ζ E z) * f s z 0 t‖ ≤ E ^ (-7 : ℝ)
  hol {s z w} : SelfTest s → SelfTest z → SelfTest w → ∀ j, ∀ t ∈ tips j,
    Test .hol (fun b => f (s b) (z b) (w b) t)

abbrev hears (x : Root) (g : ℝ) (f : ℝ → ℂ) (a : Paper x) : Prop :=
  ∀ j, ∀ t ∈ tips j, f t = (g : ℂ) * sample x (a t)

/-! ## Cauchy estimate on detector tests -/

namespace Secant

abbrev InCore (x : ℂ) := ‖x‖ ≤ 0.49

lemma zero : InCore 0 := by norm_num [InCore]

lemma InCore.inDisk {x} (h : InCore x) : x ∈ disk :=
  mem_ball_zero_iff.mpr (lt_of_le_of_lt h (by norm_num))

lemma InCore.const {x} (h : InCore x) : SelfTest (fun _ => x) :=
  ⟨differentiableOn_const _, fun _ _ => h.inDisk⟩

lemma selfId : SelfTest (fun x => x) :=
  ⟨differentiableOn_id, mapsTo_id _⟩

lemma cauchy {x y C} {f} (hd : Test .hol f) (hb : ∀ z ∈ disk, ‖f z‖ ≤ C)
    (hy : InCore y) (hx : InCore x) :
    ‖f y - f x‖ ≤ (C / (1 / 2)) * ‖y - x‖ := by
  change DifferentiableOn ℂ f disk at hd
  refine Convex.norm_image_sub_le_of_norm_deriv_le (f := f)
    ?_ ?_ (convex_closedBall (0 : ℂ) 0.49)
    (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
  · intro z hz
    exact hd.differentiableAt (isOpen_ball.mem_nhds
      (InCore.inDisk (mem_closedBall_zero_iff.mp hz)))
  · intro z hz
    have sub : closedBall z (1 / 2) ⊆ disk :=
      closedBall_subset_ball' (lt_of_le_of_lt (add_le_add le_rfl (mem_closedBall.mp hz))
        (by norm_num))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      (hd.diffContOnCl_ball sub) (fun u hu => hb u (sub (sphere_subset_closedBall hu)))

variable {s r z w : ℂ}

lemma cauchy3 {F : ℂ → ℂ → ℂ → ℂ} {A B C : ℝ}
    (hd : ∀ {p q v}, SelfTest p → SelfTest q → SelfTest v →
      Test .hol (fun b => F (p b) (q b) (v b)))
    (hs : InCore s) (hr : InCore r) (hz : InCore z) (hw : InCore w)
    (ha : ∀ a ∈ disk, ‖F a 0 0‖ ≤ A)
    (hb : ∀ b ∈ disk, ‖F r b 0‖ ≤ B)
    (hc : ∀ c ∈ disk, ‖F r z c‖ ≤ C) :
    ‖F r z w - F s 0 0‖ ≤
      (C / (1 / 2)) * ‖w‖ + (B / (1 / 2)) * ‖z‖ + (A / (1 / 2)) * ‖r - s‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F r 0 0) _).trans (add_le_add ?_
    (cauchy (hd selfId zero.const zero.const) ha hr hs))
  have h1 := cauchy (hd hr.const hz.const selfId) hc hw zero
  have h2 := cauchy (hd hr.const selfId zero.const) hb hz zero
  simpa only [sub_zero] using
    (norm_sub_le_norm_sub_add_norm_sub _ (F r z 0) _).trans (add_le_add h1 h2)

/-! ## Detecting viscosity by three tips -/

/-- Passing estimates through averaging: each tip's result obeys all
upper bounds for norms of complex affine functions valid across the tip. -/
def Means (F : ℝ → ℂ) (D : Fin 3 → ℂ) : Prop :=
  ∀ j A B M, (∀ t ∈ tips j, ‖A * F t + B‖ ≤ M) → ‖A * D j + B‖ ≤ M

lemma Means.three {F D} (h : Means F D) {A B C e : ℂ} {M}
    (hp : ∀ t ∈ tips 0, ∀ u ∈
      tips 1, ∀ v ∈ tips 2,
      ‖C * F v + (B * F u + (A * F t + e))‖ ≤ M) :
    ‖A * D 0 + (B * D 1 + (C * D 2 + e))‖ ≤ M := by
  apply h; intro t ht
  rw [add_left_comm (A * _), add_left_comm (A * _)]
  apply h; intro u hu
  rw [add_left_comm]
  exact h _ _ _ _ (hp t ht u hu)

variable {E : ℝ} {f : Chart} {D : Fin 3 → ℂ}

/-- Contradiction configuration. Mean readings all tiny compared to
the viscosity variation; also, tiny aperture disturbance parameter. -/
structure Stage (E : ℝ) (f : Chart) (s r z w : ℂ) (D : Fin 3 → ℂ) : Prop where
  big : 1e100 ≤ E
  tune : Tuned E f
  xs : InCore s
  xr : InCore r
  xz : InCore z
  xw : InCore w
  pos : 0 < ‖ζ E z‖
  mean : Means (fun t => f r z w t - f s 0 0 t) D
  hurt : ‖w‖ ≤ E ^ (-20 : ℝ) * ‖ζ E z‖
  faint (j) : ‖D j‖ ≤ E ^ (-20 : ℝ) * ‖ζ E z‖

section
variable (h : Stage E f s r z w D)
include h

lemma Stage.zsize : ‖z‖ = E ^ (4.5 : ℝ) * ‖ζ E z‖ := by
  rw [ζ, norm_smul]
  pay [h.big]

-- On tip 0, changes of the seed parameter register to first order.
lemma Stage.seed : ‖r - s‖ ≤ E ^ (5 : ℝ) * ‖ζ E z‖ := by
  have estimate : ‖1 * D 0 + - (r - s)‖ ≤
      E ^ (4.9 : ℝ) * ‖ζ E z‖ + (0.01 / (1 / 2)) * ‖r - s‖ := by
    apply h.mean
    intro t ht
    rw [one_mul, ← sub_eq_add_neg, sub_sub_sub_comm,
      show f r z w t - r - (f s 0 0 t - s) =
        (f r z w t - (1 + r)) - (f s 0 0 t - (1 + s)) by abel]
    have cost {b c} (hb : b ∈ disk) (hc : c ∈ disk) :
        ‖f r b c t - (1 + r)‖ ≤ E ^ (0.3 : ℝ) := by
      pay [h.big, h.tune.bound r h.xr.inDisk b hb c hc _ t ht, mem_ball_zero_iff.mp h.xr.inDisk]
    refine (cauchy3 (F := fun a b c => f a b c t - (1 + a)) ?_
      h.xs h.xr h.xz h.xw
      (fun a ha => h.tune.first a ha t ht)
      (fun _ hb => cost hb zero.inDisk) (fun _ hc => cost h.xz.inDisk hc)).trans
        (add_le_add ?_ le_rfl)
    · exact fun ha hb hc => (h.tune.hol ha hb hc _ _ ht).sub (Test.one.add ha.1)
    · pay [h.big, h.hurt, h.zsize]
  rw [one_mul, ← sub_eq_add_neg] at estimate
  pay [estimate, h.big, h.faint 0, norm_le_insert (D 0) (r - s)]

abbrev α (E : ℝ) (z) := 1 + ζ E z
def kappa (E : ℝ) := (E : ℂ) ^ 12 / 6

def residual (E : ℝ) (f : Chart) (t u v : ℝ) (a b c : ℂ) :=
  kappa E * (f a b c v - f a b c u) - α E b * f a b c t

lemma Stage.alpha : ‖α E z‖ ≤ 4 := by
  unfold α
  pay [h.big, h.zsize, mem_ball_zero_iff.mp h.xz.inDisk]

lemma Stage.kappa_cost : ‖kappa E‖ ≤ E ^ (12 : ℝ) := by
  unfold kappa
  pay [h.big]

-- Heat discrepancy can itself be differentiated, with sharp
-- estimates in seed and viscosity.
lemma Stage.discrepancy {t u v}
    (ht : t ∈ tips 0) (hu : u ∈ tips 1)
      (hv : v ∈ tips 2) :
    ‖residual E f t u v r z w - residual E f t u v s 0 0‖ ≤ ‖ζ E z‖ / 64 := by
  have low {a b} (ha : a ∈ disk) (hb : b ∈ disk) :
      ‖residual E f t u v a b 0‖ ≤ E ^ (-7 : ℝ) :=
    h.tune.signal a ha b hb t ht u hu v hv
  have high c (hc : c ∈ disk) : ‖residual E f t u v r z c‖ ≤ E ^ (13 : ℝ) := by
    have cost := h.tune.bound r h.xr.inDisk z h.xz.inDisk c hc
    unfold residual
    pay [cost _ _ ht, cost _ _ hu, cost _ _ hv, h.kappa_cost, h.alpha, h.big]
  refine (cauchy3 (F := residual E f t u v) ?_ h.xs h.xr h.xz h.xw
    (fun _ ha => low ha zero.inDisk) (fun _ hb => low h.xr.inDisk hb) high).trans ?_
  · intro p q d hp hq hd
    have hh := h.tune.hol hp hq hd
    have hk : Test .hol (fun _ => kappa E) := differentiableOn_const _
    exact (hk.mul ((hh _ _ hv).sub (hh _ _ hu))).sub
      ((Test.one.add ((Test.real _).mul hq.1)).mul (hh _ _ ht))
  · pay [h.big, h.zsize, h.hurt, h.seed]

-- Signal equation after substituting the mean readings: one
-- dominant term ζ(1 + s), which cannot cancel.
lemma Stage.error :
    ‖-α E z * D 0 + (-kappa E * D 1 + (kappa E * D 2 + -(ζ E z * (1 + s))))‖ ≤
      ‖ζ E z‖ / 16 := by
  apply h.mean.three
  intro t ht u hu v hv
  have eq : ‖residual E f t u v r z w - residual E f t u v s 0 0 +
      ζ E z * (f s 0 0 t - (1 + s))‖ ≤ ‖ζ E z‖ / 16 := by
    pay [h.discrepancy ht hu hv, h.tune.first _ h.xs.inDisk _ ht]
  refine le_trans (le_of_eq (congrArg norm ?_)) eq
  unfold residual α
  rw [show ζ E 0 = 0 from smul_zero _]
  ring

lemma Stage.absurd : False := by
  have tiny :
      ‖-α E z * D 0 + (-kappa E * D 1 + kappa E * D 2)‖ ≤ ‖ζ E z‖ / 16 := by
    pay [h.faint 0, h.faint 1, h.faint 2, h.big, h.kappa_cost, h.alpha]
  have err := h.error
  rw [← add_assoc (-kappa E * _), ← add_assoc, ← sub_eq_add_neg] at err
  have nonzero : 1 / 2 ≤ ‖1 + s‖ := by
    have hx : ‖s‖ ≤ 0.49 := h.xs
    have := norm_le_insert (1 + s) 1
    rw [norm_one, add_sub_cancel_left] at this
    linarith only [this, hx]
  have bad := (norm_le_insert ..).trans (add_le_add tiny err)
  pay [h.pos, nonzero, bad]

end

/-! ## Passage through the readings -/

lemma average {F : ℝ → ℂ} {P : ℝ → ℝ} {c : ℂ}
    (hp : IsCad P) (hm : ∀ j, ∀ t ∈ tips j, F t = c * P t) :
    Means F (fun j => c * ((∫ t in (0 : ℝ)..1, phi j t * P t) : ℝ)) := by
  intro j A B M h
  have hφ := phi_bump j
  have hi : IntervalIntegrable (fun t => ((phi j t * P t : ℝ) : ℂ)) volume 0 1 :=
    (Cad.mk _ (((cad_phi j).prod hp).map
      (Complex.continuous_ofReal.comp continuous_mul))).intervalIntegrable 0 1
  suffices ‖∫ t in (0 : ℝ)..1, A * c * ((phi j t * P t : ℝ) : ℂ) + B * phi j t‖ ≤
      ∫ t in (0 : ℝ)..1, M * phi j t by
    have hc : Continuous (fun t => (phi j t : ℂ)) :=
      Complex.continuous_ofReal.comp hφ.smooth.continuous
    rw [intervalIntegral.integral_add (hi.const_mul _) ((hc.intervalIntegrable ..).const_mul _)]
      at this
    simpa only [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      hφ.mass, Complex.ofReal_one, mul_one, mul_assoc] using this
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t _ => ?_)
    ((hφ.smooth.continuous.intervalIntegrable ..).const_mul _)
  rw [Complex.ofReal_mul, mul_comm (phi j t : ℂ), ← mul_assoc,
    ← add_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ.nonneg t)]
  rcases (hφ.nonneg t).eq_or_lt with e | e
  · rw [← e, mul_zero, mul_zero]
  · rw [mul_assoc, ← hm j t (hφ.supp e.ne')]
    exact mul_le_mul_of_nonneg_right (h t (hφ.supp e.ne')) e.le

lemma listen_mean {x : Root}
    {a b F G h g} (hn : h ≠ (0 : ℝ))
    (ha : hears x g F a) (hb : hears x g G b) :
    Means (fun t => G t - F t)
      (fun j => (h : ℂ) * g * read x j (h⁻¹ • (b - a))) := by
  let u := h⁻¹ • (b - a)
  have cad : IsCad (fun t => sample x (u t)) := by
    simp only [← touch_apply]
    exact u.isCad.map (touch x).continuous
  refine average cad ?_
  intro j t ht
  simp only [hb _ _ ht, ha _ _ ht, ← touch_apply, SmTime.smul_apply, SmTime.sub_apply,
    map_smul, map_sub, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_inv]
  rw [← mul_sub, mul_comm (h : ℂ), mul_assoc, mul_inv_cancel_left₀
    (Complex.ofReal_ne_zero.mpr hn)]

end Secant

end StableCascade.ShellMeasurement

/-! ## Experiment -/

namespace StableCascade.Cabin

open MemoryGeometry Analysis.AsymptoticField
open Packet LocalizedVorticity.SDK
open Set Metric
open scoped FastVector

variable {d : Dim}

open RegularStages CapsuleExposure ShellMeasurement
open scoped FastCol

namespace Vines

open Secant (InCore)
open Filter _root_.MeasureTheory
open scoped ContDiff

abbrev Wind (x : Root) := SmTime 1000000 x.L

/-- These weather inputs and report are realized during epoch
with some seed scalar. -/
def Signal (T : Studio d) (D : Arch d) (v : Wind T.x)
    (ρ : ℝ) (a : Paper T.x) : Prop :=
  ∃ (e : LocalizedVorticity.Env) (b : ℂ), InCore (b - 1) ∧ ∀ t ∈ Arch.epoch,
    e.w t = (fun y => ofRealVec ℂ (v t y)) ∧
    e.ν t = (ρ : ℂ) / T.x.V ^ 2 ∧
    (T.caps .early).proxyOf (D.act e b) t = (fun y => ofRealVec ℂ (a t y))

/-! ### Ambient disk -/

abbrev weight (x : Root) := x.V ^ (-0.06 : ℝ)

abbrev cut {x} (g : Wind x) := SmTime.clip 0.13425 LocalizedVorticity.Glass.stop g

def Soft {x} (g : Wind x) :=
  ∀ t ∈ Arch.epoch, ‖g t‖ ≤ x.V ^ (-1.08 : ℝ)

/-- Two disk parameters in the experiment. Amplify velocity so the
actual perturbation's parameter costs at most the `weight` fraction
of the secant step. -/
def climate {x} (g : Wind x) (z w : ℂ) : LocalizedVorticity.Env where
  w t := (w / weight x) • (cut g).air t
  ν _ := (1 + ShellMeasurement.ζ x.Eo z) / x.V ^ 2

lemma cut_eq {x} (g : Wind x) {t} (ht : t ∈ Arch.epoch) : cut g t = g t :=
  ite_eq_left ht

lemma Soft.cut_bound {x} {g : Wind x} (hg : Soft g) (t) :
    ‖cut g t‖ ≤ x.V ^ (-1.08 : ℝ) := by
  rw [cut, SmTime.clip_apply]
  split
  · exact hg _ ‹_›
  · weave []

lemma climate_test {x} (g : Wind x) (I) {z w} (hz : Test .hol z) (hw : Test .hol w) :
    TestEnv .hol I (fun u => climate g (z u) (w u)) := by
  change DifferentiableOn ℂ _ _ at hz hw
  refine ⟨fun t _ => TestVF.hol_iff.mpr (fun _ => (hw.div_const _).smul
    (differentiableOn_const _)), fun _ => ?_⟩
  unfold climate Test ShellMeasurement.ζ
  simp only [Complex.real_smul]
  exact ((differentiableOn_const _).add (hz.const_mul _)).div_const _

section Room
variable (T : Studio d)

lemma climate_visc (g : Wind T.x) (z w t) :
    (climate g z w).ζ (T.caps .early).toRoom t = ShellMeasurement.ζ T.x.Eo z := by
  have hv : (T.x.V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < T.x.V by weave).ne'
  change (T.x.V : ℂ) ^ 2 * ((1 + _) / (T.x.V : ℂ) ^ 2) - 1 = _
  field_simp
  abel

lemma climate_pure (g : Wind T.x) (z) :
    LocalizedVorticity.Glass.Pure (T.caps .early) (climate g z 0) (ShellMeasurement.ζ T.x.Eo z) :=
  ⟨fun _ _ => by simp [climate], fun _ _ => climate_visc ..⟩

lemma climate_mild [T.x.Tuned] {g : Wind T.x} (hg : Soft g)
    (I) {z w} (hz : z ∈ disk) (hw : w ∈ disk) :
    (T.caps .early).Mild T.x.Eo I (climate g z w) where
  reg := by
    have hL : 0 < T.x.L := by weave []
    exact (((cut g).air_cxr hL).smul_time (.const (w / weight T.x)) hL).mono (subset_univ _)
  div _ _ := by
    simp only [climate, coordDivergence_op.const_smul_pi, SmTime.air_div, smul_zero]
  ν := (BRCOn.const _).cont
  viscosity t := by
    rw [climate_visc, ShellMeasurement.ζ, norm_smul]
    weave [mem_ball_zero_iff.mp hz]
  w t _ := by
    refine ((((cut g).air_jet t).order (show 1 ≤ _ by decide)).const_smul
      (w / weight T.x) |>.sup_le univ_nonempty).trans ?_
    change _ ≤ T.x.Eo ^ (-3.995 : ℝ) / T.x.V
    rw [norm_div, Complex.norm_real]
    weave [mem_ball_zero_iff.mp hw, hg.cut_bound t]

end Room

/-! ### The three-parameter experiment -/

lemma seed_bound {s : ℂ} (hs : s ∈ disk) : ‖1 + s‖ ≤ 3 := by
  have := mem_ball_zero_iff.mp hs
  exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)

lemma disk_zero : (0 : ℂ) ∈ disk := Secant.zero.inDisk

structure Strings (T : Studio d) (D : Arch d) (g : Wind T.x) : Prop where
  good : Arch.Charter T D
  soft : Soft g
  sale : Sale T.x

variable (T : Studio d) (D : Arch d) (g : Wind T.x)

abbrev emission (s z w) :=
  D.act (climate g z w) (1 + s)

def sound : Chart := fun s z w =>
  LocalizedVorticity.Glass.readout T.x.L D.gain (coupon T.x) (emission T D g s z w)

namespace Strings

variable {T D g}

lemma epoch (j) : LocalizedVorticity.Glass.tips j ⊆ Arch.epoch :=
  (LocalizedVorticity.Glass.tips_subset j).trans (Ioo_subset_Ico_self.trans
    (Ico_subset_Ico_left (by norm_num [LocalizedVorticity.Glass.start])))

lemma span (h : Strings T D g) (j) : LocalizedVorticity.Glass.tips j ⊆ D.score.I := by
  rw [LocalizedVorticity.MotionSchedule.I, h.good.paid.1, h.good.paid.2.1]
  exact (LocalizedVorticity.Glass.tips_subset j).trans (Ioo_subset_Icc_self.trans
    (Icc_subset_Icc (by norm_num [LocalizedVorticity.Glass.start, Arch.start])
      (by norm_num [LocalizedVorticity.Glass.stop, Arch.stop])))

lemma fee (h : Strings T D g) : LocalizedVorticity.Glass.Coupon (T.caps .early) (coupon T.x) :=
  h.sale.coupon _

variable [T.x.Tuned] {s z w : ℂ}

lemma event (h : Strings T D g) (hs : s ∈ disk) (hz : z ∈ disk) (hw : w ∈ disk) :
    Arch.Event T D.score (climate g z w) (1 + s) D.gain (emission T D g s z w) :=
  h.good.event (climate_mild T h.soft _ hz hw) (seed_bound hs)

lemma sticker (h : Strings T D g) (hs : s ∈ disk) (hz : z ∈ disk) (hw : w ∈ disk) :
    LocalizedVorticity.Glass.Reading (T.caps .early) T.x.Eo
      (climate g z w) (1 + s) (sound T D g s z w) :=
  (h.event hs hz hw).sticker h.fee

lemma tuned (h : Strings T D g) : ShellMeasurement.Tuned T.x.Eo (sound T D g) where
  bound _ hs _ hz _ hw := (h.sticker hs hz hw).bound
  first _ hs _ ht := by
    refine ((h.sticker hs disk_zero disk_zero).first (climate_pure ..) _ ht).trans ?_
    change T.x.N' ^ (-0.5 : ℝ) ≤ _
    weave []
  signal _ hs _ hz := (h.sticker hs hz disk_zero).signal (climate_pure ..)
  hol {s z w} hs hz hw j t ht := by
    let J u := emission T D g (s u) (z u) (w u)
    have test : TestTape .hol univ J :=
      h.good.test_act (climate_test g _ hz.1 hw.1) (Test.one.add hs.1)
        (fun _ hu => climate_mild T h.soft _ (hz.2 hu) (hw.2 hu))
        (fun _ hu => seed_bound (hs.2 hu))
    have ev (u) (hu : u ∈ disk) := h.event (hs.2 hu) (hz.2 hu) (hw.2 hu)
    have ht' := h.span j ht
    unfold Test sound LocalizedVorticity.Glass.readout
    apply DifferentiableOn.const_mul
    exact LocalizedVorticity.Glass.hol_samplePair
      (J := fun u => J u t) isOpen_ball h.fee.smooth.continuous
      (fun u hu => ((ev u hu).reg.slice _ ht').smooth.continuous)
      (fun u hu => ((ev u hu).through _ ht').size)
      (TestVF.hol_iff.mp (test t trivial))

lemma plays (h : Strings T D g)
    {v ρ a} (ha : Signal T D v ρ a)
    (hz : InCore z) (hw : InCore w)
    (hv : ∀ t ∈ Arch.epoch, (climate g z w).w t = v.air t)
    (hn : 1 + ShellMeasurement.ζ T.x.Eo z = (ρ : ℂ)) :
    ∃ s, InCore s ∧ hears T.x D.gain (sound T D g s z w) a := by
  obtain ⟨e, b, hb, he⟩ := ha
  refine ⟨b - 1, hb, fun j t ht => ?_⟩
  have agree : LocalizedVorticity.Env.Agrees Arch.epoch (climate g z w) e :=
    ⟨fun _ ht => (hv _ ht).trans (he _ ht).1.symm,
      fun _ ht => by simp only [climate, hn, (he _ ht).2.1]⟩
  have ej : emission T D g (b - 1) z w = D.act e b := by
    rw [emission, h.good.act_local agree, add_sub_cancel]
  have reg := (h.event hb.inDisk hz.inDisk hw.inDisk).reg.slice _ (h.span j ht)
  exact h.sale.read T.s _ _ _ reg.smooth.continuous
    (by rw [ej]; exact (he _ (epoch j ht)).2.2)

end Strings

lemma climate_vel_step {x} (g : Wind x) {v : Wind x}
    (hv : ∀ t ∈ Arch.epoch, v t = 0) (h : ℝ) (z : ℂ) :
    ∀ t ∈ Arch.epoch, (climate g z (h * weight x)).w t = (v + h • g).air t := by
  have : (weight x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (show 0 < weight x by weave []).ne'
  intro t ht
  funext y
  simp [SmTime.air, hv _ ht, climate, cut_eq _ ht, this]

lemma coordinates (x : Root) [x.Tuned] (h r : ℝ) (hr : |h * r| ≤ x.V⁻¹) :
    ∃ z, InCore z ∧ ShellMeasurement.ζ x.Eo z = ((h * r : ℝ) : ℂ) := by
  let k := x.Eo ^ (-4.5 : ℝ)
  refine ⟨k⁻¹ • ((h * r : ℝ) : ℂ), ?_, ?_⟩
  · rw [InCore, norm_smul, Complex.norm_real]
    weave [hr]
  · rw [ShellMeasurement.ζ, smul_smul, mul_inv_cancel₀ (show 0 < k by weave []).ne', one_smul]

/-! ## Experiment run on a secant -/

lemma secant [T.x.Tuned] (sale : Sale T.x) (good : Arch.Charter T D)
    {v g r h a b ρ} (one : ρ = 1)
    (ha : Signal T D v ρ a)
    (hb : Signal T D (v + h • g) (ρ + h * r) b)
    (hv : ∀ t ∈ Arch.epoch, v t = 0)
    (hg : Soft g) (hne : h ≠ 0) (hh : |h| ≤ 1) (hr : |h * r| ≤ T.x.V⁻¹)
    (faint : ∀ j, ‖read T.x j (h⁻¹ • (b - a))‖ ≤ T.x.V ^ (-1.08 : ℝ)) :
    |r| ≤ T.x.V ^ (-0.05 : ℝ) := by
  subst ρ
  have kit : Strings T D g := ⟨good, hg, sale⟩
  obtain ⟨z, hz, ez⟩ := coordinates T.x h r hr
  let w : ℂ := h * weight T.x
  have normw : ‖w‖ ≤ |h| * weight T.x := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    weave []
  have hw : InCore w := by unfold InCore; weave [normw, hh]
  obtain ⟨s, hs, play⟩ :=
    kit.plays ha Secant.zero Secant.zero
      (by simpa only [Complex.ofReal_zero, zero_mul, zero_smul, add_zero]
        using climate_vel_step g hv 0 0) (by simp [ShellMeasurement.ζ])
  obtain ⟨s', hs', play'⟩ :=
    kit.plays hb hz hw (climate_vel_step g hv h z) (by rw [ez]; simp)
  by_contra! he
  refine Secant.Stage.absurd ⟨?_, kit.tuned, hs, hs', hz, hw, ?_,
    Secant.listen_mean hne play play', ?_, ?_⟩
  · weave []
  · rw [ez]
    weave [abs_pos.mpr hne, he]
  · rw [ez]
    weave [normw, he]
  · intro j
    rw [ez]
    weave [good.gain.1, good.gain.2, faint j, he]

/-! ### Applying to representatives -/

section

variable [Scale] [p : Params]

abbrev Breeze := ∀ i, Wind (Root.system i)

omit [Scale] p in
lemma session_eq : Ico (Hyper.std 0.13425) (Hyper.std LocalizedVorticity.Glass.stop) = session := by
  simp only [LocalizedVorticity.Glass.stop, Hyper.std_ofScientific, session]

omit [Scale] in
lemma loosen : gain (-1.085) < gain (-1.08) :=
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by norm_num) (p.B_pos _))

lemma cost_eq (r : ℝ) (i) : scalePower (Expo.visc * r) i = (Root.system i).V ^ r :=
  Real.rpow_mul (Scale.pos i).le _ _

lemma quiet_represents {w : Bell.X} {g : Breeze} (hw : Quiet w) (hg : Represents g w) :
    Ev i, Soft (g i) := by
  have small (t) (ht : t ∈ Ico (Hyper.std 0.13425) (Hyper.std LocalizedVorticity.Glass.stop)) :
      ‖SmTime.trace w t‖ < gain (-1.08) :=
    (hw t (session_eq ▸ ht)).trans_lt loosen
  filter_upwards [SmTime.trace_bound 0.13425 LocalizedVorticity.Glass.stop hg small] with i hi
  exact fun t ht => (hi t ht).le.trans_eq (cost_eq _ _)

lemma readings [Separated p] {u : Fax.X} {U} (faint : ShellMeasurement.Faint u) (r : Represents U u) :
    Ev i, ∀ j, ‖read (Root.system i) j (U i)‖ ≤ (Root.system i).V ^ (-1.08 : ℝ) := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [(delta_represents j r).eventually_lt ((faint j).trans_lt loosen)] with i h
  exact h.le.trans_eq (cost_eq _ _)

variable [Width] [Rental] [Roster] [Fleet] [Grimoire]

open Slate Booth Concert in
lemma activation {i} (X : (Opera.EntryIn .early).raw i)
    (h : EnterPoint i .early X.1 X.2) (f : Floor i) :
    Signal (Studio.current i) (Grimoire.desk i).arch X.1.1 X.1.2.1 (enter i .early X) := by
  obtain ⟨w, x⟩ := X
  refine ⟨window i .early .entry w, _, h.inbound.near f h.weatherPoint.suit, fun t ht => ?_⟩
  have s : t ∈ Movement.slot .early .entry :=
    (Ico_subset_Ico (by norm_num [Movement.start])
      (by norm_num [Movement.finish, Movement.start, LocalizedVorticity.Glass.stop])) ht
  have lt : t < 0.145 := ht.2.trans (by norm_num [LocalizedVorticity.Glass.stop])
  refine ⟨?_, ?_, (h.dispatch f).read ((f.entry_slot .early).symm ▸ s) |>.symm⟩
  · simp only [CapsuleExposure.window, Slate.clip,
      LocalizedVorticity.Caps.clip, indicator_of_mem s, env,
      Hangar.main, Hangar.draft,
      ite_eq_left (show t < 0.18 from lt.trans (by norm_num))]
  · simp only [CapsuleExposure.window, Slate.clip, LocalizedVorticity.Caps.clip, ite_eq_left s, env,
      Hangar.main, Hangar.factor, ite_eq_left lt]
    push_cast
    rw [div_eq_mul_inv, mul_comm]

open Opera
open scoped Arrow.RawVS CapsuleExposure.RawVS
attribute [local instance] gates

lemma detects [Funding] [KernelTheory] {x v X V}
    (hx : enterOk .early x) (base : Represents X x) (vel : Represents V (v : (EntryIn .early).X))
    (one : ∀ i, (X i).1.2.1 = 1) (clear : ∀ i, ∀ t ∈ Arch.epoch, (X i).1.1 t = 0)
    (hq : Quiet v.1.1) (hu : ShellMeasurement.Faint ((enter .early).push x v)) :
    ‖v.1.2.1‖ ≤ gain (-0.05) := by
  have rr := vel.fst.snd.fst
  refine rr.norm_le_exp_iff.mpr (Growth.of_le_scalePower ?_)
  have := Funding.sep
  have readings := readings hu ((enter_quote .early).represents_push hx base vel)
  have step := base.add (represents_microstep.smul vel)
  rw [zero_smul, add_zero] at step
  have hr := rapid_iff_le_scalePower.mp (rapid_microstep.mul rr.poly) (-Expo.visc)
  rw [scalePower_neg] at hr
  filter_upwards [Funding.floor, eventually_sale, quiet_represents hq vel.fst.fst,
    enterPoint_ev hx base, enterPoint_ev hx step, hr, readings]
    with i f sale soft a b tiny faint
  rw [cost_eq]
  have : (Studio.current i).x.Tuned := f.tuned
  exact secant _ _ sale f.license.arch (g := (V i).1.1) (one i)
    (activation (X i) a f) (activation (X i + microstep i • V i) b f)
    (clear i) soft (microstep_ne i) (abs_microstep_lt i).le tiny faint

theorem vine [Funding] [KernelTheory] : Vine := by
  constructor
  intro w seed u h hw hq hu
  change (enter .early).At _ _ at h
  obtain ⟨v, rv, clear⟩ := SmTime.patch_zero 0.13425 LocalizedVorticity.Glass.stop
    (session_eq.symm ▸ hw.2)
  have rone : Represents (fun _ => 1) w.val.2.1 := hw.1.symm ▸ Represents.one
  rw [← h.vel] at hu
  exact detects (v := (w.vel, seed.vel)) h.ok
    ((rv.prod (rone.prod (represents_reprSeq w.val.2.2))).prod (represents_reprSeq seed.val))
    (represents_reprSeq _) (fun _ => rfl) clear hq hu

end

public theorem grow [KernelTheory] : WStep (Canonical Funding) (: Vine) := by
  filter_upwards
  intros
  rw [Canonical.eqn]
  exact vine

end Vines

end StableCascade.Cabin

end

end OAI.MathematicalPhysics.NavierStokes
