module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicRow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicEnvelope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Norm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Logic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge

/-!
# The thin pencil (Logic.3)

A thin base is one computing gate fed by three pumps, producing a
`spark`. A beat is used: in ray coordinate `t = √2 (z + time)` it
gives the Fourier phase, conjugate frequency equal to the normalized
thin coordinate (up to a fixed factor). See Antenna for further
processing. Key points:

* `spark_pure`: power-level comparison with `color` (central scalar).
  For this we use just absolute estimates on the ray integral.
* Calibration of that color: in the normalized coordinate it gives
  a thin Gaussian, times a broad Gaussian, up to errors going to zero
  in ordinary sup norm with quadratic weight. Need frequency decay;
  use ordinary Schwartz estimates and the explicit Gaussian FT.
* `focused`: for nominal LF, localization of the entire pared profile,
  using twist tests (oscillation versus non-oscillation).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open scoped Dominance

open Scale
open Ep (K RefTime)
open Relay (topCap Light)
open scoped Relay

open MeasureTheory Filter
open scoped Topology

/-! ## Pencil integral -/

namespace Pencil

open Relay (model)

/-- Time slope. -/
def slope : ℝ := (2 * Real.sqrt 2)⁻¹
theorem slope_pos : 0 < slope := by unfold slope; positivity

def event (y : X 3) (t : ℝ) : X 4 :=
  model.out.rayAt y (slope*t + (-y 2/2))

def leg (i : Fin 3) (y : X 3) (t : ℝ) : X 3 :=
  (model.leaf i).proj.mv (event y t)

def factor : ℂ := slope • hue model straight

/-- The three pumped profiles at the event. -/
def product (u : Fin 3 → Scalar) (y : X 3) (t : ℝ) :=
  factor * Job.cubic (fun i => u i (leg i y t))

def osc (a t : ℝ) := Complex.exp (Complex.I * (a*t : ℝ))

def freq [Epoch] : ℝ := 2 * Real.pi / Real.sqrt (N : ℝ)

/-- Scalar integral at output label y, thin argument s. -/
def value [Epoch] (u : Fin 3 → Scalar) (y : X 3) (s : ℝ) :=
  ∫ t, osc (freq*s) t * product u y t

@[fun_prop]
theorem leg_cont (i : Fin 3) (y : X 3) : Continuous (leg i y) := by
  unfold leg Mat.mv event Label.rayAt
  fun_prop

theorem event_time (y : X 3) (t : ℝ) :
    Real.sqrt 2 * (event y t 3 + event y t 0) = t := by
  simp [event, Axle.rayAt, slope]
  field_simp
  ring

theorem event_label (y : X 3) (t : ℝ) :
    model.out.proj.mv (event y t) = y :=
  model_ok.out.proj_rayAt ..

theorem time (y : X 3) (t : ℝ) :
    t = -Real.sqrt 2 * (leg 2 y t) 2 := by
  rw [leg, Axle.leaf2]
  change t = _ * (-event y t 3 - event y t 0)
  rw [← neg_add', neg_mul_neg, event_time]

private theorem weighted (u : Fin 3 → Scalar) (a : ℝ) (y : X 3) (t : ℝ) :
    wt t • (osc a t * product u y t) =
      osc a t * (factor * (u 0 (leg 0 y t) * u 1 (leg 1 y t) *
        star (wt t • u 2 (leg 2 y t)))) := by
  simp only [product, Job.cubic, star_smul, star_trivial, mul_smul_comm]

theorem osc_fin (a t : ℋ ℝ) : ordinary.Dom (osc a t) 1 := by
  apply Gauge.Dom.of_le
  evt []
  rw [osc, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, abs_one]

@[fun_prop]
theorem osc_cont (a : ℝ) : Continuous (osc a) := by unfold osc; fun_prop

private theorem osc_continuous {u : ℋ (Fin 3 → Scalar)} {d p : ℝ}
    (hu : ∀ i : Fin 3, K.Rapid d p (u i)) (y : ℋ (X 3)) (a : ℋ ℝ) :
    Ev (Continuous (fun t => osc a t * product u y t)) := by
  evt [rapid_cont (hu 0), rapid_cont (hu 1), rapid_cont (hu 2)] with h₀ h₁ h₂
  refine (osc_cont _).mul (continuous_const.mul ?_)
  exact ((h₀.comp (leg_cont 0 _)).mul (h₁.comp (leg_cont 1 _))).mul
    (h₂.comp (leg_cont 2 _)).star

/-! ### Power comparison -/

variable [Epoch] {t : ℋ ℝ}

section
variable {d p d' p' : ℝ} {u v : ℋ (Fin 3 → Scalar)}
variable (hu : ∀ i : Fin 3, K.Rapid d p (u i)) (hv : ∀ i : Fin 3, K.Rapid d' p' (v i))
variable (he : ∀ i : Fin 3, ∀ x : ℋ (X 3), Echo (u i x) (v i x))
include hu hv he

private theorem at_last (y : ℋ (X 3)) :
    Echo (wt t • u 2 (leg 2 y t)) (wt t • v 2 (leg 2 y t)) := by
  by_cases hb : K.Bd 0 (leg 2 y t)
  · refine (he 2 _).smul (wt_bd ?_)
    have h := ((K.const_bd (-Real.sqrt 2)).mul (hb.coord 2))
    rw [zero_add] at h
    exact h.congr (Ev.all (time y t).symm)
  have ha := (K.const_bd (-Real.sqrt 2)).modt
  have l := wt_negl (hu 2) ((hu 2).support _ hb) ha 2 (Ev.all (time y t))
  have r := wt_negl (hv 2) ((hv 2).support _ hb) ha 2 (Ev.all (time y t))
  exact ⟨l _, l.sub r _⟩

theorem echo (y : ℋ (X 3)) (s : ℋ ℝ) :
    Echo (value u y s) (value v y s) := by
  refine Echo.integral (osc_continuous hu _ _) (osc_continuous hv _ _) fun t => ?_
  simp only [weighted]
  exact (Echo.same (bd_fin (osc_fin ..))).mul ((Echo.same (K.const_bd _)).mul
    (((he 0 _).mul (he 1 _)).mul (at_last hu hv he y).conj))

end

/-! ### The product is uniformly Schwartz in t -/

variable {u v : ℋ (Fin 3 → Scalar)} {y : ℋ (X 3)}

section
omit [Epoch]

private theorem drift (i : Fin 3) (x : ℋ (X 1)) :
    ordinary.Drift ⊤ (fun z : X 1 => leg i y (z 0)) x (fun _ => 1) 1 := by
  let b := (model.leaf i).proj.mv (slope • model.out.ray)
  let L : X 1 →L[ℝ] X 3 := (ContinuousLinearMap.proj 0).smulRight b
  have e [Cur] (z : X 1) : leg i y (z 0) = leg i y 0 + L z := by
    change _ = _ + z 0 • b
    unfold b
    simp only [leg, event, Label.rayAt, mul_zero, zero_add]
    rw [← Mat.mv_smul, ← Mat.mv_add, smul_smul, mul_comm (z 0), add_smul]
    abel_nf
  simp only [e]
  exact (Gauge.Drift.const _).add (.of_linear L (fun j => by
    simp only [one_mul]
    exact Gauge.Dom.const _))

private theorem decay_weight (x : ℋ (X 1)) (n : ℕ) :
    ordinary.Dom (Master.wgt n (leg 2 y (x 0)))⁻¹ (Master.wgt n x)⁻¹ := by
  unfold Master.wgt
  simp only [← inv_pow]
  apply Gauge.Dom.pow
  have hx [Cur] : ‖x‖ = ‖x 0‖ := by simp [Pi.norm_def]
  simp only [hx]
  have hj : Ev (‖leg 2 y (x 0) 2‖ ≤ ‖leg 2 y (x 0)‖) := .all (norm_le_pi_norm _ _)
  have he : Ev (x 0 = -Real.sqrt 2 * leg 2 y (x 0) 2) := .all (time ..)
  dominance only [he, hj]

private theorem product_rapid (hu : ∀ i : Fin 3, ordinary.Rapid (u i) 1) :
    ordinary.Rapid (fun x : X 1 => product u y (x 0)) 1 := by
  refine Master.rapid_iff.mpr fun x n => ?_
  have a (i : Fin 3) :=
    ((hu i).sym _).comp (drift (y := y) i x).fits_one
  have b := (Master.rapid_iff.mp (hu 2) _ n).comp (drift (y := y) 2 x).fits_one
  have h := (Gauge.Sym.const (Gauge.Dom.const factor)).mul
    (((a 0).mul (a 1)).mul (b.clm Complex.conjCLE.toContinuousLinearMap))
  simp only [one_mul] at h ⊢
  exact h.mono (decay_weight x n)

private theorem ord_decay {n : ℕ} {f : ℋ (X n → ℂ)} {x : ℋ (X n)}
    (hf : ordinary.Rapid f 1)
    (c : ℝ) (i : Fin n) (he : Ev (t = c * x i)) (ht : ¬ ordinary.Dom t 1) :
    Cv (wt t • f x) 0 := by
  have hj : Ev (‖x i‖ ≤ ‖x‖) := .all (norm_le_pi_norm _ _)
  have h := (Master.rapid_iff.mp hf x 3).val
  unfold Master.wgt at h
  unfold wt
  rw [cv_zero_iff]
  dominance only [hj, he, ht, h]

end

private theorem as_ft (u : Fin 3 → Scalar) (y : X 3) (s : ℝ) :
    value u y s = Torus.ft (fun x : X 1 => product u y (x 0)) ![-(freq*s)] := by
  rw [value, ← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
    (MeasurableEquiv.funUnique _ _).measurableEmbedding]
  simp only [Torus.ft, Torus.wave, dotProduct, Fin.sum_univ_one]
  simp [osc]
  rfl

theorem freq_pos : 0 < freq := by
  have := n_pos
  unfold freq; positivity

/-- Quadratic-weighted decay in the thin argument, by Fourier. -/
theorem far (hu : ∀ i : Fin 3, ordinary.Rapid (u i) 1)
    (ht : ¬ ordinary.Dom t 1) (y : ℋ (X 3)) :
    Cv (wt t • value u y t) 0 := by
  simp only [as_ft]
  refine ord_decay (product_rapid hu).ft (-freq⁻¹) 0 ?_ ht
  evt []
  simp [inv_mul_cancel_left₀ freq_pos.ne']

/-- Ordinary analogue of `echo`. Again, place the weight on the
last leg, which controls t (`time`). -/
private theorem close (hu : ∀ i : Fin 3, ordinary.Rapid (u i) 1)
    (hv : ∀ i : Fin 3, ordinary.Rapid (v i) 1)
    (he : ∀ i : Fin 3, ∀ x : ℋ (X 3), Cv (u i x - v i x) 0)
    (y : ℋ (X 3)) (s : ℋ ℝ) :
    Cv (value u y s - value v y s) 0 := by
  refine Wt.close (osc_continuous (fun i => Relay.rapid_from_ordinary (hu i)) _ _)
    (osc_continuous (fun i => Relay.rapid_from_ordinary (hv i)) _ _) fun t => ?_
  simp only [weighted]
  have h (i : Fin 3) (x : ℋ (X 3)) : Fades True (u i x) (v i x) := by
    obtain ⟨_, g⟩ := ((hv i).sym x).val.exists_cv
    exact (Fades.full g g).change (he i x)
  obtain ⟨_, g⟩ := (osc_fin (freq*s) t).exists_cv
  refine (Fades.full g g).mul ((Fades.full cv_const cv_const).mul
    (((h 0 _).mul (h 1 _)).mul (Fades.conj ?_)))
  by_cases ht : ordinary.Dom t 1
  · obtain ⟨_, c⟩ := ht.exists_cv
    have d := (wt_cv c).ofReal
    simp only [Complex.real_smul]
    exact (Fades.full d d).mul (h 2 _)
  · exact .full (ord_decay (hu 2) _ _ (.all (time ..)) ht)
      (ord_decay (hv 2) _ _ (.all (time ..)) ht)

/-! ### Gaussian calibration -/

section
omit [Epoch]
open Relay (gaussian)

def amp : Fin 3 → ℂ := ![thinAmp, 1, 1]

def target (i : Fin 3) (x : X 3) := amp i * gaussian x

def width (y : X 3) := 3 * (y 0 ^ 2 + y 1 ^ 2) + y 2 ^ 2
def broad (y : X 3) := Real.exp (-Real.pi * width y)

private def sqLen (x : X 3) := x ⬝ᵥ x

private theorem pyth (z : X 4) :
    sqLen ((model.leaf 0).proj.mv z) + sqLen ((model.leaf 1).proj.mv z) +
      sqLen ((model.leaf 2).proj.mv z) =
      width (model.out.proj.mv z) + (Real.sqrt 2 * (z 3 + z 0))^2 := by
  simp [sqLen, width, Axle.leaf0, Axle.leaf1, Axle.leaf2, Axle.out,
    dotProduct, Fin.sum_univ_three, mul_pow]
  ring_nf
  rw [Axle.s_sq]
  ring

private theorem gaussian_product (y : X 3) (t : ℝ) :
    product target y t = (broad y : ℂ) * bell t := by
  have e : factor * thinAmp = 1 := by
    have := hue_ne model_ok straight_ok
    rw [factor, slope, Complex.real_smul, thinAmp, Complex.ofReal_inv]
    have : ((2 * Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.sqrt 2) ≠ 0)
    field_simp
  simp only [product, Job.cubic, target, show amp 0 = thinAmp from rfl,
    show amp 1 = 1 from rfl, show amp 2 = 1 from rfl, one_mul]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, e, one_mul]
  simp only [gaussian, Complex.star_def, Complex.conj_ofReal,
    broad, bell, ← Complex.ofReal_mul, ← Real.exp_add, ← mul_add]
  rw [leg, leg, leg]
  rw [← sqLen, ← sqLen, ← sqLen, pyth, event_time, event_label]

private theorem broad_peak : Peak 1 (fun y => broad y) :=
  peak_exp width (by unfold width; fun_prop) (by intro y; unfold width; positivity)
    (by simp [width])

end

/-- N-th root of the thin Gaussian. -/
def root (s : ℝ) : ℝ := Real.exp ((-Real.pi * s^2) / N)

theorem root_pow (s : ℝ) : root s ^ N = bell s := by
  have := n_pos
  rw [root, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity), bell]

private theorem ideal (y : X 3) (s : ℝ) :
    value target y s = (broad y : ℂ) * root s := by
  have e : (-(freq*s)^2 / (4*Real.pi)) = (-Real.pi * s^2) / N := by
    have := n_pos
    rw [freq, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  simp only [value, gaussian_product, mul_left_comm _ (broad y : ℂ)]
  rw [integral_const_mul]
  congr 1
  have h := fourierIntegral_gaussian (b := Real.pi) (by simpa using Real.pi_pos) (freq*s : ℝ)
  rw [div_self (by exact_mod_cast Real.pi_ne_zero), Complex.one_cpow, one_mul] at h
  rw [root, ← e]
  simpa only [osc, bell, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow, ← mul_assoc] using h

theorem calibrate (hu : ∀ i : Fin 3, ordinary.Rapid (u i) 1)
    (he : ∀ i : Fin 3, ∀ x : ℋ (X 3), Cv (u i x - target i x) 0)
    (y : ℋ (X 3)) (s : ℋ ℝ) :
    Fades (Cv y 0) (wt s • value u y s) (wt s • (root s : ℂ)) := by
  have g (i : Fin 3) := Logic.gaussian_rapid (target i) (amp i) (Ev.all rfl)
  by_cases h : ordinary.Dom s 1
  · obtain ⟨_, c⟩ := h.exists_cv
    have d : Continuous root := by unfold root; fun_prop
    have r := (wt_cv c).smul (c.post d.continuousAt).ofReal
    have b := (broad_peak y).mul (Fades.full r r)
    simp only [one_mul, mul_smul_comm, ← ideal] at b
    refine b.change ?_
    simpa only [smul_sub, smul_zero] using (wt_cv c).smul (close hu g he y s)
  · refine .full (far hu h y) ?_
    simpa [ideal, broad, width] using far g h 0

end Pencil

/-! ## Thin bases -/

variable [Epoch]

def Mode.nominal (E : Mode) : Mode :=
  { E with v := 0, low := ⟨le_rfl, E.low.1.trans E.low.2⟩ }

namespace Thin
open Pencil
open Relay (model)

section
variable [Cur] (m : Thin) (i : ℕ)

/-- Normalized thin coordinate. -/
def arg (m : Thin) (y : X 3) : ℝ := (m.b * K.val ^ m.d) * y 2

def fuel (f : LF) (k : ℤ) (j : Fin 3) : Profile :=
  (m.base i).fuel ((m.base i).leaf [] j) f k

/-- Pared output profile (normalized). -/
def spark (f : LF) (k : ℤ) : Profile :=
  (m.base i).act [] f k (m.fuel i f k)

def goals (j : Fin 3) : Scalar :=
  (m.base i).goal ((m.base i).leaf [] j)

/-- Central comparison base profile. -/
def color (y : X 3) : ℂ := value (m.goals i) y (m.arg y)

omit [Epoch] in
theorem arg_sub (x y : X 3) : m.arg (x-y) = m.arg x - m.arg y := by
  simp [arg, mul_sub]

theorem scene : (m.base i).scene [] = model :=
  single_scene ..

theorem phase (p : X 4) :
    ((m.base i).phase []).eval p =
      (freq * m.arg (model.out.proj.mv p)) * (Real.sqrt 2 * (p 3 + p 0)) := by
  change (thinPhase _ _).eval p = _
  rw [Axle.out]
  simp [Quad4.eval, thinPhase, Fin.sum_univ_four, arg, freq, beat, Mat.bil, dotProduct]
  ring

theorem shift_phase (p : X 4) (z : X 3) (hz : z 2 = 0) (u r : ℝ) :
    ((m.base i).phase []).eval (p + r • event z u) -
      ((m.base i).phase []).eval p =
      r * ((freq * u) * m.arg ((m.base i).atRay [] p)) := by
  rw [phase, phase, Mat.mv_add, Mat.mv_smul, event_label, Job.atRay, scene]
  simp only [arg, Pi.add_apply, Pi.smul_apply, hz, smul_eq_mul, mul_zero, add_zero]
  linear_combination (freq * ((m.b * K.val ^ m.d) * (model.out.proj.mv p) 2)) * r *
    event_time z u

theorem as_value (x : Job.Trio)
    (he : (m.base i).gate.mismatch [] = ((m.base i).phase []).eval) (y : X 3) :
    (m.base i).ray [] x y =
      value ((m.base i).sample [] x) y (m.arg y) := by
  rw [Job.ray_eq, integral_affine _ Pencil.slope (-y 2/2) slope_pos.ne', value]
  have e : (m.base i).tx = straight := rfl
  rw [scene, e, straight_back]
  congr 1
  funext t
  rw [← event, Job.density, he, phase, event_time, event_label, e]
  simp only [Job.bundle, Job.atLeaf, scene, Pencil.product, leg, factor, osc,
    abs_of_pos slope_pos, Complex.real_smul]
  ring

end

structure Live (A : Audience) (E : Mode) (m : ℋ Thin) : Prop where
  b : Fixed m.b
  staged : Staged A m.plan
  scale : Ev (m.d = E.d)

namespace Live
open scoped EvRW Price
variable {A : Audience} {E : Mode} {m : ℋ Thin} (H : Live A E m)
include H

theorem nominal : Live A E.nominal m := ⟨H.b, H.staged, H.scale⟩

theorem size : K.Bd E.d (m.b * K.val ^ m.d) := by
  evrw [H.scale]
  simpa only [zero_add] using! H.b.bd.mul (K.pow_mag E.d).bd

theorem arg_bd {x : ℋ (X 3)} (h : K.Bd (-E.d) x) :
    K.Bd 0 (m.arg x) := by
  simpa only [add_neg_cancel] using! H.size.mul (h.coord 2)

variable {i : ℕ} (hi : i < N)
include hi

private theorem key : Job.Key A (m.base i) [] :=
  (H.staged.left.item (Finset.mem_range.mpr hi)).job.mono_key

private theorem pump (j : Fin 3) :
    Ev ((m.base i).leaf [] j ∈ (m.base i).pumps) :=
  (H.key hi).pumps j (by fin_cases j <;> exact Ev.all rfl)

variable [Ladder] [Shop] {f : ℋ LF}

private theorem goals_rapid (j : Fin 3) : ordinary.Rapid (m.goals i j) 1 :=
  ((H.key hi).power (H.pump hi j)).rapid

theorem calibrated (y : ℋ (X 3)) :
    Fades (Cv y 0) (wt (m.arg y) • m.color i y)
      (wt (m.arg y) • (root (m.arg y) : ℂ)) := by
  refine calibrate (H.goals_rapid hi) (fun j x => ?_) y _
  have t := ((H.key hi).power (H.pump hi j)).approx x
  fin_cases j <;> exact t

private theorem fuel_pure (hf : GoodLF E f) (k : ℋ ℤ) (j : Fin 3) :
    Pure E E.d ⟨(m.base i).src [] j, unit⟩ (m.fuel i f k j) (m.goals i j) := by
  have t := (H.key hi).pure (H.pump hi j) hf k unit
  simp only [unit, Mat.one_mv] at t
  exact t

private theorem ready (hf : GoodLF E f) (k : ℋ ℤ) :
    Job.Ready E E.d (m.base i) [] (m.fuel i f k) :=
  fun j => (H.fuel_pure hi hf k j).ball

theorem spark_pure (hf : GoodLF E f) (k : ℋ ℤ) :
    Pure E E.d ⟨m.port i, unit⟩ (m.spark i f k) (m.color i) := by
  let key := H.key hi
  have g : GlideRow E.d (m.base i).gate [] Relay.dt := by
    obtain ⟨_, p, q⟩ := (Quad4.bd_iff ..).mp (thinPhase_bd (H.scale.mono le_of_eq) H.b)
    exact (SlowPhase.of_quad E.dlo key.phase_eq p q).glideRow key.toValid.screen
  have s := key.base hf (Ev.all rfl) g k (H.ready hi hf k)
  have p := H.fuel_pure hi hf k
  refine (s.pure ⟨(p 0).neg, (p 1).neg⟩ unit).change ?_
  intro y
  have e := (Pencil.echo (fun j => (p j).ball.rapid_pos)
    (fun j => Relay.rapid_from_ordinary (H.goals_rapid hi j))
    (fun j x => by simpa only [unit, Mat.one_mv] using (p j).echo x) y (m.arg y)).err
  apply e.congr
  evt [key.phase_eq] with he
  rw [Pi.sub_apply, unit, Mat.one_mv, m.as_value i _ he]
  rfl

theorem spark_ball (hf : GoodLF E f) (k : ℋ ℤ) :
    Ball E E.d (m.port i) (m.spark i f k) :=
  (H.spark_pure hi hf k).ball

theorem deliver_spark (R : Performance E A) (k : ℋ ℤ) :
    Delivered R E.d (m.port i) (k+δ) (m.spark i R.r.lf k) := by
  let key := H.key hi
  refine ⟨H.spark_ball hi R.good _, key.settle_one R.plays key.mem Job.mono_only ?_⟩
  exact key.test (x := m.fuel i R.r.lf k) E.dtop ⟨0, H.pump hi 0⟩
    (fun j => key.seen (H.pump hi j) R k)

theorem sync_spark {P : Pairing E} {k k' : ℋ ℤ}
    (hs : Shift P k k') (hk : P.τ.has (Ep.mark (k+δ))) :
    K.Similar (m.spark i P.f k) (m.spark i P.g k') := by
  let key := H.key hi
  exact key.sync E.dtop hs hk (H.ready hi P.left k) (H.ready hi P.right k')
    (fun j => key.toArmed.sync (H.pump hi j) hs
      (Relay.has_pred hk (clock.mono fun c => c.legal.1)))

/-! ### Shifts: transverse (`flight_spark`) and along-ray (`flicker`) -/

private theorem feeds {T : Trail E} {d : ℋ (X 4)}
    (hd : Velocity T.kind E.v d) (k : ℋ ℤ) (j : Fin 3) :
    Flight T E.d ((m.base i).src [] j) ((m.base i).atLeaf [] j d)
      (fun t => m.fuel i (T.f t) k j) := by
  simp only [Job.atLeaf, scene]
  exact (H.key hi).flight (H.pump hi j) (hd.mv (K.const_bd _)) _

omit H hi [Ladder] [Shop] in
private theorem out (z : ℋ (X 3)) (u : ℋ ℝ) :
    Ev ((m.base i).tx.A.mv ((m.base i).atRay [] (event z u)) = z) := by
  evt []
  rw [Job.atRay, scene, event_label]
  exact Mat.one_mv _

theorem flight_spark {T : Trail E} {z : ℋ (X 3)}
    (hv : Velocity T.kind E.v z) (hz : Ev (z 2 = 0)) (k : ℋ ℤ) :
    Flight T E.d (m.port i) z (fun t => m.spark i (T.f t) k) := by
  have vd : Velocity T.kind E.v (event z 0) := by
    have e : Ev (event z 0 = model.out.lift.mv z) := by
      evt [hz]
      simp [event, Label.rayAt, hz]
    evrw [e]
    exact hv.mv (K.const_bd _)
  refine ⟨fun t ht => H.spark_ball hi (T.good t ht) k,
    (H.key hi).travels E.dtop vd (out _ _) ?_ k (H.feeds hi vd k)⟩
  evt [hz]
  intro p r
  simp only [shift_phase _ _ _ _ hz, Pi.zero_apply, mul_zero, zero_mul]

omit hi [Shop] in
private theorem stable : K.StableFreq m.arg := by
  refine ⟨fun _ hx => (H.size.mul (hx.coord 2)).modt, fun x y _ h => ?_⟩
  simp only [← arg_sub]
  exact (H.size.mul (h.bd.coord 2)).fine (by
    have : E.d < 0.25 := E.le.trans_lt (by price)
    linarith)

private theorem flicker (k : ℋ ℤ) (y : ℋ (X 3)) {u : ℋ ℝ} (hu : K.Fine 0 u) :
    K.Mode (fun t => t * ((freq*u)*m.arg y)) (fun _ => m.spark i 0 k y) := by
  have vd : K.Fine 0 (event 0 u) := by
    simp only [event, Label.rayAt, Mat.mv_zero, Pi.zero_apply, neg_zero, zero_div, add_zero, zero_add]
    simpa only [smul_eq_mul, sub_zero] using
      (hu.smul (K.const_bd Pencil.slope)).smul_bd (K.const_bd model.out.ray)
  have st : K.StableFreq (fun z => (freq*u)*m.arg z) :=
    H.stable.smul (by simpa only [neg_zero, zero_add] using (K.const_bd freq).mul hu.bd)
  let T := (GoodLF.zero E.nominal).trail .arc
  have ht := ((H.key hi).twist E.nominal.dtop vd st
    (Ev.all fun p t => shift_phase m i p 0 rfl u t) T.good T.plot k
    (fun t ht => H.nominal.ready hi (T.good t ht) k)
    (fun j => (H.nominal.feeds hi (T := T) (Velocity.arc vd) k j).travels)).vel (out _ _)
  have et := ht y
  have eq [Cur] : (m.base i).tx.back y = y := straight_back y
  simp only [eq, smul_zero, add_zero] at et
  exact et

/-- Exact localization (mod negligible) at nominal LF: shift the
event along the ray, imposing an oscillation on a constant curve. -/
theorem focused (k : ℋ ℤ) (y : ℋ (X 3)) (h : ¬ K.Bd 0 (m.arg y)) :
    K.Negl (m.spark i 0 k y) := by
  by_contra hy
  -- Small ray shift inducing a non-infinitesimal oscillation.
  have hu : K.Fine 0 (m.arg y)⁻¹ := by dominance only [h]
  exact (H.flicker hi k y hu).rigid_plain
    (.const_bd ((H.spark_ball hi (GoodLF.zero E) k).rapid.pays y))
    hy (by dominance only [h, freq_pos])

end Live
end Thin

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
