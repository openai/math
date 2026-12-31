module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicEnvelope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Axial smoothing on the central scalar

Producing the pre- and post-smoothers of `Central`. This file gives
an abstract recipe. See Stage for the kernels from the circuit
(and comparison to actual signals); Smooth for assembly.

* `Axial`: one blur integral with conjugation. `Axial.Good` kernel
  conditions for its axis and width. `compare` with Gaussian blur
  on even very rough inputs (ordinary calibration); `absorb` a
  fine shift in the new axial direction (power-scale smoothing);
  `loc` for literal locality.
* `Softener`: blur in all three directions; reconstruct to get
  genuine symbol estimates; conjugate back and mask. Main result is
  `Softener.Good.spec`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open Scale
open Ep (K)
open MeasureTheory
open scoped ComplexConjugate

/-! ## Kernel operator -/

/-- One axis of a central smoothing pass. At each logical output point, integrate a
kernel against conjugated input along that axis. -/
structure Axial where
  i : Fin 3
  w : ℝ
  ker : X 3 → ℝ → ℂ

namespace Axial
open scoped Dominance

section

variable (a : Axial)

def point (x : X 3) (t : ℝ) := x + (a.w * t) • axis (X 3) a.i

def density (f : Scalar) (x : X 3) (t : ℝ) :=
  a.ker x t * conj (f (a.point x t))

/-- Algebraic totalization keeps op conjugate-linear even
outside the integrable case. -/
def op (f : Scalar) : Scalar := fun x => FIO.integralLin volume (a.density f x)

theorem op_add (f g : Scalar) : a.op (f + g) = a.op f + a.op g := by
  funext x
  simp only [op, Pi.add_apply]
  rw [← map_add]
  congr 1
  funext t
  simp only [Pi.add_apply, density, map_add, mul_add]

theorem op_smul (z : ℂ) (f : Scalar) : a.op (z • f) = conj z • a.op f := by
  funext x
  simp only [op, Pi.smul_apply]
  rw [← map_smul]
  congr 1
  funext t
  simp only [Pi.smul_apply, density, smul_eq_mul, map_mul]
  exact mul_left_comm ..

def ideal (i : Fin 3) (w : ℝ) : Axial :=
  ⟨i, w, fun _ t => bell t⟩

/-- Continuous with uniform bound b. -/
structure C (b : ℝ) (f : Scalar) : Prop where
  cont : Continuous f
  le (x : X 3) : ‖f x‖ ≤ b

theorem C.nonneg {b : ℝ} {f : Scalar} (h : C b f) : 0 ≤ b :=
  (norm_nonneg _).trans (h.le 0)

/-- Kernel norm has an integrable envelope of mass at most m. -/
def Norm (a : Axial) (m : ℝ) :=
  Continuous (Function.uncurry a.ker) ∧
  ∃ g : ℝ → ℝ, Integrable g volume ∧ (∀ x t, ‖a.ker x t‖ ≤ g t) ∧
    (∫ t, g t) ≤ m

namespace Norm
variable {a} {m b : ℝ} {f : Scalar}

theorem cont (h : a.Norm m) (hf : C b f) (x : X 3) : Continuous (a.density f x) :=
  (h.1.comp (continuous_const.prodMk continuous_id)).mul
    (hf.cont.comp (by unfold point; fun_prop : Continuous (a.point x))).star

theorem envelope {g : ℝ → ℝ} (hl : ∀ x t, ‖a.ker x t‖ ≤ g t) (hf : C b f) (x : X 3) (t : ℝ) :
    ‖a.density f x t‖ ≤ g t * b := by
  rw [density, norm_mul, Complex.norm_conj]
  exact mul_le_mul (hl x t) (hf.le _) (norm_nonneg _) ((norm_nonneg _).trans (hl x t))

theorem int (h : a.Norm m) (hf : C b f) (x : X 3) : Integrable (a.density f x) := by
  obtain ⟨g, hi, hl, _⟩ := h.2
  exact (hi.mul_const b).mono' (h.cont hf x).aestronglyMeasurable (.of_forall (envelope hl hf x))

theorem eq (h : a.Norm m) (hf : C b f) (x : X 3) :
    a.op f x = ∫ t, a.density f x t :=
  FIO.integralLin_eq (h.int hf x)

/-- The usual operator bound on bounded continuous functions. -/
theorem bound (h : a.Norm m) (hf : C b f) : C (m*b) (a.op f) := by
  obtain ⟨g, hi, hl, hm⟩ := h.2
  constructor
  · rw [funext (h.eq hf)]
    refine continuous_of_dominated (fun x => (h.int hf x).1)
      (fun x => .of_forall (envelope hl hf x)) (hi.mul_const b) (.of_forall fun t => ?_)
    exact (h.1.comp (continuous_id.prodMk continuous_const)).mul
      (hf.cont.comp (by unfold point; fun_prop : Continuous fun x => a.point x t)).star
  · intro x
    rw [h.eq hf]
    refine (norm_integral_le_of_norm_le (hi.mul_const b) (.of_forall (envelope hl hf x))).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hm hf.nonneg

end Norm

theorem norm_ideal (i : Fin 3) (w : ℝ) : (ideal i w).Norm 1.1 := by
  refine ⟨Complex.continuous_ofReal.comp (bell_cont.comp continuous_snd),
    bell, bell_int, fun x t => ?_, bell_mass.le.trans (by norm_num)⟩
  change ‖(bell t : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_of_nonneg (bell_pos t).le]

theorem blur_conj (i : Fin 3) (w : ℝ) (f : Scalar) (x : X 3) :
    axisBlur w i (fun y => conj (f y)) x = conj (axisBlur w i f x) := by
  rw [axisBlur, axisBlur, ← integral_conj]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

theorem op_ideal (i : Fin 3) (w : ℝ) {b : ℝ} {f : Scalar} (hf : C b f) (x : X 3) :
    (ideal i w).op f x = conj (axisBlur w i f x) := by
  rw [(norm_ideal i w).eq hf, ← blur_conj, axisBlur]
  simp only [Complex.real_smul]
  rfl

end

/-! ## Calibration of one axial kernel -/

/-- Domain for smoothing: continuous with subpower bound, no
cap assumed. -/
structure Soft (f : ℋ Scalar) : Prop where
  cont : Ev (Continuous f)
  bd (x : ℋ (X 3)) : K.Bd 0 (f x)

/-- Arc test along translates in direction v. -/
def Trace (f : ℋ Scalar) (v : ℋ (X 3)) : Prop :=
  ∀ x : ℋ (X 3), K.Plot .arc (fun t => f (x + t • v))

/-- Operating at **ordinary** cost b: f and g are matched near
the origin. Neither needs e.g. equicontinuity. -/
structure Coupled (b : ℝ) (f g : ℋ Scalar) : Prop where
  left : Ev (C b f)
  right : Ev (C b g)
  near (x : ℋ (X 3)) : Cv x 0 → Cv (f x - g x) 0

/-- Interface for the kernel. Supported literally in a subpower
window in t; has a weighted limiting Gaussian envelope, calibrated
near x = 0 for finite t; passes arc tests fine in both arguments. -/
structure Good (a : ℋ Axial) (d : ℝ) (i : Fin 3) : Prop where
  pos : 0 < d
  index : Ev (a.i = i)
  width : Ev (a.w = K.val ^ (-d))
  support : ∃ r : ℋ ℝ, Ev (0 ≤ r) ∧ K.Bd 0 r ∧ Ev (∀ x t, r < |t| → a.ker x t = 0)
  cont : Ev (Continuous (Function.uncurry a.ker))
  calibration (x : ℋ (X 3)) (t : ℋ ℝ) :
    Fades (Cv x 0 ∧ ordinary.Dom t 1) (wt t • a.ker x t) (wt t • (bell t : ℂ))
  trace {v : ℋ (X 3)} {u : ℋ ℝ} : K.Fine d v → K.Fine 0 u →
    ∀ (x : ℋ (X 3)) (t : ℋ ℝ), K.Plot .arc (fun r => a.ker (x + r • v) (t + r • u))

variable {a : ℋ Axial} {d : ℝ} {i : Fin 3} {f g : ℋ Scalar}

theorem Soft.uniform (hf : Soft f) (c : ℝ) (hc : 0 < c) : Ev (C (K.val ^ c) f) := by
  have H : Ev (∀ x, ‖f x‖ ≤ K.val ^ c) := Ev.forall_iff.mpr fun x => hf.bd x c hc
  evt [hf.cont, H] with hc hb
  exact ⟨hc, hb⟩

theorem Soft.zero (hf : Soft f) : Trace f 0 := by
  intro x
  simp only [smul_zero, add_zero]
  exact .const_bd (hf.bd x)

theorem point_limit {b : ℝ} (hb : Ev (C b f)) (x : ℋ (X 3)) : ∃ z, Cv (f x) z := by
  apply Gauge.Dom.exists_cv
  have : Ev (‖f x‖ ≤ b) := hb.mono fun h => h.le x
  dominance only [this]

theorem soft {b : ℝ} (hf : Ev (C b f)) : Soft f where
  cont := hf.mono C.cont
  bd x := bd_fin (point_limit hf x).choose_spec.dom

namespace Good
open scoped EvRW

variable (h : Good a d i)
include h

/-- The envelope error is infinitesimal with a summable weight. -/
theorem envelope {ε : ℝ} (hε : 0 < ε) :
    Ev (∀ x t, ‖a.ker x t‖ ≤ bell t + ε * (wt t)⁻¹) := by
  refine Ev.forall_iff.mpr fun x => Ev.forall_iff.mpr fun t => ?_
  evt [(h.calibration x t).bound hε] with step
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (wt_pos _).le,
    Complex.norm_real, Real.norm_of_nonneg (bell_pos _).le, ← mul_sub] at step
  rw [← sub_le_iff_le_add', ← div_eq_mul_inv, le_div_iff₀' (wt_pos _)]
  exact step

/-- Enforce a little slack above mass one. -/
theorem norm : Ev (a.Norm 1.1) := by
  obtain ⟨ε, he, he'⟩ := Wt.exists_eps (by norm_num : (0 : ℝ) < 1.1 - 1)
  evt [h.cont, h.envelope he] with hc hl
  refine ⟨hc, _, bell_int.add (Wt.int_inv.const_mul ε), hl, ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add bell_int (Wt.int_inv.const_mul ε), bell_mass, integral_const_mul]
  exact (lt_sub_iff_add_lt'.mp he').le

theorem op (hf : Soft f) : Soft (a.op f) where
  cont := by
    evt [hf.uniform 1 one_pos, h.norm] with hh hn
    exact (hn.bound hh).cont
  bd x := by
    intro c hc
    have e : Ev (‖a.op f x‖ ≤ 1.1 * K.val ^ (c/2)) := by
      evt [hf.uniform (c/2) (by positivity), h.norm] with hh hn
      exact (hn.bound hh).le x
    dominance only [e, hc]

theorem eq (hf : Soft f) : Ev (∀ x, a.op f x = ∫ t, a.density f x t) := by
  evt [hf.uniform 1 one_pos, h.norm] with hh hn
  exact hn.eq hh

theorem continuous (hf : Soft f) : Ev (∀ x, Continuous (a.density f x)) := by
  evt [hf.uniform 1 one_pos, h.norm] with hh hn
  exact hn.cont hh

variable {b : ℝ}

private theorem point_small {x : ℋ (X 3)} {t : ℋ ℝ} (hx : Cv x 0) (ht : ordinary.Dom t 1) :
    Cv (a.point x t) 0 := by
  obtain ⟨_, hs⟩ := ht.exists_cv
  have hw := (K.pow_mag _).bd.cv_of_neg (neg_neg_of_pos h.pos)
  unfold point
  evrw [h.width, h.index]
  simpa only [zero_mul, zero_smul, add_zero] using
    hx.add ((hw.mul hs).smul (cv_const (a := axis (X 3) i)))

/-- At an infinitesimal x, the weighted densities match in the
limit for every t: for finite t the input point is still infinitesimal,
for infinite t both weighted kernels die. -/
private theorem focused (c : Coupled b f g)
    {x : ℋ (X 3)} (hx : Cv x 0) (t : ℋ ℝ) :
    Fades True (wt t • a.density f x t) (wt t • (ideal a.i a.w).density g x t) := by
  simp only [density, ← smul_mul_assoc]
  have e := h.calibration x t
  obtain ⟨_, hw⟩ := point_limit c.right (a.point x t)
  by_cases ht : ordinary.Dom t 1
  · have u := (Fades.full (p := True) hw hw).change (c.near _ (h.point_small hx ht))
    exact (e.mono (fun _ => ⟨hx, ht⟩)).mul u.conj
  · obtain ⟨z, _, hk, hb, hz, _⟩ := e
    cases tendsto_nhds_unique hb (bell_far ht)
    have : z = 0 := by simpa using hz
    subst z
    obtain ⟨_, hv⟩ := point_limit c.left (a.point x t)
    refine Fades.full (hk.mul hv.star) ?_
    simpa only [zero_mul] using! hb.mul hw.star

/-- Hence if the inputs match near zero, so do output and
conjugated Gaussian axis blur respectively. Here it matters
that they read the *same* input point. -/
theorem compare (c : Coupled b f g) :
    Coupled (1.1*b) (a.op f) (fun x => conj (axisBlur (K.val ^ (-d)) i g x)) where
  left := by
    evt [c.left, h.norm] with hf hn
    exact hn.bound hf
  right := by
    evt [c.right] with hg
    rw [← funext (op_ideal _ _ hg)]
    exact (norm_ideal ..).bound hg
  near x hx := by
    have hl := (h.continuous (soft c.left)).mono fun e => e x
    have hr := c.right.mono fun e => (norm_ideal a.i a.w).cont e x
    refine Cv.congr_ev (Wt.close hl hr (h.focused c hx)) ?_
    evt [h.eq (soft c.left), c.right, h.width, h.index] with he hg hw hi
    rw [he, ← (norm_ideal ..).eq hg, op_ideal _ _ hg, hi, hw]

/-! ## Absorbing an axial shift -/

/-- Keep the same quadratic-weight budget during Fine motion:
off the subpower window we don't mind the weight, since the
kernel stays zero. -/
private theorem trace_weight {v : ℋ (X 3)} {u : ℋ ℝ}
    (hv : K.Fine d v) (hu : K.Fine 0 u)
    (x : ℋ (X 3)) (t : ℋ ℝ) :
    K.Plot .arc (fun r => wt t • a.ker (x + r • v) (t + r • u)) := by
  by_cases ht : K.Bd 0 t
  · exact (Plot.const_bd (wt_bd ht)).smul (h.trace hv hu x t)
  refine Plot.zero.congr fun r hr => ?_
  obtain ⟨s, _, hb, hs⟩ := h.support
  have e : Ev (s < |t + r • u|) := by dominance only [hb, ht, hr.bd, hu]
  evt [e, hs]
  rw [hs _ _ e, smul_zero]

omit h in
theorem axis_fine {u : ℋ ℝ} (hu : K.Fine d u) (i : Fin 3) :
    K.Fine d (u • axis (X 3) i) :=
  (hu.smul_bd (K.const_bd _)).mono (sub_zero _).ge

/-- A Fine shift along the axis is absorbed solely on the new kernel,
by a change of integration variable. -/
theorem absorb {v : ℋ (X 3)} {b : ℋ ℝ} (hv : K.Fine d v) (hb : K.Fine d b)
    (hf : Soft f) (ht : Trace f v) :
    Trace (a.op f) (v + b • axis (X 3) i) := by
  -- Velocity z at output. Velocity u of integration variable
  -- so that the input point moves with velocity v (see `move`).
  let z : ℋ (X 3) := v + b • axis (X 3) i
  let u : ℋ ℝ := -b * K.val ^ d
  have hz : K.Fine d z := hv.add (axis_fine hb i)
  have hu : K.Fine 0 u := (hb.neg.smul_bd (K.pow_mag d).bd).mono (sub_self d).ge
  have cancel : Ev (a.w * u = -b) := by
    evt [h.width] with hw
    rw [hw]
    unfold u
    rw [mul_left_comm, ← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero, mul_one]
  intro x
  -- Use the plot integral criterion on the shifted integral.
  let g : ℋ (ℝ → ℝ → ℂ) := fun r t => a.density f (x + r • z) (t + r • u)
  suffices K.Plot .arc (fun r => ∫ t, g r t) by
    refine this.congr fun r _ => ?_
    evt [h.eq hf] with he
    rw [he]
    exact integral_add_right_eq_self (a.density f _) (r • u)
  refine plot_integral_density (f := g) Wt.positive
    (.all Wt.int_inv) (K.const_bd _).modt ?_ ?_
  · intro r _
    evt [hf.uniform 1 one_pos, h.norm] with hf hn
    exact (measurePreserving_add_right volume (r • u)).integrable_comp_of_integrable
      (hn.int hf _)
  intro t
  simp only [inv_inv]
  -- At each t: weighted kernel plot times input plot.
  have pk := h.trace_weight hz hu x t
  refine (pk.mul (ht (a.point x t)).conj).congr fun r _ => ?_
  evt [cancel, h.index] with cancel hi
  have move : a.point (x + r • z) (t + r • u) = a.point x t + r • v := by
    unfold point z
    rw [hi, smul_eq_mul, mul_add, mul_left_comm a.w r, cancel]
    module
  unfold g
  rw [density, move, smul_mul_assoc]

end Good

/-! ## Literal locality -/

/-- Literal locality at width exponent d. -/
def Local (d : ℝ) (L : ℋ (Scalar → Scalar)) :=
  ∃ r : ℋ ℝ, Ev (0 ≤ r) ∧ K.Bd (-d) r ∧ Ev (∀ (f g : Scalar) x,
    (∀ y, dist y x ≤ r → f y = g y) → L f x = L g x)

theorem Local.comp {L M : ℋ (Scalar → Scalar)} (l : Local d L) (m : Local d M) :
    Local d (fun f => L (M f)) := by
  obtain ⟨r, hr, br, er⟩ := l
  obtain ⟨s, hs, bs, es⟩ := m
  refine ⟨s + r, ?_, bs.add br, ?_⟩
  · evt [hr, hs]; exact add_nonneg hs hr
  evt [er, es]
  intro f g x he
  refine er _ _ _ fun y hy => es _ _ _ fun z hz => he z ?_
  exact (dist_triangle _ y _).trans (add_le_add hz hy)

theorem Good.loc (h : Good a d i) : Local d a.op := by
  obtain ⟨r, hr, hb, he⟩ := h.support
  refine ⟨(K.val ^ (-d) * r) * ‖axis (X 3) i‖, ?_, ?_, ?_⟩
  · evt [hr]; exact mul_nonneg (mul_nonneg (Real.rpow_nonneg K.pos.le _) hr) (norm_nonneg _)
  · exact (((K.pow_mag _).bd.mul hb).mul (K.const_bd _)).mono (by simp)
  evt [he, h.index, h.width] with he hi hw
  intro f g x eq
  apply congrArg (FIO.integralLin volume)
  funext t
  unfold density
  rcases le_or_gt |t| r with ht | ht
  · rw [eq]
    rw [point, dist_eq_norm, add_sub_cancel_left, norm_smul, hi, hw, norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg K.pos.le _)) (norm_nonneg _)
  rw [he _ _ ht, zero_mul, zero_mul]

end Axial

/-! ## Three axes give a central smoother -/

theorem fine_coord {d : ℝ} {v : ℋ (X 3)} (h : K.Fine d v) (i : Fin 3) :
    K.Fine d (v i) :=
  h.mono_left (.all (norm_le_pi_norm _ _))

theorem fine_component {d : ℝ} {v : ℋ (X 3)} (h : K.Fine d v) (i : Fin 3) :
    K.Fine d (v i • axis (X 3) i) :=
  Axial.Good.axis_fine (fine_coord h i) i

theorem three_components (v : X 3) :
    0 + v 2 • axis (X 3) 2 + v 0 • axis (X 3) 0 + v 1 • axis (X 3) 1 = v := by
  have e : ∑ i, v i • axis (X 3) i = v := Axes.expansion v
  rw [zero_add, add_assoc, add_comm]
  simpa only [Fin.sum_univ_three] using e

/-- Package for producing one smoother. -/
structure Softener where
  a : Axial
  b : Axial
  c : Axial
  mask : Scalar

namespace Softener
open Axial

section
variable (s : Softener)

def raw (f : Scalar) := s.c.op (s.b.op (s.a.op f))

/-- Universal reconstruction after the third axis (negligible
change on the intended domain). Thus even using merely continuous
kernels we achieve symbol estimates. Apply final mask *after*
this, to also ensure rapid decay. -/
def central [Cur] : Scalar →ₗ[ℂ] Scalar where
  toFun f x := s.mask x * conj (K.recon (s.raw f) x)
  map_add' f g := by
    funext x
    simp only [raw, op_add, recon_add, Pi.add_apply, map_add, mul_add]
  map_smul' z f := by
    funext x
    simp only [raw, op_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    have map (z' : ℂ) (g : Scalar) :
        K.recon (z' • g) x = z' * K.recon g x :=
      congrFun (K.recon_map g (ContinuousLinearMap.lsmul ℝ ℂ z')) x
    rw [map, map_mul, starRingEnd_self_apply, starRingEnd_self_apply, mul_left_comm]

end

structure Good (s : ℋ Softener) (d : ℝ) : Prop where
  le : d < 10000
  a : Axial.Good s.a d 2
  b : Axial.Good s.b d 0
  c : Axial.Good s.c d 1
  mask : Cal 1 s.mask

namespace Good
variable {s : ℋ Softener} {d : ℝ} {f : ℋ Scalar}
variable (G : Good s d)
include G

/-- Fine shifts absorbed successively. -/
theorem trace (hf : Soft f) {v : ℋ (X 3)} (hv : K.Fine d v) : Trace (s.raw f) v := by
  have v₁ := Fine.zero.add (fine_component hv 2)
  have v₂ := v₁.add (fine_component hv 0)
  have h₁ := G.a.absorb Fine.zero (fine_coord hv 2) hf hf.zero
  have h₂ := G.b.absorb v₁ (fine_coord hv 0) (G.a.op hf) h₁
  have h₃ := G.c.absorb v₂ (fine_coord hv 1) (G.b.op (G.a.op hf)) h₂
  simpa only [raw, three_components] using h₃

theorem recon (hf : Soft f) (x : ℋ (X 3)) :
    K.Sym d 0 (K.recon (s.raw f)) x ∧ K.Negl (K.recon (s.raw f) x - s.raw f x) :=
  recon_of_plot G.le (fun y _ => (G.c.op (G.b.op (G.a.op hf))).bd y)
    (fun y _ _ hv => G.trace hf hv y)

theorem smooth (hf : Soft f) : K.Rapid d 0 (s.central f) := by
  have h : (View.all K (X 3)).Band 0 d 0 (K.recon (s.raw f)) := by
    rw [band_all_iff_sym, max_eq_left G.a.pos.le]
    exact fun x => (G.recon hf x).1
  have hm := G.mask.rapid.mono G.a.pos.le le_rfl
  exact .of_decay fun n => ((hm.decay n).mul_right h.star).mono le_rfl le_rfl (add_zero _).le

theorem loc : Local d s.central := by
  have post : Local d (fun f x => s.mask x * conj (K.recon f x)) := by
    refine ⟨K.val ^ (-10000 : ℝ), .all (Real.rpow_nonneg K.pos.le _),
      (K.pow_mag _).bd.mono (neg_le_neg G.le.le), ?_⟩
    evt []
    intro f g x h
    rw [K.recon_congr h]
  exact post.comp (G.c.loc.comp (G.b.loc.comp G.a.loc))

variable {b : ℝ}

theorem calibration (hf : Ev (C b f)) :
    Coupled (1.1 * (1.1 * (1.1 * b))) (s.raw f)
      (fun x => conj (gauss (K.val ^ (-d)) f x)) := by
  have refl : Coupled b f f :=
    ⟨hf, hf, fun x _ => by simp only [sub_self]; exact cv_const⟩
  have step := G.b.compare (G.a.compare refl)
  simp only [blur_conj, starRingEnd_self_apply] at step
  exact G.c.compare step

/-- At ordinary cost, restoration just conjugates the raw
answer and possibly fades it away from center (magnitude
comparison only). -/
theorem restoration (hf : Ev (C b f)) (x : ℋ (X 3)) :
    Fades (Cv x 0) (s.central f x) (conj (s.raw f x)) := by
  obtain ⟨_, hv⟩ := point_limit (G.calibration hf).left x
  have he := ((G.recon (soft hf) x).2 (-1)).cv_of_neg (by norm_num)
  have g := (G.mask.peak x).mul ((Fades.full hv hv).change he).conj
  simp only [one_mul] at g
  exact g

theorem unit (hf : Ev (C 1 f)) (x : ℋ (X 3)) : Ev (‖s.central f x‖ ≤ 2) := by
  evt [(G.calibration hf).left,
       (G.restoration hf x).bound (by norm_num : (0 : ℝ) < 0.1)] with h hl
  rw [Complex.norm_conj] at hl
  exact (sub_le_iff_le_add.mp hl).trans
    ((add_le_add le_rfl (h.le x)).trans (by norm_num))

/-- Global bound follows by scaling from the unit ball (where
the reconstruction error was harmless). -/
theorem bound : Ev (∀ (f : Scalar) (b : ℝ), Continuous f → (∀ x, ‖f x‖ ≤ b) →
    ∀ x, ‖s.central f x‖ ≤ 2*b) := by
  have H : Ev (∀ f, C 1 f → ∀ x, ‖s.central f x‖ ≤ 2) :=
    Ev.forall_iff.mpr fun f => Ev.imp_iff.mpr fun hf => Ev.forall_iff.mpr (G.unit hf)
  evt [H]
  intro f b hc hb x
  rcases ((norm_nonneg _).trans (hb x)).eq_or_lt with h | h
  · subst b
    have : f = 0 := funext fun y => norm_le_zero_iff.mp (hb y)
    rw [this, map_zero, Pi.zero_apply, norm_zero, mul_zero]
  let z := ((b⁻¹ : ℝ) : ℂ)
  have q (w : ℂ) : ‖z • w‖ = b⁻¹ * ‖w‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ b⁻¹)]
  have h' : C 1 (z • f) := by
    refine ⟨continuous_const.smul hc, fun y => ?_⟩
    rw [Pi.smul_apply, q, inv_mul_le_iff₀ h, mul_one]
    exact hb y
  have l := H _ h' x
  rw [map_smul, Pi.smul_apply, q, inv_mul_le_iff₀ h, mul_comm b] at l
  exact l

/-- The package produces a central smoother. -/
theorem spec : Central.Smoother d s.central where
  smooth f hc hp := G.smooth ⟨hc, fun x => (hp x).mono neg_zero.le⟩
  reach := G.loc
  bound := G.bound
  near x f hx hc hb := by
    obtain ⟨b, hb⟩ := hb
    have hf : Ev (C b f) := by
      evt [hc, hb]
      exact ⟨hc, hb⟩
    obtain ⟨_, hu, hv⟩ := (G.restoration hf x).focus hx
    simpa only [← starRingEnd_apply, map_sub, starRingEnd_self_apply, sub_add_sub_cancel,
      sub_self, map_zero, add_zero] using (hu.sub hv).add ((G.calibration hf).near x hx).star

end Good
end Softener

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
