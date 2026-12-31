module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeDecoderProfiles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Boolean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Defs
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Scalar decoder references

Definitions used for comparison to programmed outputs.
See Cp4–5 (decoding), Vi (guards), Co (scalarization).

`leadReset` is the aligned leading scalar formula,
`seed` similarly for the output seeding the reset chain.
`exitTarget` is the result of following ideal stamps to
the final decoding masks, with **no lifts** (they will
be negligible here). `guardTarget` specializes this
to our marker bits.

Also `StampAPI`, some leading estimates and Lipschitz
properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Code

open Ultra Ultra.Budget Param CPU CPU.Spec MeasureTheory

/-- Properties used of a compactly truncated principal kernel
at aperture exponent σ. Its q-width scale is h^(1−σ);
we truncate at distance ≲ h^(-ι) times this. -/
structure RefKernel [Scale] (σ : Hy ℝ) (k : Hy Spec1) : Prop where
  cont : Ev (Continuous k)
  int : Ev (Integrable k)
  supp : Ev (∀ x, k x ≠ 0 → |x| ≤ hh ^ (1 - σ - 2*ι))
  mass : Ev (‖(∫ x, k x) - 1‖ ≤ hh ^ (2*ι))
  l1 : (∫ x, ‖k x‖) ≲[level 1300] 1
  lip : Ev (∀ x y, ‖k x - k y‖ ≤ hh ^ (-2*(1-σ) - 2*ι) * |x-y|)

structure Kernels where
  lift : Spec1
  r : Spec1
  s : Spec1
  f : Spec1

structure KernelOK [Scale] (K : Hy Kernels) : Prop where
  lift : RefKernel ((σI + σR)/2) K.lift
  r : RefKernel σR K.r
  s : RefKernel σS K.s
  f : RefKernel σF K.f

section
variable [UIdx] (y : ℕ)

def stampAt (m : ℕ) (q : ℝ) : ℝ :=
  stamp m (grid.wide y q) (grid.fine y q)

def tileValue (bits : ℤ → Bool) (q : ℝ) : ℂ :=
  if bits (grid.index y q) then 1 else 0

def stamped (m : ℕ) (bits : ℤ → Bool) (q : ℝ) : ℂ :=
  stampAt y m q * tileValue y bits q

def BitsFit (bits : ℤ → Bool) : Prop :=
  ∀ i, bits i = true → 0 ≤ i ∧ i < grid.count y

variable (K : Kernels)

def seed (f : Spec1) : Spec1 :=
  spread K.s fun q => stampAt y stampOrder q * abs4 (spread K.lift f q)

def leadReset (j : ℕ) (f : Spec1) : Spec1 :=
  spread K.s fun q =>
    let z := abs4 (spread K.lift f q)
    4/3 * (stampAt y (stampM j) q : ℂ)^12 * z - 1/3 * abs4 z

def leadExit (gain : ℂ) (f : Spec1) : Spec1 :=
  spread K.f fun q => gain * hetero (grid.fine y q) * abs4 (spread K.lift f q)

def exitTarget (gain : ℂ) (bits : ℤ → Bool) : Spec1 :=
  spread K.f fun q => gain * hetero (grid.fine y q) * stamped y finalM bits q

def guardTarget : Spec1 :=
  exitTarget y K (grid.guardGain finalM) (grid.guardBit y)

end

/-- Properties needed for Guard. We send an edge-marker pattern,
not a dithered guard waveform. Thus the reference guard shape is
defined by `exitTarget`; we only need its value ≃ 1 over the boot
regions and support narrow. -/
structure GuardOK [Scale] (y : Hy ℕ) (g : Hy Spec1) : Prop where
  rapid : Ev (Rapid g)
  bound (q : Hy ℝ) : ‖g q‖ ≲[level 1300] 1
  supp : Ev (∀ q, g q ≠ 0 →
    |(|q - 1|) - grid.radius (y+1)| ≤ 2 * grid.guardWidth y)
  one (q : Hy ℝ) (hq : Ev (|(|q - 1|) - grid.radius (y+1)| ≤ grid.guardWidth y / 2)) :
    ‖g q - 1‖ ≲[CPU.sub] hh ^ (2*ι)

class StampAPI : Prop where
  stamp_lip (m : ℕ) (t t' u u' : ℝ) :
    |stamp m t u - stamp m t' u'| ≤ 10 * m * (|t - t'| + |u - u'|)

  stampAt_lip [UIdx] (y m : ℕ) (q q' : ℝ) :
    |stampAt y m q - stampAt y m q'| ≤ 20 * m * (|q - q'| / grid.width y)

  stamped_lip [UIdx] (y m : ℕ) (hm : 0 < m) (bits : ℤ → Bool) (q q' : ℝ) :
    ‖stamped y m bits q - stamped y m bits q'‖ ≤ 20 * m * (|q - q'| / grid.width y)

  guard_ok [Cal.Device] [Cal.DeviceOK] [Scale] {y : Hy ℕ} {K : Hy Kernels}
      (hy : AliveYear y) (hK : KernelOK K) : GuardOK y (guardTarget y K)

  lifted_guard_ok [Cal.Device] [Cal.DeviceOK] [Scale] {y : Hy ℕ} {K : Hy Kernels}
      (hy : AliveYear y) (hK : KernelOK K) :
    GuardOK y (spread K.lift (guardTarget y K))

  /-- The weighted-bit invariant suffices to produce ideal stamped bits. -/
  seed_error [Cal.Device] [Cal.DeviceOK] [Scale] {y : Hy ℕ} {K : Hy Kernels}
      (hy : AliveYear y) (hK : KernelOK K)
      {f : Hy Spec1} {bits : Hy (ℤ → Bool)}
      (hf : Ev (Rapid f))
      (hfb : ∀ q : Hy ℝ, ‖f q‖ ≲[CPU.sub] 1)
      (hw : ∀ q : Hy ℝ,
        stampAt y 1 q * ‖f q - tileValue y bits q‖ ≲[CPU.sub] hh ^ ι)
      (q : Hy ℝ) :
      ‖seed y K f q - stamped y stampOrder bits q‖ ≲[CPU.sub] hh ^ ι

export StampAPI (stamp_lip stampAt_lip stamped_lip guard_ok lifted_guard_ok seed_error)

/-! ## Auxiliary kernel tools -/

/-- Bounded measurable signals. -/
structure MB (f : Spec1) : Prop where
  meas : Measurable f
  bounded : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Rapid.mb {f : Spec1} (hf : Rapid f) : MB f :=
  ⟨hf.meas, by simpa only [pow_zero, mul_one] using hf.decay 0⟩

namespace MB

variable {f g k : Spec1}

theorem const (c : ℂ) : MB (fun _ => c) :=
  ⟨measurable_const, _, fun _ => le_refl _⟩

theorem comp (hf : MB f) {h : ℝ → ℝ} (hh : Measurable h) : MB (fun x => f (h x)) := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact ⟨hf.meas.comp hh, C, fun x => hC _⟩

theorem zero : MB 0 := const 0

theorem add (hf : MB f) (hg : MB g) : MB (f+g) := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  exact ⟨hf.meas.add hg.meas, C + D, fun x => (norm_add_le ..).trans (add_le_add (hC x) (hD x))⟩

theorem mul (hf : MB f) (hg : MB g) : MB (f*g) := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  exact ⟨hf.meas.mul hg.meas, C * D, fun x => (norm_mul_le ..).trans
    (mul_le_mul (hC x) (hD x) (by positivity) ((norm_nonneg _).trans (hC x)))⟩

theorem smul (hf : MB f) (c : ℂ) : MB (c • f) := (const c).mul hf

theorem neg (hf : MB f) : MB (-f) := by simpa using hf.smul (-1)

theorem sub (hf : MB f) (hg : MB g) : MB (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem pow (hf : MB f) (n : ℕ) : MB (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact const _
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Spec1}
    (hf : ∀ i ∈ s, MB (f i)) : MB (∑ i ∈ s, f i) :=
  Finset.sum_induction _ MB (fun _ _ => add) zero hf

open scoped ComplexConjugate

theorem «conj» (hf : MB f) : MB (fun x => conj (f x)) := by
  obtain ⟨C,hC⟩ := hf.bounded
  refine ⟨Complex.continuous_conj.measurable.comp hf.meas, C, fun x => ?_⟩
  simpa only [Complex.norm_conj] using hC x

theorem abs4 (hf : MB f) : MB (fun x => abs4 (f x)) :=
  ((hf.mul hf).mul hf.conj).mul hf.conj

theorem rapid (hf : MB f) (r : ℝ) (h : ∀ x, f x ≠ 0 → |x| ≤ r) : Rapid f := by
  obtain ⟨C,hC⟩ := hf.bounded
  refine ⟨hf.meas, fun n => ⟨C*(1+|r|)^n, fun x => ?_⟩⟩
  have h0 := (norm_nonneg _).trans (hC x)
  by_cases e : f x = 0
  · rw [e, norm_zero, zero_mul]
    positivity
  exact mul_le_mul (hC x)
    (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl ((h x e).trans (le_abs_self _))) n) (by positivity) h0

theorem integrable (hf : MB f) (hk : Integrable k) (q : ℝ) :
    Integrable (fun x => k (q-x) * f x) := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact (hk.comp_sub_left q).mul_bdd hf.meas.aestronglyMeasurable (.of_forall hC)

end MB

section
variable {f g k : Spec1} {q : ℝ}

theorem spread_norm_le (hk : Integrable k) {C : ℝ}
    (h : ∀ x, k (q-x) ≠ 0 → ‖f x‖ ≤ C) :
    ‖spread k f q‖ ≤ (∫ x, ‖k x‖) * C := by
  rw [← integral_sub_left_eq_self (fun x => ‖k x‖) _ q, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hk.norm.comp_sub_left q).mul_const C) (.of_forall ?_)
  intro x
  rw [norm_mul]
  by_cases e : k (q-x) = 0
  · simp only [e, norm_zero, zero_mul, le_refl]
  exact mul_le_mul_of_nonneg_left (h x e) (norm_nonneg _)

theorem MB.spread (hf : MB f) (hm : Measurable k) (hk : Integrable k) : MB (spread k f) := by
  constructor
  · refine StronglyMeasurable.measurable (.integral_prod_right ?_)
    exact ((hm.comp (measurable_fst.sub measurable_snd)).mul
      (hf.meas.comp measurable_snd)).stronglyMeasurable
  · obtain ⟨C,hC⟩ := hf.bounded
    exact ⟨_, fun q => spread_norm_le hk (fun x _ => hC x)⟩

theorem spread_congr_at (h : ∀ x, k (q-x) ≠ 0 → f x = g x) :
    spread k f q = spread k g q := by
  unfold spread
  congr 1
  funext x
  by_cases e : k (q-x) = 0
  · rw [e, zero_mul, zero_mul]
  rw [h x e]

theorem spread_zero (k : Spec1) : spread k 0 = 0 := by
  funext q; simp [spread]

theorem spread_add (hk : Integrable k) (hf : MB f) (hg : MB g) :
    spread k (f+g) = spread k f + spread k g := by
  funext q
  simp only [spread, Pi.add_apply, mul_add]
  exact integral_add (hf.integrable hk q) (hg.integrable hk q)

theorem spread_sub (hk : Integrable k) (hf : MB f) (hg : MB g) :
    spread k (f-g) = spread k f - spread k g := by
  funext q
  simp only [spread, Pi.sub_apply, mul_sub]
  exact integral_sub (hf.integrable hk q) (hg.integrable hk q)

theorem spread_smul (k f : Spec1) (c : ℂ) :
    spread k (c • f) = c • spread k f := by
  funext q
  simp only [spread, Pi.smul_apply, mul_smul_comm, integral_smul]

theorem spread_const (k : Spec1) (c : ℂ) (q : ℝ) :
    spread k (fun _ => c) q = (∫ x, k x) * c := by
  rw [spread, integral_mul_const, integral_sub_left_eq_self]

end

theorem spread_bound {B : Budget} {k f : Hy Spec1} {q X : Hy ℝ}
    (hk : Ev (Integrable k)) (hl : (∫ x, ‖k x‖) ≲[B] 1)
    (h : ∀ x : Hy ℝ, Ev (k (q-x) ≠ 0) → ‖f x‖ ≲[B] X) :
    ‖spread k f q‖ ≲[B] X := by
  obtain ⟨C,hC,-,hu⟩ := B.uniform (fun x => k (q-x) ≠ 0) (fun x => ‖f x‖) (fun _ => X) h
  refine B.of_at (B.mul (B.bound_one.mp hl) hC) ?_
  filter_upwards [hk, hu] with i hk hu
  rw [mul_assoc, abs_norm]
  exact spread_norm_le hk (fun x hx => (le_abs_self _).trans (hu x hx))

namespace RefKernel
variable [Scale] {σ : Hy ℝ} {k f : Hy Spec1}
         {B : Budget} {q X : Hy ℝ} {c : Hy ℂ}

theorem bound (K : RefKernel σ k) (hB : level 1300 ≤ B)
    (h : ∀ x : Hy ℝ, Ev (k (q-x) ≠ 0) → ‖f x‖ ≲[B] X) :
    ‖spread k f q‖ ≲[B] X :=
  spread_bound K.int (K.l1.mono hB) h

theorem near (K : RefKernel σ k) (hB : level 1300 ≤ B) (hf : Ev (MB f))
    (h : ∀ x : Hy ℝ, Ev (k (q-x) ≠ 0) → ‖f x - c‖ ≲[B] X)
    (hc : hh ^ (2*ι) * ‖c‖ ≲[B] X) :
    ‖spread k f q - c‖ ≲[B] X := by
  have s : ‖spread k (fun x => f x - c) q‖ ≲[B] X := K.bound hB h
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (s.add hc)
  filter_upwards [K.int, K.mass, hf] with i hk hm hf
  have he := congrFun (spread_sub hk hf (MB.const c)) q
  rw [Pi.sub_apply, spread_const] at he
  calc
    _ ≤ ‖spread k f q - (∫ x, k x) * c‖ + ‖(∫ x, k x) * c - c‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ = ‖spread k (fun x => f x - c) q‖ + ‖(∫ x, k x)-1‖ * ‖c‖ := by
      rw [← he, ← sub_one_mul, norm_mul]
      rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem weighted (K : RefKernel σ k) (hB : level 1300 ≤ B) (hf : Ev (MB f)) {w : Hy ℝ}
    (h : ∀ x : Hy ℝ, Ev (k (q-x) ≠ 0) → w * ‖f x - c‖ ≲[B] X)
    (hc : hh ^ (2*ι) * (w * ‖c‖) ≲[B] X) :
    w * ‖spread k f q - c‖ ≲[B] X := by
  have hs : ‖spread k ((w : ℂ) • f) q - (w : ℂ) • c‖ ≲[B] X := by
    refine K.near hB (hf.mono fun hf => hf.smul _) (fun x hx => ?_) ?_
    · refine (.of_abs_le (.of_forall ?_) : _ ≲[B] w * ‖f x - c‖).trans (h x hx)
      intro
      rw [Pi.smul_apply, ← smul_sub, abs_norm, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_norm]
    · refine Budget.Bound.trans (.of_abs_le (.of_forall ?_)) hc
      intro
      rw [abs_mul, abs_mul _ (w * _), abs_mul w, abs_norm, abs_norm,
        norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine Budget.Bound.trans (.of_abs_le (.of_forall ?_)) hs
  intro
  rw [spread_smul, Pi.smul_apply, ← smul_sub, abs_mul, abs_norm, abs_norm,
    norm_smul, Complex.norm_real, Real.norm_eq_abs]

end RefKernel
end Code

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
