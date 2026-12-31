module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Table
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Local
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Spectral estimates

API for the analytic estimates used in the spectral CPU (Cm, Ve). The contract
is `SpecTheory`. Typically use `[SpecTheory] [Scale] [Fact Scale.Ok]`.

* Compactified masks (`Shell`) form a graded algebra. Their decay incl.
  derivatives is retained exactly through applications of the derivative.
* This gives convolution kernels (`Wash`) with controlled polynomial
  moments also on sufficiently many derivatives. We specify bounds
  including those needed for the printer (cf. Cp).
* Band containment with tails (`Band`) is preserved through wire
  instructions, proving `play` bounds without frequency accumulation.
  Unlike a latch argument, this needs no contractive constant in L¹.
* As throughout this development these are wavelength-window bounds, no
  fading weights. Local rules support external inductions in schedule proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.LocalTactic

open Ultra Param MeasureTheory
open scoped ContDiff

/-! ## Locality rules -/

attribute [mk_iff band_iff] Band
attribute [mk_iff shell_iff] Shell
attribute [mk_iff wash_iff] Wash
attribute [mk_iff waveOK_iff] WaveOK
attribute [mk_iff apertureOK_iff] ApertureOK
attribute [mk_iff frameOK_iff] FrameOK

@[local_rule] theorem bandLocal : Local YY (fun z : Hy (ℝ × ℝ × Spec1) =>
    @Band ⟨z.1⟩ z.2.1 z.2.2) := by
  simp only [band_iff]
  show_local

@[local_rule] theorem edgeLocal : Local YY (fun z : Hy (ℝ × ℝ × Spec1) =>
    @Edge ⟨z.1⟩ z.2.1 z.2.2) := by
  show_local

@[local_rule] theorem shellLocal : Local YY (fun z : Hy (ℝ × ℕ × ℝ × Mask) =>
    @Shell ⟨z.1⟩ z.2.1 z.2.2.1 z.2.2.2) := by
  simp only [shell_iff]
  show_local

@[local_rule] theorem washLocal : Local YY (fun z : Hy (ℝ × ℝ × ℕ × ℝ × Spec1) =>
    @Wash ⟨z.1⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  simp only [wash_iff]
  show_local

@[local_rule] theorem waveOKLocal : Local YY (fun z : Hy (ℝ × ℝ) =>
    @WaveOK ⟨z.1⟩ z.2) := by
  simp only [waveOK_iff]
  show_local

@[local_rule] theorem apertureOKLocal : Local YY (fun z : Hy (ℝ × ℝ) =>
    @ApertureOK ⟨z.1⟩ z.2) := by
  simp only [apertureOK_iff]
  show_local

@[local_rule] theorem frameOKLocal : Local YY (fun z : Hy (ℝ × Frame) =>
    @FrameOK ⟨z.1⟩ z.2) := by
  simp only [frameOK_iff]
  show_local

@[local_rule] theorem signalOKLocal : Local YY (fun z : Hy (ℝ × ℝ × Signal) =>
    @SignalOK ⟨z.1⟩ z.2.1 z.2.2) := by
  show_local

@[local_rule] theorem tableOKLocal : Local YY (fun z : Hy (ℝ × ℕ × ℝ × Table) =>
    @TableOK ⟨z.1⟩ z.2.1 z.2.2.1 z.2.2.2) := by
  show_local

/-! ## Companion mask for the temporal cutoff and its moments -/

/-- The moment cutoff can be used in `mask` at any exterior order. -/
def momentMask (k j : ℕ) : Mask :=
  (moment j, fun v => v * moment (k+1+j) v⁻¹)

@[simp] theorem momentMask_left (k j : ℕ) : (momentMask k j).1 = moment j := rfl

theorem fit_momentMask (k j : ℕ) : Fit k (momentMask k j) := by
  refine ⟨moment_smooth j, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro v
    obtain rfl | hn := eq_or_ne v 0
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Metric.eventually_nhds_iff.mpr ⟨2⁻¹, by norm_num, ?_⟩)
      intro v hv
      obtain rfl | hn := eq_or_ne v 0
      · simp [momentMask]
      rw [Real.dist_eq, sub_zero] at hv
      have h : 2 ≤ |v⁻¹| := by
        rw [abs_inv]
        conv_lhs => rw [← inv_inv (2 : ℝ)]
        exact (inv_le_inv₀ (by positivity) (abs_pos.mpr hn)).mpr hv.le
      simp [momentMask, moment_zero h]
    · exact Complex.ofRealCLM.contDiff.contDiffAt.mul
        ((moment_smooth (k+1+j)).contDiffAt.comp v (contDiffAt_id.inv hn))
  · intro v hv
    change moment j v = _ * (↑(v⁻¹) * moment (k+1+j) v⁻¹⁻¹)
    simp only [moment, inv_inv, Complex.ofReal_inv, pow_add, pow_one]
    have : (v : ℂ) ≠ 0 := by exact_mod_cast hv
    rw [inv_pow]
    field_simp

variable [Scale]

/-! ## The mask algebra -/

namespace Edge

variable {a b : Hy ℝ} {f : Hy Spec1}

theorem zero : Edge a 0 := by
  intro j _ v _
  simp only [iteratedDeriv_const_zero, norm_zero]
  exact sub.of_bound .zero

theorem bound (h : Edge a f) {v : Hy ℝ} (hv : Ev (|v| ≤ 2)) :
    ‖f v‖ ≲[sub] hh ^ a := by
  simpa only [iteratedDeriv_zero] using h 0 (.const _) v hv

theorem neg (h : Edge a f) : Edge a (-f) := by
  intro j hj v hv
  simpa only [iteratedDeriv_neg, norm_neg] using h j hj v hv

theorem mono [Fact Scale.Ok] (h : Edge a f) (e : Ev (b ≤ a)) : Edge b f :=
  fun j hj v hv => (h j hj v hv).trans ((Fact.out (p := Scale.Ok)).rpow_le e)

end Edge

namespace Shell

section
variable {a b : Hy ℝ} {k l : Hy ℕ} {m n : Hy Mask}

theorem congr (h : Shell k a m) (e : Ev (m = n)) : Shell k a n :=
  ((show Local YY (Shell k a) from by show_local).congr e).mp h

theorem cast (h : Shell k a m) (e : Ev (k = l)) : Shell l a m :=
  ((show Local YY (fun i : Hy ℕ => Shell i a m) from by show_local).congr e).mp h

theorem zero : Shell k a 0 := ⟨.of_forall Fit.zero, Edge.zero, Edge.zero⟩

theorem neg (h : Shell k a m) : Shell k a (-m) :=
  ⟨h.fit.mono (fun h => by simpa using h.smul (-1)), h.left.neg, h.right.neg⟩

theorem mono [Fact Scale.Ok] (h : Shell k a m) (e : Ev (b ≤ a)) : Shell k b m :=
  ⟨h.fit, h.left.mono e, h.right.mono e⟩

end

class Laws : Prop where
  add {k : Hy ℕ} {a : Hy ℝ} {m n : Hy Mask} :
    Shell k a m → Shell k a n → Shell k a (m+n)
  sum {J : Type} {k : Hy ℕ} {a : Hy ℝ} {s : Hy (Finset J)} {m : Hy (J → Mask)} :
    Nat.cast s.card ≲[sub] 1 →
    (∀ j : Hy J, Ev (j ∈ s) → Shell k a (m j)) →
    Shell k a (∑ j ∈ s, m j)
  smul {k : Hy ℕ} {a b : Hy ℝ} {m : Hy Mask} {c : Hy ℂ} :
    Shell k a m → ‖c‖ ≲[sub] hh ^ b → Shell k (a+b) (c • m)
  mul {k l : Hy ℕ} {a b : Hy ℝ} {m n : Hy Mask} :
    Shell k a m → Shell l b n → Shell (k+l) (a+b) (m*n)
  pow {k l : Hy ℕ} {a : Hy ℝ} {m : Hy Mask} :
    Shell k a m → Std YY l → Shell (k*l) (a*l) (m^l)
  of_std {k : Hy ℕ} {m : Hy Mask} :
    Std YY m → Ev (Fit k m) → Shell k 0 m
  diff {k : Hy ℕ} {a : Hy ℝ} {m : Hy Mask} :
    Shell k a m → Std YY k → Shell k a (Mask.diff k m)
  arg_power {k j : Hy ℕ} {a : Hy ℝ} {m : Hy Mask} :
    Shell k a m → Std YY j → Ev (j ≤ k) → Shell (k-j) a (arg^j*m.1, m.2)
  deriv_weight {k : Hy ℕ} {a : Hy ℝ} {m : Hy Mask} (hm : Shell k a m) (hk : Std YY k)
      {j : Hy ℕ} (hj : Std YY j) (v : Hy ℝ) :
    ‖iteratedDeriv j m.1 v‖ * (max 1 |v|)^k ≲[sub] hh ^ a
  /-- After losing two derivatives one gets a kernel with rapid decay. -/
  wash {k : Hy ℕ} {a : Hy ℝ} {m : Hy Mask} :
    Shell k a m → Std YY k → Ev (2 ≤ k) → Wash 1 (k-2) a (core m.1)

export Laws (add sum smul mul pow of_std diff arg_power deriv_weight wash)

variable [Laws]
variable {k : Hy ℕ} {a : Hy ℝ} {m n : Hy Mask}

theorem one : Shell 0 0 1 := of_std (.const _) (.of_forall Fit.one)

theorem momentMask {j : Hy ℕ} (hk : Std YY k) (hj : Std YY j) :
    Shell k 0 (Spec.momentMask k j) :=
  of_std (hk.map₂ hj _) (.of_forall (fit_momentMask ..))

theorem weight (hm : Shell k a m) (hk : Std YY k) (v : Hy ℝ) :
    ‖m.1 v‖ * (max 1 |v|)^k ≲[sub] hh ^ a := by
  simpa only [iteratedDeriv_zero] using hm.deriv_weight hk (.const 0) v

theorem smul₀ (hm : Shell k a m) {c : Hy ℂ} (hc : ‖c‖ ≲[sub] 1) :
    Shell k a (c • m) := by
  simpa only [add_zero] using hm.smul (b := 0) (c := c) (by simpa using hc)

theorem sub (hm : Shell k a m) (hn : Shell k a n) : Shell k a (m-n) := by
  simpa only [sub_eq_add_neg] using hm.add hn.neg

end Shell

/-! ## Kernels -/

omit [Scale] in
theorem cut_zero {R q : ℝ} (hp : 0 < R) (eq : 2*R ≤ |q|) (f : Spec1) :
    cut R f q = 0 := by
  have h : 2 ≤ |q/R| := by
    rwa [abs_div, abs_of_pos hp, le_div_iff₀ hp]
  rw [cut, win_zero h, zero_mul]

omit [Scale] in
theorem integral_widen {μ : ℝ} (hp : 0 < μ) (f : Spec1) :
    ∫ q, widen μ f q = ∫ q, f q := by
  simp only [widen, integral_const_mul, Measure.integral_comp_div, abs_of_pos hp]
  rw [Complex.real_smul, inv_mul_cancel_left₀]
  exact_mod_cast hp.ne'

omit [Scale] in
theorem integral_norm_widen {μ : ℝ} (hp : 0 < μ) (f : Spec1) :
    ∫ q, ‖widen μ f q‖ = ∫ q, ‖f q‖ := by
  simp only [widen, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, integral_const_mul]
  rw [Measure.integral_comp_div (fun q => ‖f q‖), abs_of_pos hp, smul_eq_mul,
    inv_mul_cancel_left₀ hp.ne']

namespace Wash

section

variable {μ a : Hy ℝ} {k : Hy ℕ} {f g : Hy Spec1}

theorem congr (h : Wash μ k a f) (e : Ev (f = g)) : Wash μ k a g :=
  ((show Local YY (Wash μ k a) from by show_local).congr e).mp h

theorem rapid_self (h : Wash μ k a f) : Ev (Rapid f) :=
  h.rapid.mono (fun h => by simpa using h 0 (Nat.zero_le _))

theorem moment (h : Wash μ k a f) {j : Hy ℕ} (hj : Std YY j) (q : Hy ℝ) :
    μ * ‖f q‖ * (1 + |q| / μ) ^ j ≲[sub] hh ^ a := by
  simpa using h.weight 0 (.of_forall (Nat.zero_le _)) j hj q

theorem bound (h : Wash μ k a f) (q : Hy ℝ) : μ * ‖f q‖ ≲[sub] hh ^ a := by
  simpa using h.moment (.const 0) q

end

class Laws : Prop where
  widen {a μ : Hy ℝ} {k : Hy ℕ} {f : Hy Spec1} :
    Wash 1 k a f → Ev (0 < μ) → Wash μ k a (widen μ f)
  cut {a R : Hy ℝ} {k : Hy ℕ} {f : Hy Spec1} :
    Wash 1 k a f → Std YY k → Ev (1 ≤ R) → Wash 1 k a (cut R f)
  cut_diff {a b R : Hy ℝ} {k : Hy ℕ} {f : Hy Spec1} :
    Wash 1 k a f → Std YY a → Std YY b → Std YY k →
    Ev (0 < R) → 1 ≺[sub] R → Wash 1 k b (Spec.cut R f - f)
  l1_weight {a μ : Hy ℝ} {k : Hy ℕ} {f : Hy Spec1} (h : Wash μ k a f)
      {i j : Hy ℕ} (hi : Ev (i ≤ k)) (hj : Std YY j) :
    μ^i * (∫ q, ‖iteratedDeriv i f q‖ * (1 + |q|/μ)^j) ≲[sub] hh ^ a

export Laws (widen cut cut_diff l1_weight)

theorem l1 [Laws] {a μ : Hy ℝ} {k : Hy ℕ} {f : Hy Spec1}
    (h : Wash μ k a f) : (∫ q, ‖f q‖) ≲[sub] hh ^ a := by
  simpa using h.l1_weight (i := 0) (.of_forall (Nat.zero_le _)) (.const 0)

end Wash

/-! ## Banded signals -/

namespace Band

section
variable {a b : Hy ℝ} {f g : Hy Spec1}

theorem congr (h : Band a f) (e : Ev (f = g)) : Band a g :=
  ((show Local YY (Band a) from by show_local).congr e).mp h

theorem zero : Band a 0 := by
  refine ⟨.of_forall Rapid.zero, fun q => ?_, fun q _ j _ => ?_⟩
  · simp only [Pi.zero_apply, norm_zero]
    exact sub.of_bound .zero
  · simp only [Pi.zero_apply, norm_zero, zero_mul]
    exact fun h => ev_const.mp (h.nz (.of_forall one_ne_zero)) rfl

theorem neg (h : Band a f) : Band a (-f) := by
  refine ⟨h.rapid.mono Rapid.neg, fun q => ?_, fun q hq j hj => ?_⟩
  · simpa only [Pi.neg_apply, norm_neg] using h.bound q
  · simpa only [Pi.neg_apply, norm_neg] using h.tails q hq j hj

theorem star (h : Band a f) : Band a (star f) := by
  refine ⟨h.rapid.mono Rapid.conjugate, fun q => ?_, fun q hq j hj => ?_⟩
  · simpa only [Pi.star_apply, norm_star] using h.bound q
  · simpa only [Pi.star_apply, norm_star] using h.tails q hq j hj

theorem price (h : Band a f) (bound : ∀ q : Hy ℝ, ‖f q‖ ≲[sub] hh ^ b) : Band b f :=
  ⟨h.rapid, bound, h.tails⟩

theorem mono [Fact Scale.Ok] (h : Band a f) (e : Ev (b ≤ a)) : Band b f :=
  h.price (fun q => (h.bound q).trans ((Fact.out (p := Scale.Ok)).rpow_le e))

end

class Laws : Prop where
  add {a : Hy ℝ} {f g : Hy Spec1} :
    Band a f → Band a g → Band a (f+g)
  sum_cost {J : Type} {a b : Hy ℝ} {s : Hy (Finset J)} {f : Hy (J → Spec1)} :
    Std YY b → Nat.cast s.card ≲[sub] hh ^ b →
    (∀ j : Hy J, Ev (j ∈ s) → Band a (f j)) →
    Band (a+b) (∑ j ∈ s, f j)
  mul {a b : Hy ℝ} {f g : Hy Spec1} :
    Band a f → Band b g → Band (a+b) (f*g)
  smul {a b : Hy ℝ} {f : Hy Spec1} {c : Hy ℂ} :
    Band a f → Std YY b → ‖c‖ ≲[sub] hh ^ b → Band (a+b) (c • f)
  dominated {a b : Hy ℝ} {f g : Hy Spec1} :
    Band a f → Std YY b → Ev (Rapid g) →
    (∀ q : Hy ℝ, ‖g q‖ ≲[sub] ‖f q‖ * hh ^ b) →
    Band (a+b) g
  warp {a h d ξ : Hy ℝ} {f : Hy Spec1} :
    Band a f → d ≲[sub] hh ^ e → Band a (warp h d ξ f)
  /-- The band permits polynomials at its own scale (common usage: larger span).
  Note the cost index is taken standard when off-band estimates are used to
  control the in-band norm, here and in integral and mask estimates below. -/
  mul_offset_pow {a span : Hy ℝ} {f : Hy Spec1} {j : Hy ℕ} :
    Band a f → Std YY a → hh ^ e ≲[sub] span → Std YY j →
    Band a ((fun q => (↑((q-1)/span) : ℂ)) ^ j * f)
  weight {a : Hy ℝ} {f : Hy Spec1} (hf : Band a f) (ha : Std YY a)
      {j : Hy ℕ} (hj : Std YY j) (q : Hy ℝ) :
    ‖f q‖ * (1+|q|)^j ≲[sub] hh ^ a
  l1_weight {a : Hy ℝ} {f : Hy Spec1} (hf : Band a f) (ha : Std YY a)
      {j : Hy ℕ} (hj : Std YY j) :
    (∫ q, ‖f q‖ * (1+|q|)^j) ≲[sub] hh ^ a
  l1_off {a : Hy ℝ} {f : Hy Spec1} (hf : Band a f)
      {A : Hy (Set ℝ)} (hm : Ev (MeasurableSet A))
      (hoff : ∀ q : Hy ℝ, Ev (q ∈ A) → ¬ q - 1 ≲[sub] hh ^ e)
      {j : Hy ℕ} (hj : Std YY j) :
    (∫ q in A, ‖f q‖ * (1+|q|)^j) ≺[powb] 1
  syn_bound {a : Hy ℝ} {f : Hy Spec1} (hf : Band a f) (ha : Std YY a) (h u : Hy ℝ) :
    ‖syn h f u‖ ≲[sub] hh ^ a
  syn_deriv {a h : Hy ℝ} {f : Hy Spec1} (hf : Band a f) (ha : Std YY a) (hw : WaveOK h)
      {j : Hy ℕ} (hj : Std YY j) (u : Hy ℝ) :
    ‖iteratedDeriv j (syn h f) u‖ ≲[sub] hh ^ (a-j)
  spread {a b μ : Hy ℝ} {k : Hy ℕ} {f g : Hy Spec1} :
    Band a f → Wash μ k b g → μ ≲[sub] hh ^ e → Std YY a → Std YY b →
    Band (a+b) (spread g f)
  mask {a b h H : Hy ℝ} {k : Hy ℕ} {f : Hy Spec1} {m : Hy Mask} :
    Band a f → Shell k b m → WaveOK h → ApertureOK H →
    Std YY k → Ev (2 ≤ k) → Std YY a → Std YY b →
    Band (a+b) (mask h H m.1 f)
  cut_mask {a b h H R : Hy ℝ} {k : Hy ℕ} {f : Hy Spec1} {m : Hy Mask} :
    Band a f → Shell k b m → WaveOK h → ApertureOK H →
    Std YY k → Ev (2 ≤ k) → Std YY a → Std YY b → Ev (1 ≤ R) →
    Band (a+b) (Spec.spread (widen (h/H) (cut R (core m.1))) f)
  cut_mask_diff {a b h H R c : Hy ℝ} {k : Hy ℕ} {f : Hy Spec1} {m : Hy Mask} :
    Band a f → Shell k b m → WaveOK h → ApertureOK H →
    Std YY k → Ev (2 ≤ k) → Std YY a → Std YY b →
    Ev (0 < R) → 1 ≺[sub] R → Std YY c →
    Band c (Spec.spread (widen (h/H) (cut R (core m.1))) f - Spec.mask h H m.1 f)

export Laws (add sum_cost mul smul dominated warp mul_offset_pow weight
  l1_weight l1_off syn_bound syn_deriv spread mask cut_mask cut_mask_diff)

variable [Laws]
variable {a : Hy ℝ}

theorem sum {J : Type} {s : Hy (Finset J)} {f : Hy (J → Spec1)} (hs : Nat.cast s.card ≲[sub] 1)
    (hf : ∀ j : Hy J, Ev (j ∈ s) → Band a (f j)) :
    Band a (∑ j ∈ s, f j) := by
  simpa only [add_zero] using sum_cost (.const 0) (by simpa using hs) hf

variable {f g : Hy Spec1}

theorem l1 (hf : Band a f) (ha : Std YY a) :
    (∫ q, ‖f q‖) ≲[sub] hh ^ a := by
  simpa using hf.l1_weight ha (.const 0)

theorem smul₀ (hf : Band a f) {c : Hy ℂ} (hc : ‖c‖ ≲[sub] 1) :
    Band a (c • f) := by
  simpa only [add_zero] using hf.smul (.const 0) (c := c) (by simpa using hc)

theorem sub (hf : Band a f) (hg : Band a g) : Band a (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mask_moment [Shell.Laws] (hf : Band a f) (ha : Std YY a)
    {h H : Hy ℝ} (hw : WaveOK h) (hA : ApertureOK H) {j : Hy ℕ} (hj : Std YY j) :
    Band a (Spec.mask h H (moment j) f) := by
  simpa only [add_zero, momentMask_left] using hf.mask (Shell.momentMask (.const 2) hj) hw hA
    (.const _) (.of_forall le_rfl) ha (.const _)

end Band

/-! ### Ordinary legality and restoration identities

These are convenient also at the internal level.
-/

section
omit [Scale]

variable {f g : Spec1}

theorem Rapid.div_arg (hf : Rapid f) {μ : ℝ} (hp : 0 < μ) :
    Rapid (fun q => f (q/μ)) := by
  refine ⟨hf.meas.comp (measurable_id.div_const μ), fun n => ?_⟩
  obtain ⟨c, hc⟩ := hf.decay n
  refine ⟨c * (1+μ)^n, fun q => ?_⟩
  have h : 1 + |q| ≤ (1 + |q/μ|) * (1+μ) := by
    rw [abs_div, abs_of_pos hp, add_mul, mul_add (_ / μ), div_mul_cancel₀ _ hp.ne']
    linarith only [hp, show 0 ≤ |q|/μ by positivity]
  calc
    _ ≤ ‖f (q/μ)‖ * ((1+|q/μ|) * (1+μ))^n := by gcongr
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      gcongr
      exact hc _

theorem Rapid.widen (hf : Rapid f) {μ : ℝ} (hp : 0 < μ) : Rapid (widen μ f) :=
  (hf.div_arg hp).smul (μ : ℂ)⁻¹

theorem Rapid.int_weight (hf : Rapid f) (n : ℕ) : Integrable (fun q => ‖f q‖ * (1+|q|)^n) := by
  let F (q : ℝ) : ℂ := f q * ↑((1+|q|)^n)
  have e (q) : ‖F q‖ = ‖f q‖ * (1+|q|)^n := by
    unfold F
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (1+|q|)^n by positivity)]
  have h : Rapid F := hf.mono (hf.meas.mul (by fun_prop)) n (zero_le_one' ℝ)
    (fun q => by rw [e, one_mul])
  exact h.integrable.norm.congr (Filter.Eventually.of_forall e)

theorem Rapid.spread (hf : Rapid f) (hg : Rapid g) : Rapid (spread f g) := by
  refine ⟨?_, fun n => ?_⟩
  · unfold Spec.spread
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact ((hf.meas.comp (measurable_fst.sub measurable_snd)).mul
      (hg.meas.comp measurable_snd)).stronglyMeasurable
  obtain ⟨c, hc⟩ := hf.decay n
  refine ⟨∫ y, c * (‖g y‖ * (1+|y|)^n), fun q => ?_⟩
  unfold Spec.spread
  calc
    _ = ‖∫ y, (1+|q|)^n • (f (q-y) * g y)‖ := by
      rw [integral_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ (1+|q|)^n by positivity), mul_comm]
    _ ≤ _ := norm_integral_le_of_norm_le ((hg.int_weight n).const_mul c)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1+|q|)^n by positivity),
          norm_mul]
        have t : 1 + |q| ≤ (1 + |q-y|)*(1+|y|) := by
          have h := abs_add_le (q-y) y
          rw [sub_add_cancel] at h
          linarith only [h, mul_nonneg (abs_nonneg (q-y)) (abs_nonneg y)]
        calc
          _ ≤ ((1 + |q-y|)*(1+|y|))^n * (‖f (q-y)‖ * ‖g y‖) := by gcongr
          _ = (‖f (q-y)‖ * (1+|q-y|)^n) * (‖g y‖ * (1+|y|)^n) := by rw [mul_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hc _) (by positivity))

theorem Rapid.mask (hf : Rapid f) {m : Mask} {k : ℕ} (hm : Fit k m) (hk : 2 ≤ k)
    {h H : ℝ} (hh : 0 < h) (hH : 0 < H) : Rapid (mask h H m.1 f) := by
  rw [mask_spread (hm.integrable hk) hf.integrable hh hH]
  exact ((hm.kernel_rapid hk).widen (div_pos hh hH)).spread hf

theorem Rapid.syn_mask (hf : Rapid f) {m : Mask} {k : ℕ} (hm : Fit k m) (hk : 2 ≤ k)
    {h H : ℝ} (hh : 0 < h) (hH : 0 < H) :
    syn h (Spec.mask h H m.1 f) = (fun u => m.1 (u/H)) * syn h f := by
  have hp := (hf.mask hm hk hh hH).integrable
  rw [mask_apply] at hp ⊢
  have hc := continuous_syn hf.integrable h
  exact syn_proj hh ((hm.smooth.continuous.comp (continuous_id.div_const H)).mul hc)
    (((hm.integrable hk).comp_div hH.ne').mul_bdd hc.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_syn_le hf.integrable h))) hp

end

/-! ## Channelwise signal bounds -/

namespace SignalOK

variable {a b : Hy ℝ} {f g : Hy Signal}

theorem congr (h : SignalOK a f) (e : Ev (f = g)) : SignalOK a g :=
  ((show Local YY (SignalOK a) from by show_local).congr e).mp h

theorem zero : SignalOK a 0 := fun _ _ => Band.zero

theorem neg (h : SignalOK a f) : SignalOK a (-f) := fun c hc => (h c hc).neg

theorem mono [Fact Scale.Ok] (h : SignalOK a f) (e : Ev (b ≤ a)) : SignalOK b f :=
  fun c hc => (h c hc).mono e

variable [Band.Laws]

theorem add (h : SignalOK a f) (h' : SignalOK a g) : SignalOK a (f+g) :=
  fun c hc => (h c hc).add (h' c hc)

theorem sum {J : Type} {s : Hy (Finset J)} {f : Hy (J → Signal)} (hs : Nat.cast s.card ≲[sub] 1)
    (hf : ∀ j : Hy J, Ev (j ∈ s) → SignalOK a (f j)) :
    SignalOK a (∑ j ∈ s, f j) := by
  intro c hc
  simp only [Finset.sum_apply]
  exact Band.sum hs (fun j hj => hf j hj c hc)

theorem smul (h : SignalOK a f) {z : Hy ℂ} (hb : Std YY b) (hz : ‖z‖ ≲[sub] hh ^ b) :
    SignalOK (a+b) (z • f) :=
  fun c hc => (h c hc).smul hb hz

theorem sub (h : SignalOK a f) (h' : SignalOK a g) : SignalOK a (f-g) :=
  fun c hc => (h c hc).sub (h' c hc)

end SignalOK

namespace TableOK

variable {k : Hy ℕ} {a b : Hy ℝ} {f g : Hy Table}

theorem congr (h : TableOK k a f) (e : Ev (f = g)) : TableOK k a g :=
  ((show Local YY (TableOK k a) from by show_local).congr e).mp h

theorem zero : TableOK k a 0 := fun _ _ _ _ _ _ => Shell.zero

theorem neg (h : TableOK k a f) : TableOK k a (-f) := fun c hc i hi p hp => (h c hc i hi p hp).neg

theorem mono [Fact Scale.Ok] (h : TableOK k a f) (e : Ev (b ≤ a)) : TableOK k b f :=
  fun c hc i hi p hp => (h c hc i hi p hp).mono e

variable [Shell.Laws]

theorem add (h : TableOK k a f) (h' : TableOK k a g) : TableOK k a (f+g) :=
  fun c hc i hi p hp => (h c hc i hi p hp).add (h' c hc i hi p hp)

theorem sum {J : Type} {s : Hy (Finset J)} {f : Hy (J → Table)} (hs : Nat.cast s.card ≲[sub] 1)
    (hf : ∀ j : Hy J, Ev (j ∈ s) → TableOK k a (f j)) :
    TableOK k a (∑ j ∈ s, f j) := by
  intro c hc i hi p hp
  simp only [Finset.sum_apply]
  exact Shell.sum hs (fun j hj => hf j hj c hc i hi p hp)

theorem smul (h : TableOK k a f) {z : Hy ℂ} (hz : ‖z‖ ≲[sub] hh ^ b) :
    TableOK k (a+b) (z • f) :=
  fun c hc i hi p hp => (h c hc i hi p hp).smul hz

theorem sub (h : TableOK k a f) (h' : TableOK k a g) : TableOK k a (f-g) :=
  fun c hc i hi p hp => (h c hc i hi p hp).sub (h' c hc i hi p hp)

end TableOK

section
omit [Scale]

theorem std_order : Std YY order := (std_giant (k := 1201) (by decide)).mono (by decide)

theorem std_channels : Std YY channels := by unfold channels; ustd [std_order]

theorem std_inputs : Std YY inputs := by unfold inputs; ustd [std_channels]

theorem std_powers : Std YY (powers order) := std_order.map _

theorem std_power {p : Hy Powers} (hp : Ev (p ∈ powers order)) : Std YY p :=
  (std_powers.map fun s => (s : Set Powers)).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) hp

end

/-! ## Scalar normal form estimates -/

namespace WaveOK

variable [Fact Scale.Ok] {h a : Hy ℝ} (hw : WaveOK h)
include hw

theorem rpow_size (ha : Std YY a) : h ^ a ≐[sub] hh ^ a :=
  hw.size.rpow sub_powers ha hw.pos (Fact.out (p := Scale.Ok)).pos

theorem aperture (ha : Std YY a) (h₀ : Ev (0 ≤ a)) (h₁ : Ev (a ≤ 0.5)) :
    ApertureOK (h ^ a) := by
  have s : Scale.Ok := Fact.out
  exact ⟨hw.pos.mono (fun hp => Real.rpow_pos_of_pos hp _),
    by simpa only [Real.rpow_zero] using (hw.rpow_size ha).1.trans (s.rpow_le h₀),
    (s.rpow_le h₁).trans (hw.rpow_size ha).2⟩

end WaveOK

theorem aperture_one [Fact Scale.Ok] : ApertureOK 1 := by
  have hw : WaveOK hh := ⟨(Fact.out (p := Scale.Ok)).pos, .refl _, .refl _⟩
  simpa only [Real.rpow_zero] using hw.aperture (.const 0) (.of_forall le_rfl)
    (.of_forall (by norm_num))

/-- A channelwise signal bound with additional decay in the temporal representation,
through the full exterior order. -/
structure OutOK (F : Hy Frame) (k : Hy ℕ) (a : Hy ℝ) (f : Hy Signal) : Prop where
  signal : SignalOK a f
  decay (c : Hy Chan) (hc : Ev (c ∈ channels)) (u : Hy ℝ) :
    ‖syn F.h (f c) u‖ * (max 1 |u / F.H|)^k ≲[sub] hh ^ a

namespace FrameOK

class Laws : Prop where
  mul_X_pow {F : Hy Frame} {a : Hy ℝ} {f : Hy Spec1} {j : Hy ℕ} :
    FrameOK F → Std YY a → Std YY j → Band a f →
    Band a (F.X ^ j * f)
  pulse_mixed {F : Hy Frame} {a : Hy (Fin 4 → ℝ)} {p : Hy Powers} {f : Hy (Fin 4 → Spec1)} :
    FrameOK F → Std YY a → Std YY p → (∀ i : Hy (Fin 4), Band (a i) (f i)) →
    Band (∑ i, a i) (F.pulse p f)
  out_mixed {F : Hy Frame} {a : Hy (Fin 4 → ℝ)} {b : Hy ℝ} {k : Hy ℕ}
      {f : Hy (Fin 4 → Signal)} {m : Hy Table} :
    FrameOK F → Std YY a → Std YY b → Std YY k → Ev (2 ≤ k) →
    TableOK k b m → (∀ i : Hy (Fin 4), SignalOK (a i) (f i)) →
    OutOK F k ((∑ i, a i) + b) (play F m f)
  stable {F : Hy Frame} {a : Hy ℝ} {k : Hy ℕ}
      {f g : Hy (Fin 4 → Signal)} {m n : Hy Table} :
    FrameOK F → Std YY a → Std YY k → Ev (2 ≤ k) →
    TableOK k 0 m → TableOK k 0 n → TableOK k a (m-n) →
    (∀ i : Hy (Fin 4), SignalOK 0 (f i)) →
    (∀ i : Hy (Fin 4), SignalOK 0 (g i)) →
    (∀ i : Hy (Fin 4), SignalOK a (f i - g i)) →
    OutOK F k a (play F m f - play F n g)

export Laws (mul_X_pow pulse_mixed out_mixed stable)

variable [Laws] {F : Hy Frame}

theorem pulse {a : Hy ℝ} {p : Hy Powers} {f : Hy (Fin 4 → Spec1)}
    (h : FrameOK F) (ha : Std YY a) (hp : Std YY p) (hf : ∀ i : Hy (Fin 4), Band a (f i)) :
    Band (4*a) (F.pulse p f) := by
  simpa using h.pulse_mixed (ha.map (fun x _ => x)) hp hf

variable {b : Hy ℝ} {k : Hy ℕ} {f : Hy (Fin 4 → Signal)} {m : Hy Table}

theorem play_mixed {a : Hy (Fin 4 → ℝ)}
    (h : FrameOK F) (ha : Std YY a) (hb : Std YY b) (hk : Std YY k) (hk' : Ev (2 ≤ k))
    (hm : TableOK k b m) (hf : ∀ i : Hy (Fin 4), SignalOK (a i) (f i)) :
    SignalOK ((∑ i, a i) + b) (play F m f) :=
  (h.out_mixed ha hb hk hk' hm hf).signal

theorem out {a : Hy ℝ}
    (h : FrameOK F) (ha : Std YY a) (hb : Std YY b) (hk : Std YY k) (hk' : Ev (2 ≤ k))
    (hm : TableOK k b m) (hf : ∀ i : Hy (Fin 4), SignalOK a (f i)) :
    OutOK F k (4*a+b) (play F m f) := by
  simpa using h.out_mixed (ha.map (fun x _ => x)) hb hk hk' hm hf

theorem play {a : Hy ℝ}
    (h : FrameOK F) (ha : Std YY a) (hb : Std YY b) (hk : Std YY k) (hk' : Ev (2 ≤ k))
    (hm : TableOK k b m) (hf : ∀ i : Hy (Fin 4), SignalOK a (f i)) :
    SignalOK (4*a+b) (Spec.play F m f) :=
  (h.out ha hb hk hk' hm hf).signal

end FrameOK

/-- Contract for spectral estimates. -/
class SpecTheory : Prop where
  shell [Scale] [Fact Scale.Ok] : Shell.Laws
  wash [Scale] [Fact Scale.Ok] : Wash.Laws
  band [Scale] [Fact Scale.Ok] : Band.Laws
  play [Scale] [Fact Scale.Ok] : FrameOK.Laws

attribute [instance] SpecTheory.shell SpecTheory.wash SpecTheory.band SpecTheory.play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
