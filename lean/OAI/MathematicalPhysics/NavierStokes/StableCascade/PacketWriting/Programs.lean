module

import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketWritingSolver
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Solver
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance


open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PacketWriting

open LocalizedVorticity SDK Book
open PacketExpression MemoryGeometry Set
open ResponseSwitch (sign sign_norm)
open scoped Finance FastVector

section Calibration
variable {d : Dim} (T : Studio d)

structure Funded : Prop where
  bank :
    1e100 ≤ T.mainCaps.N ∧
    (1 ≤ T.mainCaps.E0 ∧ T.mainCaps.N ≤ T.mainCaps.E0 ^ (1e-40 : ℝ)) ∧
    (1 ≤ T.mainCaps.V ∧ T.mainCaps.E0 ≤ T.mainCaps.V ^ (1e-40 : ℝ)) ∧
    T.mainCaps.E0 ≤ T.x.Eo ∧ T.x.Eo ≤ T.x.Et ∧
    T.x.Et ≤ T.mainCaps.V ^ (1e-40 : ℝ)
  columns : (Fintype.card d.Z : ℝ) ≤ T.x.Eo ^ (0.000001 : ℝ)
  repetitions : d.masks ≤ T.x.Eo ^ (0.000001 : ℝ)
  tail b : (1 / 2 : ℝ) ^ d.K ≤ (T.x.E b)⁻¹
  dark : T.mainCaps.N * ((10 : ℝ) ^ d.masks)⁻¹ ≤ Real.exp (-(T.x.e 290.5))
  basis j : ‖Terminal.basis T.mainCaps j - unitVec j‖ ≤ T.mainCaps.N ^ (-8 : ℝ)

variable {T}

theorem fund [T.x.Tuned] (p : T.x.Pins d) (h : T.x.V ≤ (1.001 : ℝ) ^ d.K)
    (a : Terminal.Lease T.mainCaps (T.reel .early)) : Funded T where
  bank := by refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> weave
  columns := by simp only [ResponseSwitch.Dim.Z, Fintype.card_fin]; weave [p.z]
  repetitions := by weave [p.masks]
  tail b := by
    have r : (1 / 2 : ℝ) ^ d.K ≤ ((1.001 : ℝ) ^ d.K)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    cases b <;> weave [r, h]
  dark := by
    have l : Real.exp (T.x.e 290) ≤ (10 : ℝ) ^ d.masks := by
      rw [← mul_one (T.x.e 290), ← p.masks, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_one_lt_three.trans_le (by norm_num)).le _
    weave [l]
  basis := a.basis

variable (p : Funded T)

include p in
theorem Funded.allows (b) : T.mainCaps.Allows (T.x.E b) := by
  cases b <;> constructor <;> pay [p.bank]

theorem Funded.leE (p : Funded T) (b) : T.x.Eo ≤ T.x.E b := by
  cases b
  · exact le_rfl
  · pay [p.bank]

/-- Matrix with terminal basis vectors as columns. -/
def transform (c : Caps) : R3 →ₗ[ℝ] R3 where
  toFun x := ∑ j, x j • Terminal.basis c j
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul, Finset.smul_sum]

def coeff (c : Caps) := Function.invFun (transform c)

theorem sum_bound {ι X : Type*} [Fintype ι] [SeminormedAddCommGroup X]
    {f : ι → X} {A : ℝ} (h : ∀ i, ‖f i‖ ≤ A) : ‖∑ i, f i‖ ≤ Fintype.card ι * A := by
  simpa using norm_sum_le_of_le Finset.univ (fun i _ => h i)

namespace Funded

local notation "c" => T.mainCaps

include p

theorem transform_lower (x : R3) : ‖x‖ ≤ 2 * ‖transform c x‖ := by
  have h : ‖transform c x - x‖ ≤ 3 * (‖x‖ / 10) := by
    have h : transform c x - x = ∑ i, x i • (Terminal.basis c i - unitVec i) := by
      simp only [smul_sub, Finset.sum_sub_distrib, sum_unitVec]; rfl
    rw [h]
    rw [show (3 : ℝ) = Fintype.card (Fin 3) by simp]
    refine sum_bound fun i => ?_
    pay [p.basis i, p.bank.1, PiLp.norm_apply_le x i]
  linarith only [norm_le_norm_sub_add x (transform c x), norm_sub_rev x (transform c x),
    h, norm_nonneg x]

theorem transform_coeff (x : R3) : transform c (coeff c x) = x := by
  refine Function.rightInverse_invFun (LinearMap.injective_iff_surjective.mp ?_) x
  intro a b e
  have h := p.transform_lower (a - b)
  rw [map_sub, e] at h
  simpa [sub_eq_zero] using h

theorem coeff_bound (x : R3) (j) : ‖coeff c x j‖ ≤ 2 * ‖x‖ :=
  (PiLp.norm_apply_le ..).trans (by
    simpa only [p.transform_coeff] using p.transform_lower (coeff c x))

end Funded

/-! ### Targets -/

abbrev shrink (E : ℝ) := E ^ (-0.0001 : ℝ)

variable (T)

def axis (b : Station) (x : R3) (j : Fin 3) :=
  shrink (T.x.E b) * coeff T.mainCaps x j

def stripe (s : Spec d) (z : d.Z → ℂ) (i : d.Raw .ord) (j : Fin 3) :=
  ∑ k, (axis T .ord (s.cue i k) j : ℂ) * z k

def aim (s : Spec d) (z : d.Z → ℂ) : (b : Station) → d.Raw b → Fin 3 → ℂ
  | .ord, i, j => axis T .ord (s.sample _ i) j + stripe T s z i j
  | .spec, i, j => axis T .spec (s.sample _ i) j

abbrev swatch (s : Spec d) (b : Station) (i) (j) := axis T b (s.sample b i) j

/-- Accounts for the division by the number of columns
in the Book mean instruction. -/
abbrev gradient (s : Spec d) (i) (k) (j) := (Fintype.card d.Z : ℝ) * axis T .ord (s.cue i k) j

namespace Funded

variable {T} {s : Spec d} {z : d.Z → ℂ}

local notation "colors" => (fun j => ofRealVec ℂ (Terminal.basis T.mainCaps j))

include p

theorem project_axis (b x) :
    ∑ j, (axis T b x j : ℂ) • colors j = shrink (T.x.E b) • ofRealVec ℂ x := by
  have h : ∑ j, coeff T.mainCaps x j • Terminal.basis T.mainCaps j = x := p.transform_coeff x
  have g := congrArg (ofRealVec ℂ) h
  rw [map_sum] at g; simp only [map_smul] at g
  simp_rw [axis, Complex.coe_smul, mul_smul, ← Finset.smul_sum, g]

theorem project_stripe (i) :
    ∑ j, stripe T s z i j • colors j =
      shrink T.x.Eo • (∑ k, z k • ofRealVec ℂ (s.cue i k)) := by
  simp_rw [stripe, Finset.sum_smul, mul_comm _ (z _), mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, p.project_axis, smul_comm (z _) (shrink _), ← Finset.smul_sum]

theorem project (b i) :
    ∑ j, aim T s z b i j • colors j = shrink (T.x.E b) • s.eval z b i := by
  cases b
  · simp only [aim, add_smul, Finset.sum_add_distrib, p.project_axis, p.project_stripe, Spec.eval,
      smul_add]
  · exact p.project_axis ..

theorem axis_bound (b) {x : R3} (hx : ‖x‖ ≤ T.x.Eo ^ (0.000001 : ℝ)) (j) :
    ‖axis T b x j‖ ≤ T.x.Eo ^ (-0.00009 : ℝ) := by
  unfold axis
  pay [p.bank, p.leE b, hx, p.coeff_bound x j]

variable (hs : s.Ok T.x)
include hs

theorem swatch_bound (b i j) : |swatch T s b i j| ≤ 1 :=
  (p.axis_bound _ (hs.sample b i) j).trans (by pay [p.bank])

theorem gradient_bound (i k j) : |gradient T s i k j| ≤ 1 := by
  pay [p.bank, p.axis_bound .ord (hs.cue i k) j, p.columns]

variable (hz : ∀ k, ‖z k‖ ≤ 1e12)
include hz

theorem stripe_bound (i j) : ‖stripe T s z i j‖ ≤ 0.01 := by
  refine (sum_bound (A := T.x.Eo ^ (-0.00008 : ℝ)) fun k => ?_).trans ?_
  · pay [p.bank, p.axis_bound .ord (hs.cue i k) j, hz k]
  · pay [p.bank, p.columns]

theorem aim_bound (b i j) : ‖aim T s z b i j‖ ≤ 0.1 := by
  have a := p.axis_bound b (hs.sample b i) j
  cases b <;> rw [aim]
  · pay [a, p.bank, p.stripe_bound hs hz i j]
  · pay [a, p.bank]

end Funded

/-- Scalar color criterion. The `dark` clause is crucial; it pays
even arbitrary fixed polynomial factors later at a slightly smaller
exponential suppression. -/
structure Hue (s : Spec d) (z : d.Z → ℂ) (b : Station) (i : d.Paint b) (v : ℂ) : Prop where
  norm : ‖v‖ ≤ 1
  live : s.live b i.2 = true → ‖v - aim T s z b i.2 i.1‖ ≤ T.x.E b ^ (-0.009 : ℝ)
  dark : s.live b i.2 = false → ‖v‖ ≤ ((10 : ℝ) ^ d.masks)⁻¹

variable {T}

include p in
theorem canvas_of_imprint {s : Spec d} {z : d.Z → ℂ} {f : d.Tower → VF}
    (h : ∀ {b} (i : d.Paint b), ∃ v, Hue T s z b i v ∧
      Terminal.Imprint T.mainCaps (T.x.E b) i.1 v (f (Dim.lane i))) : Canvas T.x s z f where
  sup {b} i := by
    obtain ⟨_, r, g⟩ := h i
    exact g.sup.mono (by pay [p.bank, p.leE b, r.norm])
  dark i hi := by
    obtain ⟨_, r, g⟩ := h i
    exact g.sup.mono ((mul_le_mul_of_nonneg_left (r.dark hi) (by pay [p.bank])).trans p.dark)
  moment {b} i hi := by
    let E := T.x.E b
    let d₁ j := dipole (f (Dim.lane (b := b) (j, i)))
    let col j := ofRealVec ℂ (Terminal.basis T.mainCaps j)
    let target := aim T s z b i
    have est j : ‖d₁ j - target j • col j‖ ≤ E ^ (-0.008 : ℝ) := by
      obtain ⟨v, r, g⟩ := h (b := b) (j, i)
      have c : ‖col j‖ ≤ 3 := by
        rw [norm_ofRealVec]
        refine (norm_le_norm_sub_add _ (unitVec j)).trans ?_
        pay [p.basis j, p.bank, norm_unitVec (𝕜 := ℝ) j]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (v • col j) _).trans ?_
      rw [← sub_smul]
      pay [p.bank, p.leE b, c, g.moment, r.norm, r.live hi]
    have sh : E ^ (0.0001 : ℝ) * shrink E = 1 := by
      rw [shrink, ← Real.rpow_add (by pay [p.bank, p.leE b]), add_neg_cancel, Real.rpow_zero]
    have e := sum_bound est
    rw [Finset.sum_sub_distrib, p.project, Fintype.card_fin] at e
    have e' := congrArg (· • s.eval z b i) sh
    rw [mul_smul, one_smul] at e'
    rw [← e', ← smul_sub]
    pay [p.bank, p.leE b, e]

end Calibration

/-!
## Binary greyscale

Binary digit sums and the repeated mask.
-/

section Decoder
open scoped PayErrors

variable {Γ : Ctx} {A : Alf}

def half (x y : Expr Γ A) := Expr.mix 0.5 0.5 x y

/-- Bits from most significant to least significant. -/
def grey (tail : Expr Γ A) : {n : ℕ} → (Fin n → Expr Γ A) → Expr Γ A
  | 0, _ => tail
  | _ + 1, x => half (x 0) (grey tail (x ∘ Fin.succ))

structure Cheap (D b : ℝ) (x : Expr Γ A) : Prop where
  fits : x.Fits D
  cost : x.cost ≤ b

private theorem setting_half : Setting 0.5 := by constructor <;> norm_num

theorem cheap_grey {D : ℝ} {tail : Expr Γ A} {n : ℕ} {x : Fin n → Expr Γ A}
    (h : Cheap D 3 tail) (hx : ∀ i, Cheap D 3 (x i)) : Cheap D (4 * n + 3) (grey tail x) := by
  induction n with
  | zero => simpa [grey]
  | succ n ih =>
    rw [grey]
    have t := ih (x := x ∘ Fin.succ) (fun i => hx _)
    refine ⟨.mix setting_half setting_half (hx 0).fits t.fits, (Expr.cost_mix ..).trans ?_⟩
    rw [Nat.cast_succ]
    linarith only [(hx 0).cost, t.cost]

def high (x : ℝ) : Bool := decide (0 ≤ x)

def shift (x : ℝ) := 2 * x - sign (high x)

def bitstream (x : ℝ) (n : ℕ) : Bool := high (shift^[n] x)

theorem shift_le {x : ℝ} (hx : |x| ≤ 1) : |shift x| ≤ 1 := by
  rw [abs_le] at *
  unfold shift high sign
  split <;> rename_i h <;> simp at h <;> constructor <;> linarith

theorem bitstream_succ (x n) : bitstream x (n + 1) = bitstream (shift x) n := by
  rw [bitstream, Function.iterate_succ_apply]
  rfl

abbrev Large (E : ℝ) := 1 ≤ E ∧ 1e100 ≤ E ^ (0.000001 : ℝ)

theorem blur (g x y : ℂ) :
    ‖g * x - y‖ ≤ ‖g - 1‖ * ‖x‖ + ‖x - y‖ := by
  simpa only [show g * x - x = (g - 1) * x by ring, norm_mul] using
    norm_sub_le_norm_sub_add_norm_sub (g * x) x y

variable {E : ℝ}

private theorem grey_step {n : ℕ} {u v P Q g h : ℂ} (he : Large E)
    (hu : ‖u - P‖ ≤ E ^ (-0.0103 : ℝ))
    (hv : ‖v - Q‖ ≤ E ^ (-0.0102 : ℝ) + (1 / 2 : ℝ) ^ n * 1e20)
    (hp : ‖P‖ ≤ 1e15) (hq : ‖Q‖ ≤ 1e15)
    (hg : ‖g - 1‖ ≤ tolerance E) (hh : ‖h - 1‖ ≤ tolerance E) :
    ‖0.5 * g * u + 0.5 * h * v - 0.5 * (P + Q)‖ ≤
      E ^ (-0.0102 : ℝ) + (1 / 2 : ℝ) ^ (n + 1) * 1e20 := by
  rw [mul_assoc, mul_assoc, ← mul_add, ← mul_sub, norm_mul, add_sub_add_comm]
  norm_num
  have s : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have t : ‖g * u - P‖ + ‖h - 1‖ * ‖v‖ ≤ E ^ (-0.0102 : ℝ) := by
    pay [blur g u P, hu, hp, hq, hv, s, he, hh, hg]
  rw [pow_succ]
  linarith only [norm_add_le (g * u - P) (h * v - Q), blur h v Q, hv, t]

variable {v : Vox Γ} {s : Value Γ.s} {n : ℕ} {z : ℂ}

private theorem grey_rec {tail : Expr Γ A} {j : A} {f : Fin n → Expr Γ A} {x : ℝ}
    (he : Large E) (hv : v.Close (tolerance E)) (hz : ‖z‖ ≤ 1e12)
    (ht : ‖tail.eval v s j‖ ≤ 1e15) (hx : |x| ≤ 1)
    (hf : ∀ i, ‖(f i).eval v s j - (sign (bitstream x i) : ℂ) * z‖ ≤ E ^ (-0.0103 : ℝ)) :
    ‖(grey tail f).eval v s j - x * z‖ ≤ E ^ (-0.0102 : ℝ) + (1 / 2 : ℝ) ^ n * 1e20 := by
  induction n generalizing x with
  | zero =>
    rw [grey, pow_zero, one_mul, add_comm]
    exact le_add_of_le_of_nonneg (by pay [ht, hx, hz]) (by pay [he])
  | succ n ih =>
    rw [grey, half, Expr.eval]
    have e : (x : ℂ) * z = 0.5 * ((sign (bitstream x 0) : ℂ) * z + shift x * z) := by
      rw [bitstream, Function.iterate_zero_apply, shift]
      push_cast
      ring
    rw [e, Complex.ofReal_ofScientific]
    refine grey_step he (hf 0) (ih (shift_le hx) ?_) ?_ ?_ (hv.gmix ..) (hv.gmix ..)
    · intro i
      rw [← bitstream_succ]
      exact hf i.succ
    · pay [hz, sign_norm (bitstream x 0)]
    · pay [hz, shift_le hx]

/-- Depth `n` decoder. Reuses the most significant term as a
harmless filler at the end of the cascade. -/
def decode [NeZero n] (f : Fin n → Expr Γ A) := grey (f 0) f

theorem decode_error [NeZero n] {f : Fin n → Expr Γ A} {j : A} {x : ℝ}
    (he : Large E) (hv : v.Close (tolerance E)) (hn : (1 / 2 : ℝ) ^ n ≤ E⁻¹)
    (hx : |x| ≤ 1) (hz : ‖z‖ ≤ 1e12)
    (hf : ∀ i, ‖(f i).eval v s j - (sign (bitstream x i) : ℂ) * z‖ ≤ E ^ (-0.0103 : ℝ)) :
    ‖(decode f).eval v s j - x * z‖ ≤ E ^ (-0.01015 : ℝ) := by
  have ht : ‖(f 0).eval v s j‖ ≤ 1e15 := by
    pay [hf 0, sign_norm (bitstream x (0 : Fin n)), hz, he]
  exact (grey_rec he hv hz ht hx hf).trans (by pay [he, hn])

theorem cheap_decode [NeZero n] {D} {f : Fin n → Expr Γ A}
    (h : ∀ i, Cheap D 3 (f i)) : Cheap D (4 * n + 3) (decode f) :=
  cheap_grey (h _) h

/-! ### Mask -/

def layer (k : Γ.b.I) (x : Expr Γ (Γ.b.P k)) := half x (.mul k x)

def mask (k : Γ.b.I) (x : Expr Γ (Γ.b.P k)) : ℕ → Expr Γ (Γ.b.P k)
  | 0 => x
  | n + 1 => layer k (mask k x n)

theorem cost_layer (k : Γ.b.I) (x : Expr Γ (Γ.b.P k)) :
    (layer k x).cost ≤ x.cost + 2 := by
  classical
  have h : x.nodes ⊆ (Expr.mul k x).nodes := by
    rw [Expr.nodes]
    exact Finset.subset_insert ..
  calc
    _ ≤ (Expr.mul k x).cost + 1 := by
      rw [Expr.cost, layer, half, Expr.nodes, Finset.union_eq_right.mpr h, Expr.cost]
      norm_cast
      exact Finset.card_insert_le ..
    _ ≤ _ := by linarith only [Expr.cost_mul k x]

theorem cheap_mask {k : Γ.b.I} {x : Expr Γ (Γ.b.P k)} {D b} (n : ℕ) (h : Cheap D b x) :
    Cheap D (b + 2 * n) (mask k x n) := by
  induction n with
  | zero => simpa [mask]
  | succ n ih =>
    rw [mask]
    refine ⟨.mix setting_half setting_half ih.fits ih.fits.mul, (cost_layer ..).trans ?_⟩
    rw [Nat.cast_succ]
    linarith only [ih.cost]

abbrev lag (E : ℝ) := E ^ (-0.0105 : ℝ)

def switch : Bool → ℂ
  | false => 0
  | true => 1

private theorem effect (he : Large E) (hv : v.Close (tolerance E)) {k : Γ.b.I}
    {j : Γ.b.P k} {b} (h : ‖v.bit k j - sign b‖ ≤ lag E)
    (x : Expr Γ (Γ.b.P k)) (s : Value Γ.s) :
    ∃ g : ℂ, ‖g - switch b‖ ≤ E ^ (-0.0103 : ℝ) ∧
      (layer k x).eval v s j = g * x.eval v s j := by
  let w t := v.gmix 0.5 0.5 x (.mul k x) t j
  refine ⟨0.5 * (w false + w true * v.multi k x j), ?_, ?_⟩
  · have hw t : ‖w t - 1‖ ≤ tolerance E := hv.gmix ..
    have e : switch b = 0.5 * (1 + 1 * (sign b : ℂ)) := by
      cases b <;> norm_num [switch, sign]
    rw [e, ← mul_sub]
    pay [show ‖(0.5 : ℂ)‖ ≤ 1 by norm_num, hw false, hw true, hv.multi k x j, h, sign_norm b, he,
      norm_sub_le_norm_sub_add_norm_sub (v.multi k x j) (v.bit k j) (sign b : ℂ)]
  · rw [layer, half, Expr.eval, Expr.eval, Complex.ofReal_ofScientific]
    dsimp [w]
    ring

section

variable (he : Large E) (hv : v.Close (tolerance E)) {k : Γ.b.I} {j : Γ.b.P k}
  {x : Expr Γ (Γ.b.P k)}

include he hv

private theorem glowing (h : ‖v.bit k j - sign true‖ ≤ lag E)
    (hn : n ≤ E ^ (0.000001 : ℝ)) (hz : ‖z‖ ≤ 0.1)
    (hx : ‖x.eval v s j - z‖ ≤ E ^ (-0.010 : ℝ)) :
    ‖(mask k x n).eval v s j - z‖ ≤ (n + 1) * E ^ (-0.010 : ℝ) := by
  induction n with
  | zero => simpa [mask]
  | succ n ih =>
    specialize ih ((Nat.cast_le.mpr n.le_succ).trans hn)
    obtain ⟨g, r, e⟩ := effect he hv h (mask k x n) s
    rw [switch] at r
    rw [Nat.cast_succ] at hn
    rw [mask, e, Nat.cast_succ, add_comm (_ + 1) 1, add_mul, one_mul]
    exact (blur ..).trans (add_le_add (by pay [r, he, ih, hz, hn]) ih)

private theorem faint (h : ‖v.bit k j - sign false‖ ≤ lag E)
    (hx : ‖x.eval v s j‖ ≤ 0.2) (n) :
    ‖(mask k x n).eval v s j‖ ≤ 0.2 * ((10 : ℝ) ^ n)⁻¹ := by
  induction n with
  | zero => simpa [mask]
  | succ n ih =>
    obtain ⟨g, r, e⟩ := effect he hv h (mask k x n) s
    rw [switch, sub_zero] at r
    rw [mask, e, pow_succ]
    pay [ih, he, r, show 0 < (10 : ℝ) ^ n by positivity]

end

variable {d : Dim} {T : Studio d}

theorem Funded.band (p : Funded T) (b) : Large (T.x.E b) := by
  constructor <;> pay [p.bank, p.leE b]

theorem reveals (p : Funded T) {b} {i : d.Paint b} {a : Spec d} {u}
    {k : Γ.b.I} {x : Expr Γ (Γ.b.P k)} {j : Γ.b.P k} {post : ℂ}
    (hv : v.Close (tolerance (T.x.E b)))
    (hp : ‖post - 1‖ ≤ tolerance (T.x.E b))
    (h : ‖v.bit k j - sign (a.live b i.2)‖ ≤ lag (T.x.E b))
    (hz : ‖aim T a u b i.2 i.1‖ ≤ 0.1)
    (hx : ‖x.eval v s j - aim T a u b i.2 i.1‖ ≤ T.x.E b ^ (-0.010 : ℝ)) :
    Hue T a u b i (post * (mask k x d.masks).eval v s j) := by
  have he := p.band b
  cases e : a.live b i.2 <;> rw [e] at h
  · have ht : ‖x.eval v s j‖ ≤ 0.2 := (PacketExpression.norm_close hx hz).trans (by pay [he])
    have f := faint he hv h ht d.masks
    have g : 1 ≤ (10 : ℝ) ^ d.masks := one_le_pow₀ (by norm_num)
    exact ⟨by pay [he, hp, f, g], by simp [e], fun _ => by pay [he, hp, f, g]⟩
  · have hn : d.masks ≤ T.x.E b ^ (0.000001 : ℝ) := by pay [p.bank, p.leE b, p.repetitions]
    have f := glowing he hv h hn hz hx
    have r := blur post ((mask k x d.masks).eval v s j) (aim T a u b i.2 i.1)
    refine ⟨?_, fun _ => ?_, by simp [e]⟩ <;> pay [f, r, he, hn, hz, hp]

end Decoder

/-!
## Scripts

Paper IV §GM.h5. Two different scripts:
* `draft` at ordinary sensitivity: reads the Ordinary bits and affine
  signal, produces paint strengths, and copies the Spectator bits.
* `prism` at spectator sensitivity: reads restored Spectator bits,
  produces paint strengths.
-/

open scoped PacketExpression.PayErrors

variable {d : Dim} (T : Studio d) (s : Spec d)

def pigments (b) : d.Pigment b → Bool
  | .inl i => s.live b i
  | .inr ((j, n), i) => bitstream (swatch T s b i j) n

def gradients : d.Gradient → Bool
  | ((j, n), (i, k)) => bitstream (gradient T s i k j) n

/-- Sign choices. -/
def trust : d.Pocket .ord ⊕ d.Pocket .spec → Bool :=
  Sum.elim (Sum.elim (pigments T s .ord) (gradients T s)) (pigments T s .spec)

def ideal (i : d.Wand) : ℂ := sign (Sum.elim (fun _ => true) (trust T s) i)

def specIdeal (i : d.Pocket .spec) : ℂ := ideal T s (.inr (.inr i))

private theorem cheap_bit {Γ : Ctx} {D} {k : Γ.b.I} (h : (Γ.b.P k).size ≤ D) :
    Cheap D 3 (Expr.bit k) := ⟨.bit h, by simp⟩

private theorem binary_error {Γ A n} [NeZero n] {f : Fin n → Expr Γ A}
    {v : Vox Γ} {u : Value Γ.s} {i : A} {x E : ℝ}
    (he : Large E) (hv : v.Close (tolerance E)) (hn : (1 / 2 : ℝ) ^ n ≤ E⁻¹)
    (hx : |x| ≤ 1)
    (hf : ∀ j, ‖(f j).eval v u i - sign (bitstream x j)‖ ≤ lag E) :
    ‖(decode f).eval v u i - x‖ ≤ E ^ (-0.01015 : ℝ) := by
  rw [← mul_one (x : ℂ)]
  refine decode_error he hv hn hx (by norm_num) fun j => ?_
  rw [mul_one]
  exact (hf j).trans (by pay [he])

abbrev satchel := T.deck.pocket .spec

def pack {X : Type} (B : Bundle X) (v : X → ℂ) : Value B.toFam :=
  fun i j => v (B.atPage i j)

/-! ### Spectator script -/

namespace Prism

abbrev ctx : Ctx := ⟨(satchel T).toFam, .zero⟩

abbrev inletBundle : Bundle (d.Pocket .spec) :=
  ((satchel T).sum .zero).relabel (Equiv.sumEmpty _ _)

abbrev tag : (ctx T).family.Slot ≃ d.Pocket .spec := (inletBundle T).slot

abbrev quiet : Value (ctx T).s := fun i => Empty.elim i

abbrev strap := pack (satchel T)

theorem ports (x : Value (ctx T).b) (s : Value (ctx T).s) :
    (ctx T).ports (tag T) x s = unroll (satchel T).slot x :=
  Ctx.ports_eq_iff.mpr
    ⟨fun i j => (unroll_tag (satchel T).slot x ⟨i, j⟩).symm, fun i => Empty.elim i⟩

theorem inlet (x : d.Pocket .spec → ℂ) :
    (ctx T).ports (tag T) (strap T x) (quiet T) = x :=
  Ctx.ports_eq_iff.mpr ⟨fun _ _ => rfl, fun i => Empty.elim i⟩

abbrev output := T.deck.paint .spec

def prism : Prog (ctx T) (output T).toFam := fun j =>
  mask (Γ := ctx T) (.inl ()) (decode (fun n : d.Depth => .bit (Γ := ctx T) (.inr (j, n)))) d.masks

variable {n w : ℕ} {δ Do Dt : ℝ}
    (q : Allowance d n δ Do Dt) (hw : Dt ≤ pages w)
include q hw

theorem budgeted : Budgeted w n (ctx T) d.K where
  fits := Fam.fits_sum.mpr ⟨(q.pocket_spec T.deck).fits.mono hw, Fam.fits_zero⟩
  count := by
    rw [Ctx.family, Fam.count_sum, ctx]
    simp only [Fam.count_zero, add_zero]
    refine (q.pocket_spec T.deck).count.trans ?_
    unfold quota
    pay [q.large, q.small]
  pos := NeZero.one_le
  rounds := by
    have : (d.K : ℝ) ≤ n := by pay [q.large, q.small, q.K]
    exact_mod_cast this

theorem priced : Priced w n (prism T) := by
  have h j : Cheap (pages w) (4 * d.K + 3 + 2 * d.masks) (prism T j) :=
    cheap_mask _ (cheap_decode (fun _ => cheap_bit (q.spec.trans hw)))
  refine ⟨(q.paint_spec T.deck).count.trans ?_,
    fun i => (h i).fits, fun i => (h i).cost.trans ?_⟩ <;>
    unfold quota <;> pay [q.large, q.small, q.K, q.masks]

omit q hw

theorem placement {w n} {z} (h : Placed T.mainCaps T.x.Et z w n (satchel T) T.pocket) :
    Placed T.mainCaps T.x.Et z w n (inletBundle T) T.pocket := by
  obtain ⟨L, g, e⟩ := h
  refine ⟨_, ⟨g.room, ?_⟩, e⟩
  rintro (i | i)
  · exact g.rects i
  · exact Empty.elim i

abbrev Echo := Voice (ctx T) (output T).toFam

def light (v : Echo T) (i : d.Paint .spec) := v.reply (prism T) (quiet T) i.1 i.2

theorem unroll_light (v : Echo T) :
    unroll (output T).slot (v.reply (prism T) (quiet T)) = light T v :=
  unroll_eq_iff.mpr fun _ _ => rfl

abbrev Near (x : Value (ctx T).b) := ApartBy (lag T.x.Et) x (strap T (specIdeal T s))

variable {T s}

theorem hue {v : Echo T} {x} {z : d.Z → ℂ}
    (p : Funded T) (hs : s.Ok T.x) (hz : ∀ k, ‖z k‖ ≤ 1e12)
    (hx : Near T s x) (hv : v.Fresh T.x.Et x) (i : d.Paint .spec) :
    Hue T s z .spec i (light T v i) := by
  rw [← hv.bit] at hx
  refine reveals p hv.close (hv.post ..) (hx (.inl ()) i.2) (p.aim_bound hs hz ..) ?_
  refine (binary_error (p.band .spec) hv.close (p.tail .spec) (p.swatch_bound hs ..) ?_).trans ?_
  · intro n
    erw [Expr.eval]
    exact hx (.inr (i.1, n)) i.2
  · pay [p.bank]

end Prism

/-! ### Ordinary script -/

namespace Draft

abbrev ctx : Ctx := ⟨T.deck.wand.toFam, .singleton T.deck.con.Z⟩

abbrev tag : (ctx T).family.Slot ≃ d.Hand := T.deck.hand.slot

abbrev commands := pack T.deck.wand

abbrev notes (z : d.Z → ℂ) : Value (ctx T).s := fun _ => z

theorem ports (w z) :
    (ctx T).ports (tag T) (commands T w) (notes T z) = Sum.elim w z :=
  Ctx.ports_eq_iff.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩

abbrev Pair (d : Dim) := d.Pocket .spec ⊕ d.Paint .ord

abbrev output : Bundle (Pair d) := (satchel T).sum (T.deck.paint .ord)

abbrev passKey (i : (satchel T).I) : (ctx T).b.I := .inr (.inr i)

abbrev ordinary (i : (T.deck.pocket .ord).I) : (ctx T).b.I := .inr (.inl i)

abbrev Raw := T.deck.Raw .ord
abbrev Mesh := (Raw T).prod T.deck.con.Z

abbrev flag := ordinary T (.inl (.inl ()))
abbrev index (j : Fin 3) (n : d.Depth) := ordinary T (.inl (.inr (j, n)))
abbrev key (j : Fin 3) (n : d.Depth) := ordinary T (.inr (j, n))

def swatchCode (j : Fin 3) : Expr (ctx T) (Raw T) :=
  decode (fun n => .bit (index T j n))

def cross : Expr (ctx T) (Mesh T) :=
  .broad Prod.snd (.src (Γ := ctx T) ())

def cueCode (j : Fin 3) : Expr (ctx T) (Mesh T) :=
  decode (fun n => .mul (key T j n) (cross T))

/-- The ordinary script. -/
def draft : Prog (ctx T) (output T).toFam
  | .inl i => .bit (passKey T i)
  | .inr j => mask (flag T) (.mix 1 1 (swatchCode T j) (.mean (cueCode T j))) d.masks

theorem priced {n w} {δ Do Dt} (q : Allowance d n δ Do Dt) (hw : Do ≤ pages w) :
    Priced w n (draft T) := by
  have one : Setting 1 := by constructor <;> norm_num
  have x : Cheap (pages w) 2 (cross T) := by
    refine ⟨.broad (q.gradient.trans hw) (@Proj.snd _ _ (Raw T).addr T.deck.con.Z.addr)
      (.src ((q.page T.deck .z).trans hw)), ?_⟩
    refine (Expr.cost_broad ..).trans ?_
    rw [Expr.cost_src]
    norm_num
  have h i : Cheap (pages w) (quota n) (draft T i) := by
    cases i with
    | inl i =>
      refine ⟨.bit (((q.pocket_spec T.deck).fits i).trans (q.le.trans hw)), ?_⟩
      rw [draft]
      erw [Expr.cost_bit]
      unfold quota; pay [q.large, q.small]
    | inr j =>
      have r : Cheap (pages w) (4 * d.K + 3) (swatchCode T j) :=
        cheap_decode (fun _ => cheap_bit (q.ord.trans hw))
      have b : Cheap (pages w) (4 * d.K + 3) (cueCode T j) := by
        refine cheap_decode (fun _ => ⟨x.fits.mul, (Expr.cost_mul ..).trans ?_⟩)
        exact (add_le_add_left x.cost 1).trans (by norm_num)
      have g : Cheap (pages w) (δ ^ 3) (Expr.mix 1 1 (swatchCode T j) (.mean (cueCode T j))) :=
        ⟨.mix one one r.fits b.fits.mean, (Expr.cost_mix ..).trans
          (by pay [r.cost, Expr.cost_mean (cueCode T j), b.cost, q.large, q.K])⟩
      have h := cheap_mask (k := flag T) d.masks g
      exact ⟨h.fits, h.cost.trans (by unfold quota; pay [q.large, q.small, q.masks])⟩
  refine ⟨?_, fun i => (h i).fits, fun i => (h i).cost⟩
  have e := (q.pocket_spec T.deck).mono le_rfl q.le
  exact (e.sum (q.paint_ord T.deck)).count.trans (by unfold quota; pay [q.large, q.small])

abbrev Echo := Voice (ctx T) (output T).toFam

/-- Forwarded spectator bits. Don't point at the launch variable:
makes causality automatic. -/
def pass (v : Echo T) : Value (satchel T).toFam :=
  fun i j => v.post (.inl i) j * v.vox.bit (passKey T i) j

abbrev seed (v : Echo T) := unroll (satchel T).slot (pass T v)

def ink (v : Echo T) (z : d.Z → ℂ) (i : d.Paint .ord) :=
  v.reply (draft T) (notes T z) (.inr i.1) i.2

theorem reply (v : Echo T) (z) :
    unroll (output T).slot (v.reply (draft T) (notes T z)) =
      Sum.elim (seed T v) (ink T v z) := by
  apply unroll_eq_iff.mpr
  rintro (i | j) k
  · rw [Voice.reply, draft]
    erw [Expr.eval]
    exact (unroll_tag (satchel T).slot (pass T v) ⟨i, k⟩).symm
  · rfl

structure Spoken (v : Echo T) : Prop where
  vox : v.vox.Close (tolerance T.x.Eo)
  bit : ApartBy (lag T.x.Eo) v.vox.bit (commands T (ideal T s))
  post i j : ‖v.post i j - 1‖ ≤ tolerance T.x.Eo

variable {T s}
variable {v : Echo T}
variable (p : Funded T) (hv : Spoken T s v)
include p hv

theorem seed_error (a) : ‖seed T v a - specIdeal T s a‖ ≤ T.x.Eo ^ (-0.010 : ℝ) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (satchel T).slot.surjective a
  rw [seed, unroll_tag, pass]
  let a := (satchel T).slot ⟨i, j⟩
  have h : ‖v.vox.bit (passKey T i) j - specIdeal T s a‖ ≤ lag T.x.Eo := hv.bit ..
  have g : ‖specIdeal T s a‖ ≤ 1 := (sign_norm _).le
  refine (mul_err_left ..).trans ?_
  pay [p.bank, h, g, hv.post (.inl i) j]

variable {z : d.Z → ℂ} (hs : s.Ok T.x) (hz : ∀ k, ‖z k‖ ≤ 1e12)

include hs in
theorem swatch_error (z i j) :
    ‖(swatchCode T j).eval v.vox (notes T z) i - swatch T s .ord i j‖ ≤
      T.x.Eo ^ (-0.01015 : ℝ) := by
  refine binary_error (p.band .ord) hv.vox (p.tail .ord) (p.swatch_bound hs ..) ?_
  intro n
  erw [Expr.eval]
  exact hv.bit ..

omit hv in
private theorem digit_step {b g x y z : ℂ}
    (hb : ‖b - x‖ ≤ lag T.x.Eo) (hg : ‖g - 1‖ ≤ tolerance T.x.Eo)
    (hx : ‖x‖ ≤ 1) (hy : ‖y - b‖ ≤ tolerance T.x.Eo) (hz : ‖z‖ ≤ 1e12) :
    ‖y * (g * z) - x * z‖ ≤ T.x.Eo ^ (-0.0103 : ℝ) := by
  rw [← mul_assoc, mul_comm y]
  pay [hb, hg, hx, hy, hz, p.bank, mul_err_left g y x, norm_sub_le_norm_sub_add_norm_sub y b x]

include hs hz

theorem cue_error (i j k) :
    ‖(cueCode T j).eval v.vox (notes T z) (i, k) - gradient T s i k j * z k‖ ≤
      T.x.Eo ^ (-0.01015 : ℝ) := by
  refine decode_error (p.band .ord) hv.vox (p.tail .ord)
    (p.gradient_bound hs ..) (hz k) fun n => ?_
  erw [Expr.eval, cross, Expr.eval, Expr.eval]
  exact digit_step p (b := v.vox.bit (key T j n) (i, k))
    (hv.bit ..) (hv.vox.gbroad ..) (sign_norm _).le (hv.vox.multi ..) (hz k)

theorem mean_error (i j) :
    ‖(cueCode T j).mean.eval v.vox (notes T z) i - stripe T s z i j‖ ≤
      T.x.Eo ^ (-0.0101 : ℝ) := by
  let m := T.deck.con.Z.size
  have hm : 1 ≤ m := Alf.one_le_size _
  have sw : stripe T s z i j = (∑ k, (gradient T s i k j : ℂ) * z k) / (m : ℂ) := by
    rw [stripe, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (m : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hm).ne'
    rw [eq_div_iff this, gradient, Complex.ofReal_mul]
    change _ = (m : ℂ) * _ * _
    ring
  rw [sw, Expr.eval, ← sub_div]
  erw [← Finset.sum_sub_distrib]
  rw [norm_div]
  refine (div_le_div_of_nonneg_right
    (sum_bound (A := T.x.Eo ^ (-0.0101 : ℝ)) ?_) (norm_nonneg _)).trans ?_
  · intro k
    refine (mul_err_left ..).trans ?_
    pay [cue_error p hv hs hz i j k, p.gradient_bound hs i k j, hz k, p.bank,
      hv.vox.gmean (cueCode T j) i k]
  · change m * _ / ‖(m : ℂ)‖ ≤ _
    pay [hm, p.bank]

omit hv hs hz in
private theorem mix_step {g h x y a b : ℂ}
    (hg : ‖g - 1‖ ≤ tolerance T.x.Eo) (hh : ‖h - 1‖ ≤ tolerance T.x.Eo)
    (hx : ‖x - a‖ ≤ T.x.Eo ^ (-0.01015 : ℝ)) (hy : ‖y - b‖ ≤ T.x.Eo ^ (-0.0101 : ℝ))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 0.01) :
    ‖g * x + h * y - (a + b)‖ ≤ T.x.Eo ^ (-0.010 : ℝ) := by
  rw [add_sub_add_comm]
  pay [p.bank, hg, hh, hx, hy, ha, hb, mul_err_left g x a, mul_err_left h y b]

theorem hue (i : d.Paint .ord) : Hue T s z .ord i (ink T v z i) := by
  obtain ⟨j, i⟩ := i
  erw [ink, Voice.reply]
  dsimp only
  rw [draft]
  refine reveals p hv.vox (hv.post ..) (hv.bit ..) (p.aim_bound hs hz ..) ?_
  erw [Expr.eval, Complex.ofReal_one, one_mul, one_mul, aim]
  refine mix_step p (hv.vox.gmix ..) (hv.vox.gmix ..)
    (swatch_error p hv hs z i j) (mean_error p hv hs hz i j) ?_ (p.stripe_bound hs hz i j)
  rw [Complex.norm_real]
  exact p.swatch_bound hs .ord i j

end Draft
end StableCascade.PacketWriting

end

end OAI.MathematicalPhysics.NavierStokes
