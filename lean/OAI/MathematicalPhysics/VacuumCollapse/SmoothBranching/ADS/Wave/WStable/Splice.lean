module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Basics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseModes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.Euclidean
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The low secular splice

Interface between ADS `hstable` (stability at the primary) and the low-frequency
reversal. This file gives:

* amplitude space `Tune` and the signed imaginary unit `Tune.J`;
* `Spool`: a time-dependent Hamiltonian B on this space and a stability
  certificate (requirements `Spool.Fits`);
* `Spool.listen`: leading readout after summing against the ultra expansion.

Frequencies in this file are **Past-signed**, i.e. in the reversal time of
ADS X–Y; positive means temporal dependence exp(−i n t) with n > 0.
Thus a positive-frequency forward graviton gets an index of negative sign here.
The amplitudes are interaction-picture, with those temporal phases removed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open Ultra Years
open scoped Real ContDiff ComplexConjugate InnerProductSpace

/-- Signed mode. -/
abbrev Tone := Sense × GMode

def Tone.flip (i : Tone) : Tone := (-i.1, i.2)

def Tone.vol (i : Tone) : ℕ := i.2.freq

def Tone.freq (i : Tone) : ℤ :=
  match i.1 with
  | .pos => i.vol
  | .neg => -i.vol

/-- Spatial-inversion sign. -/
def Tone.parity (i : Tone) : ℝ := (-1) ^ i.2.1

section
variable [Request] [Design] [Moment]

/-- Mode through the medium cutoff. -/
@[ext] structure Cal where
  tone : Tone
  le : tone.vol ≤ mid
  deriving DecidableEq

namespace Cal

def vol (i : Cal) := i.tone.vol

def sign (i : Cal) := i.tone.1

def freq (i : Cal) := i.tone.freq

def parity (i : Cal) := i.tone.parity

def flip (i : Cal) : Cal := ⟨i.tone.flip, i.le⟩

@[simp] theorem flip_flip (i : Cal) : i.flip.flip = i := by
  rcases i with ⟨⟨s, j⟩, h⟩
  cases s <;> rfl

private abbrev Bin := Fin (⌊mid⌋₊ + 5)

private def emb : Cal ↪ (Sense × Bin × Bin × Bin) where
  toFun
  | ⟨⟨s, n, i, j⟩, h⟩ =>
      have hn : n + 3 ≤ ⌊mid⌋₊ := Nat.le_floor h
      (s, ⟨n, by omega⟩, ⟨i, by omega⟩, ⟨j, by omega⟩)
  inj' := by
    rintro ⟨⟨s, n, i, j⟩, h⟩ ⟨⟨s', n', i', j'⟩, h'⟩ H
    simp only [Prod.mk.injEq, Fin.mk.injEq] at H
    rcases H with ⟨rfl, rfl, hi, hj⟩
    cases Fin.ext hi
    cases Fin.ext hj
    rfl

instance finite : Finite Cal := Finite.of_injective _ emb.injective

instance : Fintype Cal := Fintype.ofFinite Cal

theorem card_le : Fintype.card Cal ≤ 2 * (⌊mid⌋₊ + 5) ^ 3 := by
  refine (Fintype.card_le_of_injective _ emb.injective).trans ?_
  simp only [Fintype.card_prod, Bin, Fintype.card_fin, show Fintype.card Sense = 2 by decide]
  exact le_of_eq (by ring)

end Cal

/-- Medium-cutoff amplitudes with both signs. -/
abbrev Tune := EuclideanSpace ℂ Cal

abbrev Tune.Op := Tune →L[ℂ] Tune

namespace Tune

/-- Diagonal multiplier. -/
def diag (v : Cal → ℂ) : Tune.Op :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => v i * x i)
      map_add' := fun _ _ => by ext i; exact mul_add _ _ _
      map_smul' := fun r _ => by ext i; exact mul_left_comm _ r _ }

def cut (q : ℝ) : Tune.Op := diag fun i => if i.vol ≤ q then 1 else 0

/-- Inversion. -/
def inv : Tune.Op := diag fun i => i.parity

/-- i times frequency sign. -/
def J : Tune.Op := diag fun i => Complex.I * i.sign.val

/-- Conjugation switching signs. -/
def rev : Tune →L[ℝ] Tune :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => conj (x i.flip))
      map_add' := fun _ _ => by ext i; exact map_add _ _ _
      map_smul' := fun r x => by
        ext i
        change conj ((r : ℂ) * x i.flip) = (r : ℂ) * conj (x i.flip)
        rw [map_mul, Complex.conj_ofReal] }

/-- Reality projection. -/
def re : Tune →L[ℝ] Tune := (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ Tune + rev)

/-- Reality condition. -/
def real (x : Tune) : Prop := rev x = x

def one (i : Cal) : Tune := EuclideanSpace.single i 1

/-- Symmetries required of energy and Hamiltonian. -/
structure Proper (A : Tune.Op) : Prop where
  symm (x y : Tune) : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ
  rev (x : Tune) : Tune.rev (A x) = A (Tune.rev x)
  inv (x : Tune) : Tune.inv (A x) = A (Tune.inv x)

end Tune

/-! ### Elementary amplitude algebra -/

namespace Cal

@[simp] theorem vol_flip (i : Cal) : i.flip.vol = i.vol := rfl

@[simp] theorem sign_flip (i : Cal) : i.flip.sign = -i.sign := rfl

@[simp] theorem parity_flip (i : Cal) : i.flip.parity = i.parity := rfl

@[simp] theorem abs_parity (i : Cal) : |i.parity| = 1 := by simp [parity, Tone.parity]

@[simp] theorem freq_flip (i : Cal) : i.flip.freq = -i.freq := by
  rcases i with ⟨⟨s, _⟩, _⟩
  cases s
  · rfl
  · exact (neg_neg _).symm

theorem freq_real (i : Cal) : (i.freq : ℝ) = i.sign.val * i.vol := by
  rcases i with ⟨⟨s, _⟩, _⟩
  cases s <;> simp [freq, Tone.freq, vol, sign, Sense.val]

@[simp] theorem abs_freq_real (i : Cal) : |(i.freq : ℝ)| = i.vol := by
  rw [freq_real, abs_mul, Sense.abs_val, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]

end Cal

namespace Tune

theorem diag_apply (v : Cal → ℂ) (x : Tune) (i : Cal) :
    diag v x i = v i * x i := rfl

theorem cut_apply (q : ℝ) (x : Tune) (i : Cal) :
    cut q x i = if i.vol ≤ q then x i else 0 := by
  rw [cut, diag_apply, ite_mul, one_mul, zero_mul]

theorem J_apply (x : Tune) (i : Cal) :
    J x i = Complex.I * i.sign.val * x i := rfl

theorem inv_apply (x : Tune) (i : Cal) :
    inv x i = i.parity * x i := rfl

theorem rev_apply (x : Tune) (i : Cal) :
    rev x i = conj (x i.flip) := rfl

theorem re_eq (x : Tune) :
    re x = (2 : ℝ)⁻¹ • (x + rev x) := rfl

theorem rev_smul (c : ℂ) (x : Tune) :
    rev (c • x) = conj c • rev x := by
  ext i
  exact map_mul _ _ _

theorem one_apply (i j : Cal) :
    one i j = if j = i then 1 else 0 := by
  simp [one, EuclideanSpace.single, PiLp.single_apply]

theorem inner_one_left (i : Cal) (x : Tune) :
    ⟪one i, x⟫_ℂ = x i := by
  rw [one, EuclideanSpace.inner_single_left, map_one, one_mul]

@[simp] theorem norm_one (i : Cal) : ‖one i‖ = 1 := by
  simp [one, EuclideanSpace.single]

theorem sum_one (x : Tune) :
    ∑ i, x i • one i = x := by
  ext i
  simp [one_apply]

@[simp] theorem rev_rev (x : Tune) : rev (rev x) = x := by
  ext i
  rw [rev_apply, rev_apply, Cal.flip_flip, starRingEnd_self_apply]

@[simp] theorem inv_inv (x : Tune) : inv (inv x) = x := by
  ext i
  rw [inv_apply, inv_apply, ← mul_assoc, ← Complex.ofReal_mul, ← sq, ← sq_abs,
      Cal.abs_parity, one_pow, Complex.ofReal_one, one_mul]

@[simp] theorem J_J (x : Tune) : J (J x) = -x := by
  ext i
  change _ = -x i
  rw [J_apply, J_apply, ← mul_assoc, ← sq, mul_pow, Complex.I_sq,
    ← Complex.ofReal_pow, ← sq_abs, Sense.abs_val, one_pow, Complex.ofReal_one,
    mul_one, neg_one_mul]

theorem cut_cut (p q : ℝ) (x : Tune) : cut p (cut q x) = cut (min p q) x := by
  ext i
  simp only [cut_apply, le_min_iff, ite_and]

theorem rev_inv (x : Tune) : rev (inv x) = inv (rev x) := by
  ext i
  rw [rev_apply, inv_apply, map_mul, Complex.conj_ofReal, Cal.parity_flip]
  rfl

theorem rev_J (x : Tune) : rev (J x) = J (rev x) := by
  ext i
  rw [rev_apply, J_apply, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Cal.sign_flip, Sense.val_neg, Complex.ofReal_neg, neg_mul_neg]
  rfl

theorem rev_cut (q : ℝ) (x : Tune) : rev (cut q x) = cut q (rev x) := by
  ext i
  rw [rev_apply, cut_apply, Cal.vol_flip, apply_ite (starRingEnd ℂ), map_zero, cut_apply, rev_apply]

theorem diag_diag (a b : Cal → ℂ) (x : Tune) : diag a (diag b x) = diag b (diag a x) := by
  ext i
  exact mul_left_comm _ _ _

theorem inv_J (x : Tune) : inv (J x) = J (inv x) := diag_diag ..

theorem inv_cut (q : ℝ) (x : Tune) : inv (cut q x) = cut q (inv x) := diag_diag ..

theorem J_cut (q : ℝ) (x : Tune) : J (cut q x) = cut q (J x) := diag_diag ..

theorem real_re (x : Tune) : real (re x) := by
  rw [real, re_eq, map_smul, map_add, rev_rev, add_comm]

theorem real.re {x : Tune} (hx : real x) : re x = x := by
  rw [re_eq, hx, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem real.inv {x : Tune} (hx : real x) : real (inv x) := by rw [real, rev_inv, hx]

theorem real.J {x : Tune} (hx : real x) : real (J x) := by rw [real, rev_J, hx]

theorem real.cut {x : Tune} (hx : real x) (q : ℝ) : real (cut q x) := by
  rw [real, rev_cut, hx]

theorem diag_inner (a b : Cal → ℂ) (h : ∀ i, conj (a i) = b i) (x y : Tune) :
    ⟪diag a x, y⟫_ℂ = ⟪x, diag b y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, diag_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul, h]
  ac_rfl

theorem inv_inner (x y : Tune) : ⟪inv x, y⟫_ℂ = ⟪x, inv y⟫_ℂ :=
  diag_inner _ _ (fun _ => Complex.conj_ofReal _) _ _

theorem cut_inner (q : ℝ) (x y : Tune) : ⟪cut q x, y⟫_ℂ = ⟪x, cut q y⟫_ℂ := by
  refine diag_inner _ _ (fun i => ?_) _ _
  split
  · exact map_one _
  · exact map_zero _

theorem J_inner (x y : Tune) : ⟪J x, y⟫_ℂ = - ⟪x, J y⟫_ℂ := by
  have h : -J y = diag (fun i => -(Complex.I * i.sign.val)) y := by
    ext i
    exact (neg_mul _ _).symm
  rw [← inner_neg_right, h]
  refine diag_inner _ _ (fun i => ?_) _ _
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

@[simp] theorem inner_rev_rev (x y : Tune) : ⟪rev x, rev y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let e : Cal ≃ Cal := ⟨Cal.flip, Cal.flip, Cal.flip_flip, Cal.flip_flip⟩
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  rw [rev_apply, rev_apply, RCLike.inner_apply, RCLike.inner_apply,
    starRingEnd_self_apply, mul_comm]
  rfl

@[simp] theorem norm_rev (x : Tune) : ‖rev x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_rev_rev, ← norm_eq_sqrt_re_inner]

@[simp] theorem norm_inv (x : Tune) : ‖inv x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inv_inner, inv_inv, ← norm_eq_sqrt_re_inner]

@[simp] theorem norm_J (x : Tune) : ‖J x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), J_inner, J_J, inner_neg_right,
    neg_neg, ← norm_eq_sqrt_re_inner]

theorem norm_cut_le (q : ℝ) (x : Tune) : ‖cut q x‖ ≤ ‖x‖ := by
  rcases (norm_nonneg (cut q x)).eq_or_lt with h | h
  · exact h.ge.trans (norm_nonneg _)
  · rw [← mul_le_mul_iff_of_pos_right h, ← inner_self_eq_norm_mul_norm (𝕜 := ℂ),
      cut_inner, cut_cut, min_self]
    exact re_inner_le_norm ..

theorem norm_re_le (x : Tune) : ‖re x‖ ≤ ‖x‖ := by
  rw [re_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr zero_lt_two),
    inv_mul_le_iff₀ zero_lt_two, two_mul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_rev _).le)

end Tune

/-! ### Stability certificate -/

/-- Secular Hamiltonian and certificate data. -/
structure Spool [Dial] where
  B : ℝ → Tune.Op
  G : ℝ → Tune.Op
  L : ℝ → Tune →L[ℝ] Dial.V
  A : Dial.V →L[ℝ] Dial.V
  seed : Dial.V →L[ℝ] Tune

section
variable [Dial] [Tempo]

namespace Spool

variable (s : Spool)

/-- Energy at time t. -/
def energy (t : ℝ) (x : Tune) : ℝ := (⟪x, s.G t x⟫_ℂ).re

/-- Right side of secular equation. -/
def rhs (t : ℝ) (x : Tune) : Tune := Tune.J (s.B t x)

def leak : ℝ := (cost ^ 100000)⁻¹

/-- Pointwise requirements. L gives ultra coordinates. G is allowed to be
degenerate; in combination they control real amplitudes. Backwards evolution
of energy can grow at most at rate 2g on the slow clock, while ultra coordinates
expand at rate at least g there (both assertions modulo very small coupling). -/
structure FitsAt (s : Spool) (t : ℝ) : Prop where
  norm_B : ‖s.B t‖ ≤ M ^ (0.99 : ℝ)
  norm_G : ‖s.G t‖ ≤ cost
  norm_L : ‖s.L t‖ ≤ cost
  deriv_B : ‖deriv s.B t‖ ≤ M ^ (1.8 : ℝ)
  deriv_G : ‖deriv s.G t‖ ≤ M ^ (0.99 : ℝ)
  deriv_L : ‖deriv s.L t‖ ≤ M ^ (0.99 : ℝ)
  proper_B : Tune.Proper (s.B t)
  proper_G : Tune.Proper (s.G t)
  re_L (x : Tune) : s.L t (Tune.re x) = s.L t x
  odd_L (x : Tune) : s.L t (Tune.inv x) = -s.L t x
  low_L (x : Tune) : s.L t (Tune.cut low x) = s.L t x
  low_G (x : Tune) : Tune.cut low (s.G t x - x) = s.G t x - x
  band_B (i j : Cal) : low < |(i.freq : ℝ) - j.freq| → s.B t (Tune.one j) i = 0
  psd (x : Tune) : 0 ≤ s.energy t x
  lower (x : Tune) : Tune.real x → cost⁻¹ * ‖x‖ ^ 2 ≤ s.energy t x + ‖s.L t x‖ ^ 2
  growth_L (x : Tune) :
    ‖(deriv s.L t) x + s.L t (s.rhs t x) - sigma • s.A (s.L t x)‖ ≤
      sigma * leak * ‖x‖
  growth_G (x : Tune) :
    (⟪x, (deriv s.G t) x⟫_ℂ).re + 2 * (⟪s.G t x, s.rhs t x⟫_ℂ).re ≤
      2 * g * sigma * s.energy t x + sigma * leak * ‖x‖ ^ 2

/-- Certificate of secular stability, with a right inverse at launch time. -/
structure Fits (s : Spool) : Prop where
  smooth_B : ContDiff ℝ ∞ s.B
  smooth_G : ContDiff ℝ ∞ s.G
  smooth_L : ContDiff ℝ ∞ s.L
  point {t : ℝ} : |t| ≤ m⁻¹ → s.FitsAt t
  norm_A : ‖s.A‖ ≤ cost
  expands (u : Dial.V) : g * ‖u‖ ^ 2 ≤ ⟪u, s.A u⟫_ℝ
  norm_seed : ‖s.seed‖ ≤ cost
  real_seed (u : Dial.V) : Tune.real (s.seed u)
  odd_seed (u : Dial.V) : Tune.inv (s.seed u) = -s.seed u
  low_seed (u : Dial.V) : Tune.cut low (s.seed u) = s.seed u
  right_inv (u : Dial.V) : s.L 0 (s.seed u) = u

/-- Back-propagate expanding coordinates. -/
def discount (t : ℝ) : Dial.V →L[ℝ] Dial.V :=
  NormedSpace.exp ((-sigma * t) • s.A)

/-- Sum the discounted expanding coordinates through (not including) window n,
with modal observations r supplied separately. -/
def listen (r : ℕ → Tune) (n : ℕ) : Dial.V :=
  Real.sqrt sigma • ∑ j ∈ Finset.Ico 10 n,
    s.discount (2 * π * j) (s.L (2 * π * j) (-Tune.J (r j)))

end Spool
end
end

class Rack [Request] [Design] [Scene] [Dial] where
  spool [UIdx] : Spool

export Rack (spool)

class RackOK [Request] [Design] [Scene] [Dial] [Rack] [Pace] : Prop where
  fits : Ev spool.Fits

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
