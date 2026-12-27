module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Mask.Flow
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A matrix of spectral tests

Use rows and columns affine in the time shifts; analyticity and
separability of the spectral response make it easy to control dual
peeks. Applies to detecting single power sums, and also capturing
discrepancy in aggregate. We allow row and column weights on both
sides of the test; for growing weights, charge against a depth shift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set Kernel
open Complex (I)

structure Panel (ι : Type) where
  Y : ℝ                       -- central ordinate
  b : ℝ                       -- height radius
  d : ℝ                       -- excess depth
  θ : ℝ                       -- depth shift
  a : ℝ                       -- right edge
  h : ℝ                       -- pulse window
  lo : ℝ                      -- time domain
  w : ℝ
  J : ℝ → ℂ                   -- modulator
  u : ι → ℝ                   -- row and column shifts
  v : ι → ℝ
  f : ι → ℂ                   -- row and column weights
  g : ι → ℂ

namespace Panel

variable {ι : Type} (p : Panel ι)

def t (i j : ι) : ℝ := p.u i + p.v j

def gain (i j : ι) : ℂ := p.f i * p.g j

def region : Set ℂ := box p.Y p.b (p.θ+p.d)

def offset (z : ℂ) : ℂ := z - I*p.Y

def raw (x : ℂ) : Mat ι :=
  Matrix.of fun i j => p.gain i j * chord p.b p.h p.J (p.t i j) x


def project (z : ℂ) : ℂ := land (p.θ+p.d) p.a (p.offset z)

def taper (z : ℂ) : ℝ := shade p.b p.d p.θ (p.offset z)

def sample (z : ℂ) : Mat ι :=
  (p.taper z : ℂ) • p.raw (p.project z)

def cost : ℝ := 10^7 * p.w * exp (p.w*(p.a+p.θ)) / p.b

structure Form : Prop where
  b1 : 1 ≤ p.b
  depth : 0 < p.d
  shift : 0 ≤ p.θ
  right : 0 ≤ p.a
  cap : p.a + p.θ ≤ 1
  h1 : 1 ≤ p.h
  low : 1 ≤ p.lo
  ok : p.lo ≤ p.w
  clock : ∀ i j, p.lo + p.h ≤ p.t i j ∧ p.t i j + p.h ≤ p.w
  level : ∀ i j, ‖p.gain i j‖ ≤ exp ((p.t i j - p.h)*p.θ)
  click : Click p.b p.J

def left (x : ℂ) (i : ι) : ℂ := p.f i * Complex.exp (p.u i * x)
def rightCol (x : ℂ) (j : ι) : ℂ :=
  p.g j * Complex.exp (p.v j * x) * Fan.forth (pulse p.b p.h p.J) x
def column (z : ℂ) := p.left (p.project z)

theorem raw_rank (x : ℂ) (i j : ι) : p.raw x i j = p.left x i * p.rightCol x j := by
  rw [raw, Matrix.of_apply, gain, chord, t, left, rightCol, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem sample_kill [Fintype ι] [DecidableEq ι] (z : ℂ) (P : Mask ι)
    (hz : P.kills (p.column z)) : P.peek (p.sample z) = 0 := by
  rw [sample, map_smul, P.rank_kill _ _ (p.raw_rank _) hz, smul_zero]

theorem offset_re (z : ℂ) : (p.offset z).re = z.re := by simp [offset]

def loss (x : ℝ) (i j : ι) : ℝ :=
  (p.t i j - p.h)*p.θ + (p.t i j*x + p.h*|x|)

namespace Form

variable {p} (e : Form p)
include e

theorem bpos : 0 < p.b := lt_of_lt_of_le zero_lt_one e.b1
theorem hp : 0 < p.h := lt_of_lt_of_le zero_lt_one e.h1
theorem lp : 0 < p.lo := lt_of_lt_of_le zero_lt_one e.low
theorem w1 : 1 ≤ p.w := e.low.trans e.ok
theorem wp : 0 < p.w := lt_of_lt_of_le zero_lt_one e.w1

theorem cost_pos : 0 < p.cost := by
  have := e.wp
  have := e.bpos
  unfold cost
  positivity

theorem loss_near {x : ℝ} (hx : p.θ+x ≤ 0) (i j : ι) :
    p.loss x i j ≤ p.lo * (p.θ+x) := by
  rw [loss, abs_of_nonpos (by linarith [e.shift] : x ≤ 0)]
  calc
    _ = (p.t i j-p.h)*(p.θ+x) := by ring
    _ ≤ _ := mul_le_mul_of_nonpos_right (by linarith [(e.clock i j).1]) hx

theorem loss_le {x a : ℝ} (ha : 0 ≤ a) (hx : x ≤ a) (i j : ι) :
    p.loss x i j ≤ p.w * (a+p.θ) := by
  rw [loss, add_comm a, mul_add]
  obtain ⟨hl,hu⟩ := e.clock i j
  have tm : 0 ≤ p.t i j - p.h := by linarith [e.low]
  refine add_le_add (mul_le_mul_of_nonneg_right (by linarith [e.h1]) e.shift) ?_
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, ← add_mul]
    exact mul_le_mul hu hx h e.wp.le
  · rw [abs_of_nonpos h, mul_neg, ← sub_eq_add_neg, ← sub_mul]
    exact (mul_nonpos_of_nonneg_of_nonpos tm h).trans (mul_nonneg e.wp.le ha)

theorem raw_bound (x : ℂ) (i j : ι) :
    ‖p.raw x i j‖ ≤ exp (p.loss x.re i j) * (10^5 / p.b) := by
  rw [raw, Matrix.of_apply, norm_mul, loss, exp_add, mul_assoc]
  exact mul_le_mul (e.level ..) (e.click.chord_bound e.hp _ _) (norm_nonneg _) (exp_pos _).le

theorem raw_tail (bh : 128 ≤ p.b*p.h) (x : ℂ) (hx : p.b / 2 ≤ ‖x‖) (i j : ι) :
    ‖p.raw x i j‖ ≤ 2*p.h * exp (p.loss x.re i j) *
      (p.b / (16*‖x‖)) ^ layers p.b p.h := by
  rw [raw, Matrix.of_apply, norm_mul, loss, exp_add]
  grw [e.level, e.click.chord_tail e.bpos e.hp bh _ _ hx]
  exact le_of_eq (by ring)

theorem sample_eq {z : ℂ} (hz : z.re ≤ p.a) :
    p.sample z = (p.taper z : ℂ) • p.raw (p.offset z) := by
  rw [sample]
  by_cases h : p.taper z = 0
  · simp [h]
  rw [project, land_eq e.bpos e.depth h (by simpa only [offset_re])]

variable [Fintype ι] [DecidableEq ι]

theorem diff_peek (P : Mask ι) : Differentiable ℂ (fun x => P.peek (p.raw x)) := by
  simp only [P.peek_sum, raw, Matrix.of_apply]
  refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => ?_
  exact ((differentiable_const _).mul (e.click.diff_chord e.hp _)).mul (differentiable_const _)

theorem test (hdw : 1 ≤ p.w*p.d) (P : Mask ι) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    Test p.region (Fintype.card ι * p.cost) (fun z => (ζ * P.peek (p.sample z)).re) := by
  simp_rw [sample, map_smul, smul_eq_mul, mul_left_comm ζ]
  let F := fun x => ζ * P.peek (p.raw x)
  let C := Fintype.card ι * (exp (p.w*(p.a+p.θ)+1) * (10^5 / p.b))
  have bp := e.bpos
  have wp := e.wp
  refine shade_test (θ := p.θ) (a := p.a) (F := F) (C := C) e.b1 e.depth e.w1 hdw
    ((differentiable_const _).mul (e.diff_peek P)) ?_ ?_ p.Y
  · intro x hx
    dsimp [F,C]
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hζ).trans ?_
    refine P.rank_bound _ _ (p.raw_rank x) (fun i j => ?_)
    have al : 0 ≤ p.a + 1/p.w := add_nonneg e.right (by positivity)
    grw [e.raw_bound, e.loss_le al hx]
    rw [add_right_comm p.a, mul_add, mul_one_div_cancel wp.ne']
  · unfold C cost
    rw [exp_add]
    grw [Real.exp_one_lt_three.le]
    calc
      _ = Fintype.card ι * ((4 * 3 * 10^5) * p.w * exp (p.w*(p.a+p.θ)) / p.b) := by ring
      _ ≤ _ := by gcongr; norm_num

end Form
end Panel

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
