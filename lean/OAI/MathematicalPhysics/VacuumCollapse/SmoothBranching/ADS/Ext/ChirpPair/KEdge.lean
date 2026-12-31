module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore

/-!
# Elementary edges for conormal integration

Here are the elementary kernels we allow in the averaging/precision
calculations for the compact region (compare bchirp on conormal kernels).

* In ruling coordinates there is a signature `sig g`. Its two components
  correspond to the two coordinates in the convex chirp: its slope
  coordinate and the `w`, possibly rescaled. We
  parameterize by the slope.
* A ruling move, here called an edge, integrates from a point against a test
  function of the signature difference at some scale. The most important
  case is an annulus with indicated sign (`Ann`); then, for example, by
  imposing conditions on the support of the input, we can ensure this
  operator has the right propagation.
* `W` is a width parameter. Width zero means the testing is smooth on
  the unit scale (analytic on width 0 disks); allowing a positive width
  helps pay for conditioning losses.
* No normalization of the output is needed. We're interested in *exact*
  preservation of things like analyticity properties; we don't use
  conditioning estimates for the size.

The kernels used here are very simple; this helps explain what can happen
in an averaging calculation. In particular, we'll be able to do a lot by
just splitting off a single edge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

inductive Side
  | plus
  | minus
deriving DecidableEq

def Side.opposite : Side → Side
  | plus => minus
  | minus => plus

instance : Neg Side := ⟨Side.opposite⟩

@[simp] theorem Side.neg_plus : -plus = minus := rfl
@[simp] theorem Side.neg_minus : -minus = plus := rfl
@[simp] theorem Side.neg_neg (s : Side) : - -s = s := by cases s <;> rfl

variable [Zoom]

def Side.sign : Side → K
  | plus => 1
  | minus => -1

@[simp] theorem Side.sign_plus : plus.sign = 1 := rfl
@[simp] theorem Side.sign_minus : minus.sign = -1 := rfl
theorem Side.sign_neg (s : Side) : (-s).sign = -s.sign := by cases s <;> simp
theorem Side.abs_sign (s : Side) : |s.sign| = 1 := by cases s <;> simp

def sig (g : K → K) (x : K) : K × K := (x, g x)

def gap (g : K → K) (d x y : K) : K × K :=
  d⁻¹ • (sig g y - sig g x)

def kernel (g : K → K) (χ : K × K → KC) (d x y : K) : KC :=
  χ (gap g d x y)

structure Disk (W : ℝ) (χ : K × K → KC) : Prop where
  uniform : UniformZ W χ
  support {p} : χ p ≠ 0 → |p.1| ≤ 2

structure Ann (W : ℝ) (s : Side) (χ : K × K → KC) : Prop extends Disk W χ where
  separation {p} : χ p ≠ 0 → 1 / 2 ≤ s.sign * p.1

def edge (g : K → K) (χ : K × K → KC) (d x : K) (f : K → KC) : KC :=
  ∫ᶻ y, kernel g χ d x y * f y

variable {W : ℝ} {s : Side} {χ : K × K → KC} {g : K → K} {d x y : K}

theorem gap_fst : (gap g d x y).1 = (y - x) / d := by
  rw [div_eq_inv_mul]; rfl

theorem gap_snd : (gap g d x y).2 = (g y - g x) / d := by
  rw [div_eq_inv_mul]; rfl

theorem gap_add (g : K → K) (d x y z : K) :
    gap g d x y + gap g d y z = gap g d x z := by
  unfold gap
  rw [← smul_add, add_comm, sub_add_sub_cancel]

theorem neg_gap (g : K → K) (d x y : K) :
    -gap g d x y = gap g d y x := by
  unfold gap
  rw [← smul_neg, neg_sub]

theorem Disk.bound (D : Disk W χ) (hd : 0 < d) (h : kernel g χ d x y ≠ 0) :
    |y - x| ≤ 2 * d := by
  have a := D.support (p := gap g d x y) h
  rwa [gap_fst, abs_div, abs_of_pos hd, div_le_iff₀ hd] at a

theorem Ann.lower (A : Ann W s χ) (hd : 0 < d) (h : kernel g χ d x y ≠ 0) :
    d / 2 ≤ s.sign * (y - x) := by
  have a := A.separation (p := gap g d x y) h
  rwa [gap_fst, ← mul_div_assoc, le_div_iff₀ hd, div_mul_eq_mul_div, one_mul] at a

theorem edge_congr {f f' : K → KC}
    (h : ∀ y, kernel g χ d x y ≠ 0 → f y = f' y) :
    edge g χ d x f = edge g χ d x f' := by
  apply integralZ_congr'
  intro y _
  by_cases hz : kernel g χ d x y = 0
  · rw [hz, zero_mul, zero_mul]
  · rw [h _ hz]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair
