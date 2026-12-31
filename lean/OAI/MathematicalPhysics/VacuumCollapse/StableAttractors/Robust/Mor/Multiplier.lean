module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.NodeQ
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# A Morawetz multiplier

[V] L2.1, pointwise current.
Instead of testing each scale, we use one Morawetz profile (think of
averaging over scales with a small-power weight). A constant timelike
multiplier controls endpoint energies; spatial Hardy is incorporated
already pointwise.

* `Profile`: radial calculus; scalar current identity `div_flux`;
  endpoint comparison; negative singular bulk term in `balance`.
* `Coord`: currents `J` and `H` for systems.
* Under asymptotic coefficient bounds `Here`, absorb errors at the axis
  in `Here.pointwise`. Still pointwise! `Morawetz` will integrate it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Mor

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive
open Set Filter Topology

open scoped Est PD Price

/-- The soft radius (in contrast `R` is capped). -/
def rad (k : ℝ) (x : X 4) : ℝ :=
  √((∑ i : Fin 3, x i.succ ^ 2) + k⁻¹ ^ 2)

theorem reg_R {k : ℝ} (hk : 1 ≤ k) (n : ℕ∞) (x : X 4) : CAt n (R k) x := by
  unfold R X.tail; dsimp only
  have : 0 < k := by price
  est <;> positivity

section

variable {k : ℝ} (hk : 1 ≤ k)
include hk

theorem radii (x : X 4) :
    0 < R k x ∧ k⁻¹ ≤ R k x ∧ R k x ≤ 1 ∧ R k x ≤ rad k x ∧
    rad k x ≤ R k x * (1 + rad k x) := by
  have : 0 ≤ ∑ i : Fin 3, x i.succ ^ 2 := by positivity
  unfold rad R X.tail
  dsimp only
  generalize (∑ i : Fin 3, x i.succ ^ 2) = y at *
  rw [Real.sqrt_div (by positivity)]
  have hi : 0 < k⁻¹ ∧ k⁻¹^2 ≤ 1 := by price +logs
  have h₁ : k⁻¹ * √(1+y) ≤ √(y+k⁻¹^2) := by
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    price
  have h₂ : √(y+k⁻¹^2) ≤ √(1+y) ∧ 1 ≤ √(1+y) ∧ √(1+y) ≤ 1 + √(y+k⁻¹^2) := by price
  price +logs

theorem R_pos (x : X 4) : 0 < R k x := (radii hk x).1
theorem rad_pos (x : X 4) : 0 < rad k x := (R_pos hk x).trans_le (radii hk x).2.2.2.1

theorem rad_bound (x : X 4) : len x.tail ≤ rad k x ∧
    rad k x ≤ len x.tail + k⁻¹ := by
  have h := len_sq x.tail
  unfold rad
  simp only [X.tail_apply] at h
  price [len_nonneg x.tail]

end

/-! ## Radial calculus -/

abbrev Idx := Fin 4

def sp (i j : Idx) : ℝ := if i = j ∧ j ≠ 0 then 1 else 0
def rest (i : Idx) : ℝ := if i = 0 then 1 else 0
def div (J : Idx → X 4 → ℝ) (x : X 4) : ℝ := ∑ i, pd i (J i) x

/-- Parameters (large scale, small exponent) of a Morawetz multiplier.
At soft radius `s` with gradient `n`, use zeroth-order coefficient
`h = q / s` where `q` has size `s^e` near zero but levels off at infinity.
The log slopes of `q` and `h` are `a` and `-b`, respectively. The vector field
`vec` is `h` times spatial dilation plus a constant time direction;
`v = ∂h / 2` cancels Morawetz cross terms for the flat metric. -/
structure Profile where
  k : ℝ
  e : ℝ

namespace Profile
variable (p : Profile)

def s := rad p.k
def n (x : X 4) (i : Idx) := (if i = 0 then 0 else x i) / p.s x
def q (x : X 4) := p.s x ^ p.e / (1 + p.s x ^ p.e)
def a (x : X 4) := p.e * (1 - p.q x)
def b (x : X 4) := 1 - p.a x
def h (x : X 4) := p.q x / p.s x

def d (x : X 4) := len (p.n x) ^ 2

def vec (i : Idx) (x : X 4) := 1000 * rest i + p.q x * p.n x i
/-- Spatial field for Hardy. -/
def aux (i : Idx) (x : X 4) := p.n x i / p.s x
def v (i : Idx) (x : X 4) := -p.b x * p.h x * p.aux i x / 2

@[simp] theorem n0 (x) : p.n x 0 = 0 := by simp [n]

structure Good : Prop where
  k : 1 ≤ p.k
  ep : 0 < p.e
  e : p.e ≤ 1 / 2

namespace Good

variable {p : Profile} (g : p.Good)
include g

theorem spos (x) : 0 < p.s x := rad_pos g.k _

theorem bounds (x) : 0 < p.q x ∧ p.q x < 1 ∧ 0 < p.a x ∧
    1/2 ≤ p.b x ∧ p.b x < 1 ∧ 0 < p.h x := by
  have hs := g.spos x
  have hq : 0 < p.q x ∧ p.q x < 1 := by
    have : 0 < p.s x ^ p.e := by positivity
    unfold q; price
  unfold b a h
  price [g.ep, g.e]

theorem norm (x) : 0 ≤ len (p.n x) ∧ len (p.n x) ≤ 1 ∧ p.d x ≤ 1 := by
  have hs := g.spos x
  have hi : X.tail (p.n x) = (p.s x)⁻¹ • x.tail := by
    ext i; simp [X.tail_apply, n, div_eq_inv_mul]
  have hl : len x.tail ≤ p.s x := (rad_bound g.k x).1
  have h := X.len_sq_tail (p.n x)
  rw [n0, hi, len_smul] at h
  unfold d
  have : |(p.s x)⁻¹| * len x.tail ≤ 1 := by price +logs
  price! +logs [len_nonneg (p.n x), len_nonneg x.tail]

variable (x : X 4)

@[local est] theorem cs : CAt 1 p.s x := by
  have : 0 < p.k := by price [g.k]
  unfold s rad
  est
  positivity

@[local est] theorem cn (j) : CAt 1 (fun z => p.n z j) x := by
  unfold n
  split <;> est
  all_goals exact (g.spos _).ne'

@[local est] theorem cq : CAt 1 p.q x := by
  have hs := g.spos x
  unfold q
  est
  all_goals positivity

@[local est] theorem cb : CAt 1 p.b x := by unfold b a; est
@[local est] theorem ch : CAt 1 p.h x := by unfold h; est; exact (g.spos _).ne'
@[local est] theorem cvec (i) : CAt 1 (p.vec i) x := by unfold vec; est
@[local est] theorem caux (i) : CAt 1 (p.aux i) x := by unfold aux; est; exact (g.spos _).ne'
@[local est] theorem cv (i) : CAt 1 (p.v i) x := by unfold v; est

theorem ds (i) : pd i p.s x = p.n x i := by
  have : 0 < p.k := by price [g.k]
  unfold n s rad
  pdiff
  · cases i using Fin.cases <;> simp
    all_goals ring
  · positivity

@[local est] theorem cnn : CAt 1 p.n x := contDiffAt_pi.mpr (g.cn x)

theorem dn (i j) : pd i p.n x j = (sp i j - p.n x i * p.n x j) / p.s x := by
  have hs := g.spos x
  have hne := hs.ne'
  have ht : pd i (fun z => p.n z j) x = pd i p.n x j := by pdiff; rfl
  rw [← ht]
  unfold n sp
  split
  · rename_i hj; simp [hj, pd]
  · rename_i hj
    pdiff
    · rw [g.ds]; unfold n
      simp only [axis_apply, ne_eq, hj, not_false_eq_true, and_true, eq_comm (a := i)]
      field_simp; ring
    · exact hne

theorem dq (i) : pd i p.q x = p.h x * p.a x * p.n x i := by
  have hs := g.spos x
  unfold h a q
  pdiff
  · rw [g.ds, Real.rpow_sub_one hs.ne']
    field_simp; ring
  all_goals positivity

theorem dh (i) : pd i p.h x = -p.b x * p.h x * p.aux i x := by
  have hs := g.spos x
  unfold h
  pdiff
  · rw [g.ds, g.dq]; unfold h b aux
    field_simp; ring
  · positivity

theorem db (i) : pd i p.b x = p.e * p.q x * p.a x * p.aux i x := by
  unfold b a
  pdiff
  rw [g.dq]
  unfold h a aux
  ring

theorem dvec (i j) :
    pd i (p.vec j) x = p.h x * (sp i j - p.b x * p.n x i * p.n x j) := by
  unfold vec
  pdiff
  rw [g.dq, g.dn]
  unfold h b
  ring

theorem daux (i) :
    pd i (p.aux i) x = (sp i i - 2 * p.n x i ^ 2) / p.s x ^ 2 := by
  unfold aux
  pdiff
  · rw [g.ds, g.dn]; ring
  · exact (g.spos _).ne'

theorem dv (i) :
    pd i (p.v i) x = -(p.h x / p.s x ^ 2 / 2) *
      (p.b x * sp i i - ((2 + p.b x) * p.b x - p.e * p.q x * p.a x) * p.n x i ^ 2) := by
  unfold v
  pdiff
  rw [g.dh, g.db, g.daux]
  unfold aux
  ring

omit g in theorem trace_sp : ∑ i, sp i i = 3 := by norm_num [Fin.sum_univ_succ, sp]

open Finset

theorem div_vec : div p.vec x = p.h x * (3 - p.b x * p.d x) := by
  simp only [div, g.dvec, mul_assoc, ← mul_sum, sum_sub_distrib,
    trace_sp, d, len_sq, ← sq]

theorem div_aux : 1 / p.s x ^ 2 ≤ div p.aux x := by
  simp only [div, g.daux, ← sum_div, sum_sub_distrib, trace_sp, ← mul_sum, ← len_sq]
  have : p.d x ≤ 1 := (g.norm x).2.2
  unfold d at this
  gcongr
  price

theorem div_v : div p.v x ≤ -(p.h x / p.s x ^ 2 / 2) * (p.a x / 2) := by
  simp only [div, g.dv, ← mul_sum, sum_sub_distrib, trace_sp, ← len_sq]
  obtain ⟨_, _, ha, hb, _, hh⟩ := g.bounds x
  refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr (by positivity))
  change _ ≤ _ - _ * p.d x
  have he : 0 ≤ p.e * p.q x * p.a x := by price [g.ep, g.bounds x]
  have hd : 0 ≤ p.d x := sq_nonneg _
  price [g.norm x, show p.b x = 1 - p.a x from rfl]

end Good

/-! ## Scalar currents -/

abbrev U := X 4 → ℝ
def gr (u : U) (x : X 4) : X 4 := fun i => pd i u x
def raised (G : Princip) (u : U) (x : X 4) : X 4 := fun i => G x i ⬝ᵥ gr u x
def quad (G : Princip) (u : U) (x) := raised G u x ⬝ᵥ gr u x
def test (u : U) (x) := (∑ i, p.vec i x * pd i u x) + p.h x * u x

/-- Main current: test against `test`; on top of the stress terms add
`v` times the square, to cancel mixed terms in flat space, and the plain square
in the time component, to measure also the solution itself at infinity. -/
def flux (G : Princip) (u : U) (i : Idx) (x) :=
  raised G u x i * p.test u x - p.vec i x * quad G u x / 2 +
    p.v i x * u x ^ 2 + rest i * u x ^ 2

/-- Spatial current for adding a Hardy correction by hand. -/
def hard (u : U) (i : Idx) (x) := p.aux i x * u x ^ 2

def gmul (G : Princip) (u : U) (i : Idx) (x : X 4) : X 4 :=
  fun j => pd i G x j ⬝ᵥ gr u x

def core (x : X 4) (P B : X 4) (z : ℝ) :=
  (1 + p.b x * p.d x) / 2 * (B ⬝ᵥ P) - B 0 * P 0 -
    p.b x * ((p.n x ⬝ᵥ B) * (p.n x ⬝ᵥ P) + (p.n x ⬝ᵥ B + p.n x ⬝ᵥ P) * z)

def metric (G : Princip) (u : U) (x) :=
  ∑ i, (gmul G u i x i * p.test u x -
    p.vec i x * (gmul G u i x ⬝ᵥ gr u x) / 2)

open Finset
variable {G : Princip} {u : U} {p} {x : X 4}

@[local est] lemma raised_c (hG : CAt 1 G x) (hu : CAt 2 u x) : CAt 1 (raised G u) x := by
  unfold raised gr dotProduct; est

@[local est] lemma quad_c (hG : CAt 1 G x) (hu : CAt 2 u x) : CAt 1 (quad G u) x := by
  unfold quad gr dotProduct; est

lemma rest_sum (f : Idx → ℝ) : ∑ i, rest i * f i = f 0 := by simp [rest]

lemma raised_pd (hG : CAt 1 G x) (hu : CAt 2 u x) (i j) :
    pd i (raised G u) x j = gmul G u i x j + ∑ k, G x j k * pd i (pd k u) x := by
  unfold raised gmul gr dotProduct
  pdiff
  rw [sum_add_distrib]

lemma quad_pd (hG : CAt 1 G x) (hu : CAt 2 u x)
    (hs : ∀ i j, G x i j = G x j i) (i) :
    pd i (quad G u) x = gmul G u i x ⬝ᵥ gr u x +
      2 * ∑ j, raised G u x j * pd i (pd j u) x := by
  unfold quad gr dotProduct
  pdiff
  simp_rw [raised_pd hG hu, add_mul, sum_add_distrib]
  rw [add_assoc, two_mul]
  congr 2
  unfold raised gr dotProduct
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  rw [hs j k]
  ring

namespace Good

attribute [local est] cvec cv ch caux
variable (g : p.Good)
include g

@[local est] lemma ctest (hu : CAt 2 u x) : CAt 1 (p.test u) x := by unfold test; est
lemma cflux (hG : CAt 1 G x) (hu : CAt 2 u x) (i) : CAt 1 (p.flux G u i) x := by unfold flux; est
lemma chard (hu : CAt 2 u x) (i) : CAt 1 (p.hard u i) x := by unfold hard; est

lemma div_hard (hu : CAt 2 u x) :
    div (p.hard u) x = div p.aux x * u x ^ 2 +
      2 * (u x / p.s x) * (p.n x ⬝ᵥ gr u x) := by
  unfold div hard
  pdiff
  rw [sum_add_distrib, ← sum_mul]
  unfold gr dotProduct
  congr 1; rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold aux
  ring

lemma dtest (hu : CAt 2 u x) (i) :
    pd i (p.test u) x =
      p.h x * (2 * pd i u x - rest i * pd 0 u x -
        p.b x * p.n x i * (p.n x ⬝ᵥ gr u x + u x / p.s x)) +
      ∑ j, p.vec j x * pd i (pd j u) x := by
  unfold test
  pdiff
  rw [sum_add_distrib, g.dh]
  have he : (∑ j, pd i (p.vec j) x * pd j u x) = p.h x *
      (pd i u x - rest i * pd 0 u x - p.b x * p.n x i * (p.n x ⬝ᵥ gr u x)) := by
    simp_rw [g.dvec, mul_assoc, ← mul_sum, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
    have hs : (∑ j, sp i j * pd j u x) = pd i u x - rest i * pd 0 u x := by
      by_cases hi : i = 0 <;> simp [sp, rest, ite_and, hi]
    rw [hs]; unfold gr dotProduct; ring
  rw [he]; unfold aux; ring

/-- Main identity. Only `metric` differentiates the principal coefficients.
The last two terms are the coercive ones (`v` and `core`, respectively,
watch the solution and its gradient). -/
lemma div_flux (hG : CAt 1 G x) (hu : CAt 2 u x)
    (hs : ∀ i j, G x i j = G x j i) :
    div (p.flux G u) x = principal G u x * p.test u x + p.metric G u x +
      2 * u x * pd 0 u x + div p.v x * u x ^ 2 +
      p.h x * p.core x (gr u x) (raised G u x) (u x / p.s x) := by
  unfold div flux
  pdiff
  simp_rw [raised_pd hG hu, g.dtest hu, quad_pd hG hu hs]
  -- Reorganize into contributions to the RHS and a Hessian term
  -- which disappears by antisymmetry.
  let H i j := raised G u x i * (p.vec j x * pd i (pd j u) x)
  trans ∑ i, (
      (∑ k, G x i k * pd i (pd k u) x) * p.test u x +
      (gmul G u i x i * p.test u x - p.vec i x * (gmul G u i x ⬝ᵥ gr u x) / 2) +
      rest i * (2 * u x * pd i u x) + pd i (p.v i) x * u x ^ 2 -
      pd i (p.vec i) x * (quad G u x / 2) +
      p.h x * (
        2 * (raised G u x i * pd i u x) - rest i * (raised G u x i * pd 0 u x) -
        p.b x * ((p.n x ⬝ᵥ gr u x + u x / p.s x) * (p.n x i * raised G u x i) +
          (u x / p.s x) * (p.n x i * pd i u x))) +
      ((∑ j, H i j) - ∑ j, H j i))
  · refine sum_congr rfl fun i _ => ?_
    have he : (∑ j, H j i) = p.vec i x * ∑ j, raised G u x j * pd i (pd j u) x := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold H
      rw [pd_comm j i hu]
      ring
    rw [he]
    unfold H
    rw [← mul_sum]
    -- expand only undifferentiated auxiliary value
    rw [v, aux]
    ring
  · rw [sum_add_distrib, sum_sub_distrib (f := fun i => ∑ j, H i j),
      sum_comm (f := H), sub_self, add_zero]
    unfold metric principal
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, rest_sum,
      pds_cons, pds_nil, smul_eq_mul]
    have de := g.div_vec x
    unfold div at de
    rw [de]
    unfold core quad gr dotProduct
    ring

end Good

/-! ## Scalar estimates -/

def mirror (P : X 4) : X 4 := X.cons (P 0) (-P.tail)

@[simp] lemma mirror_0 (P) : mirror P 0 = P 0 := by simp [mirror]

lemma mirror_pair (P) :
    mirror P ⬝ᵥ P = P 0 ^ 2 - len P.tail ^ 2 := by
  rw [X.dot_tail]
  rw [len_sq_dot]
  simp [mirror, pow_two, sub_eq_add_neg]

lemma mirror_n (P) :
    p.n x ⬝ᵥ mirror P = -(p.n x ⬝ᵥ P) := by
  rw [X.dot_tail, X.dot_tail (p.n x) P]
  simp [mirror]

lemma rows (A : Idx → X 4) (z : X 4) :
    len (fun i => A i ⬝ᵥ z) ≤ 4 * ‖A‖ * len z := by
  apply (len_le_double (n := 4) _).trans
  rw [show (4 : ℝ) = 2*2 by norm_num, mul_assoc, mul_assoc]
  gcongr
  apply (pi_norm_le_iff_of_nonneg (by price [len_nonneg z])).mpr
  intro i
  apply (abs_dot_le _ _).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((len_le_double (n := 4) _).trans (by
    gcongr; exact norm_le_pi_norm A i)) (len_nonneg _)

lemma raised_gap :
    len (raised G u x - mirror (gr u x)) ≤ 4 * ‖G x - flat‖ * len (gr u x) := by
  have he (P : X 4) (i) : flat i ⬝ᵥ P = mirror P i := by
    cases i using Fin.cases <;> simp [flat, mirror, dotProduct, X.tail_apply]
  convert rows (G x - flat) (gr u x) using 1
  congr 1
  ext i
  rw [Pi.sub_apply, raised, ← he, Pi.sub_apply, sub_dotProduct]

/-- Energy density to control (also in bulk with additional weight). -/
def diss (p : Profile) (u : U) (x) := len (gr u x)^2 + (u x)^2 + (u x / p.s x)^2

/-- Coefficient dominating bulk terms modulo the forcing.
It includes singular damping. -/
def bulk (p : Profile) (G : Princip) (x) :=
  3 + 10000 * (∑ i, ‖pd i G x‖) +
    p.h x * (32 * ‖G x - flat‖ - p.a x / 4)

namespace Good
variable (g : p.Good)
include g

lemma n_dot_le (x) (P : X 4) : |p.n x ⬝ᵥ P| ≤ len P :=
  (abs_dot_le _ _).trans (by price! [g.norm x, len_nonneg P])

lemma test_gap :
    |p.test u x - 1000 * pd 0 u x| ≤ len (gr u x) + |u x / p.s x| := by
  have he : p.test u x - 1000 * pd 0 u x =
      p.q x * ((p.n x ⬝ᵥ gr u x) + u x / p.s x) := by
    unfold test vec h
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, rest_sum]
    unfold gr dotProduct
    ring
  rw [he]
  price! only [g.bounds x, g.n_dot_le x (gr u x)]

omit g in
lemma numeric (P B : X 4) (r : ℝ)
    (hb : len (B - mirror P) ≤ len P / 25) :
    |B 0 * r - 500 * (B ⬝ᵥ P) - 500 * len P ^ 2| ≤
      60 * len P ^ 2 + 2 * len P * |r - 1000 * P 0| := by
  let D := B - mirror P
  have hedd : B 0 - P 0 = D 0 := by simp [D]
  have hx : B 0 * r - 500 * (B ⬝ᵥ P) - 500 * len P ^ 2 =
      B 0 * (r - 1000 * P 0) + 1000 * (D 0 * P 0) - 500 * (D ⬝ᵥ P) := by
    unfold D
    rw [X.len_sq_tail P, sub_dotProduct, mirror_pair, Pi.sub_apply, mirror_0]
    ring
  rw [hx]
  price! only [hedd, hb, abs_apply_le_len P 0, abs_apply_le_len D 0, abs_dot_le D P]

/-- Time component controls energy and vice versa — adding or subtracting a
spatial divergence to handle the pieces with `u/s` (Hardy). -/
lemma endpoint (hu : CAt 2 u x) (h : ‖G x - flat‖ ≤ 1/100) :
    p.diss u x / 2 ≤ p.flux G u 0 x + div (p.hard u) x ∧
    p.flux G u 0 x - div (p.hard u) x ≤ 1000 * (len (gr u x)^2 + (u x)^2) := by
  have he : |p.flux G u 0 x - (500 * len (gr u x)^2 + (u x)^2)| ≤
      62 * len (gr u x)^2 + 2 * len (gr u x) * |u x / p.s x| := by
    have hg : len (raised G u x - mirror (gr u x)) ≤ len (gr u x) / 25 :=
      raised_gap.trans (by price! [len_nonneg (gr u x)])
    have ht : |p.test u x - 1000 * gr u x 0| ≤ _ := g.test_gap
    refine Eq.trans_le ?_ ((numeric _ _ (p.test u x) hg).trans ?_)
    · congr 1
      simp only [flux, v, aux, vec, quad, rest, ite_eq_left, n0]
      ring
    · price! only [ht, len_nonneg (gr u x)]
  have hd : (u x / p.s x)^2 - 2 * len (gr u x) * |u x / p.s x| ≤ div (p.hard u) x := by
    rw [g.div_hard hu]
    have : (u x / p.s x)^2 ≤ div p.aux x * (u x)^2 :=
      (show _ = 1 / p.s x ^ 2 * u x ^ 2 by ring).le.trans (by gcongr; exact g.div_aux x)
    price! only [this, g.n_dot_le x (gr u x)]
  unfold diss
  price! only [he, hd, sq_nonneg (4 * len (gr u x) - |u x / p.s x|)]

lemma core_flat (x) (P : X 4) (z) :
    p.core x P (mirror P) z ≤ -p.a x / 2 * len P ^ 2 := by
  unfold core
  rw [mirror_n, mirror_pair, mirror_0, X.len_sq_tail P]
  have hn : (p.n x ⬝ᵥ P)^2 ≤ p.d x * len P.tail ^ 2 := by
    unfold d
    rw [X.dot_tail, n0, zero_mul, zero_add, ← mul_pow]
    apply sq_le_sq.mpr
    apply (abs_dot_le _ _).trans
    refine le_trans (mul_le_mul_of_nonneg_right (X.len_tail_le _) (len_nonneg _)) (le_abs_self _)
  have h := g.bounds x
  have hb : p.b x = 1 - p.a x := rfl
  have h1 := mul_le_mul_of_nonneg_left hn (by price : 0 ≤ p.b x)
  have h2 : p.b x * p.d x ≤ 1 - p.a x := by price [g.norm x]
  price! only [h1,
    mul_le_mul_of_nonneg_right h2 (add_nonneg (sq_nonneg (P 0)) (sq_nonneg (len P.tail)))]

lemma core_diff (x) (P B : X 4) (z) :
    p.core x P B z ≤ -p.a x / 2 * len P ^ 2 +
      4 * len (B - mirror P) * (len P + |z|) := by
  let D := B - mirror P
  have he : p.core x P B z = p.core x P (mirror P) z +
      ((1 + p.b x * p.d x) / 2 * (D ⬝ᵥ P) - D 0 * P 0 -
        p.b x * ((p.n x ⬝ᵥ D) * (p.n x ⬝ᵥ P) + (p.n x ⬝ᵥ D) * z)) := by
    simp only [core, D, sub_dotProduct, dotProduct_sub, Pi.sub_apply]; ring
  rw [he]
  apply add_le_add (g.core_flat x P z)
  have h : 0 ≤ (1 + p.b x * p.d x) / 2 ∧ (1 + p.b x * p.d x) / 2 ≤ 1 := by
    price only [g.norm x, g.bounds x, show 0 ≤ p.d x from sq_nonneg _]
  have hb : 1/2 ≤ p.b x ∧ p.b x < 1 := by price only [g.bounds x]
  price! only [h, hb, abs_dot_le D P, abs_apply_le_len D 0, abs_apply_le_len P 0,
    g.n_dot_le x D, g.n_dot_le x P]

omit g in
lemma costs :
    len (gr u x) ≤ √(p.diss u x) ∧ |u x| ≤ √(p.diss u x) ∧
      |u x / p.s x| ≤ √(p.diss u x) ∧ √(p.diss u x)^2 = p.diss u x := by
  unfold diss
  price

lemma test_le : |p.test u x| ≤ 1002 * √(p.diss u x) := by
  have hg : |pd 0 u x| ≤ len (gr u x) := abs_apply_le_len (gr u x) 0
  price only [g.test_gap (u := u) (x := x), hg, costs (p := p) (u := u) (x := x)]

lemma vec_le (i x) : |p.vec i x| ≤ 1001 := by
  have : 0 ≤ rest i ∧ rest i ≤ 1 := by unfold rest; split <;> norm_num
  unfold vec
  price [g.bounds x, g.norm x, abs_apply_le_len (p.n x) i]

lemma metric_le :
    p.metric G u x ≤ 10000 * (∑ i, ‖pd i G x‖) * p.diss u x := by
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  let D := √(p.diss u x)
  have ⟨ht, _, _, hs⟩ := costs (p := p) (u := u) (x := x)
  have hg : len (gmul G u i x) ≤ 4 * ‖pd i G x‖ * D :=
    (rows (pd i G x) (gr u x)).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hb := (abs_apply_le_len (gmul G u i x) i).trans hg
  have hd := (abs_dot_le (gmul G u i x) (gr u x)).trans
    (mul_le_mul hg ht (len_nonneg _) (by positivity))
  rw [← hs]
  price! only [hb, hd, g.test_le (u := u) (x := x), g.vec_le i x]

lemma balance
    (hG : CAt 1 G x) (hu : CAt 2 u x) (hs : ∀ i j, G x i j = G x j i) :
    div (p.flux G u) x ≤ principal G u x * p.test u x + p.bulk G x * p.diss u x := by
  let t := len (gr u x)
  let z := u x / p.s x
  let d := p.diss u x
  let E := ‖G x - flat‖
  obtain ⟨ht, hval, hz, hd⟩ := costs (p := p) (u := u) (x := x)
  have core_bd : p.core x (gr u x) (raised G u x) z ≤
      -p.a x / 4 * t^2 + 32 * E * d := by
    apply (g.core_diff _ _ _ _).trans
    apply add_le_add
    · price! only [g.bounds x]
    · have h1 : len (raised G u x - mirror (gr u x)) ≤ 4 * E * √d :=
        raised_gap.trans (mul_le_mul_of_nonneg_left ht (by positivity))
      rw [show d = √d^2 from hd.symm]
      price! only [h1, ht, hz, len_nonneg (gr u x), show 0 ≤ E from norm_nonneg _]
  -- Cost also absorbs a damping term on the plain square.
  have time_bd : 2 * u x * pd 0 u x ≤ 3 * d - p.h x * (p.a x / 4) * u x^2 := by
    have ht' : |pd 0 u x| ≤ √d := (abs_apply_le_len (gr u x) 0).trans ht
    have : |p.h x * (p.a x / 4) * u x| ≤ √d := by
      rw [show _ * u x = (p.q x * (p.a x / 4)) * z by unfold h z; ring]
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right _ (abs_nonneg z)).trans (by rw [one_mul]; exact hz)
      price only [g.bounds x, show p.b x = 1 - p.a x from rfl]
    price! only [this, hval, ht', hd]
  have v_bd : div p.v x * u x^2 ≤ -(p.h x * (p.a x / 4)) * z^2 := by
    apply (mul_le_mul_of_nonneg_right (g.div_v x) (sq_nonneg (u x))).trans; apply le_of_eq
    unfold z; ring
  have met := g.metric_le (G := G) (u := u) (x := x)
  rw [g.div_flux hG hu hs]
  apply (add_le_add
    (add_le_add (add_le_add (add_le_add le_rfl met) time_bd) v_bd)
    (mul_le_mul_of_nonneg_left core_bd (g.bounds x).2.2.2.2.2.le)).trans
  unfold bulk d diss t z E
  exact le_of_eq (by ring)

end Good
end Profile

/-! ## Coupled systems

Summing scalar currents. We work with the system in arbitrary fixed coordinates.
The choice matters only in constants (`Coord.c`). -/

/-- The bulk weight. Its inverse also sets a cost for external forcing. -/
def W (k ε : ℝ) (x : X 4) := 1 + k ^ (-ε) / R k x

theorem W_one {k : ℝ} (hk : 1 ≤ k) (ε x) : 1 ≤ W k ε x := by
  have := R_pos hk x
  have : 0 < k := by price
  exact le_add_of_nonneg_right (by positivity)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Squared size of the first derivatives and the solution divided by `r`.
We use both `r = 1` (ordinary energy) and `r = R`. -/
def jetSq (r : ℝ) (u : X 4 → E) (x) :=
  (∑ i, ‖pd i u x‖ ^ 2) + (‖u x‖ / r) ^ 2

lemma jetSq_nonneg (r) (u : X 4 → E) (x) : 0 ≤ jetSq r u x := by unfold jetSq; positivity

/- Slice densities: ordinary energy, Hardy-enriched energy, dissipated bulk. -/

def plain (u : X 4 → E) (x) := jetSq 1 u x
def strong (k : ℝ) (u : X 4 → E) (x) := jetSq (R k x) u x
def sink (k : ℝ) (u : X 4 → E) (x) := (R k x)⁻¹ * strong k u x

namespace Coord

open Profile Finset
variable (E)
abbrev dim := Module.finrank ℝ E
variable [FiniteDimensional ℝ E]

def A : E ≃L[ℝ] EuclideanSpace ℝ (Fin (dim E)) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [dim])

def c := 1 + ‖(A E).symm.toContinuousLinearMap‖ ^ 2 + ‖(A E).toContinuousLinearMap‖ ^ 2

lemma cpos : 0 < c E := by unfold c; positivity

variable {E}

def cell (i : Fin (dim E)) : E →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (A E).toContinuousLinearMap

lemma cmp (v : E) :
    ‖v‖ ^ 2 ≤ c E * ∑ i, (cell i v)^2 ∧ (∑ i, (cell i v)^2) ≤ c E * ‖v‖ ^ 2 := by
  have he : (∑ i, (cell i v)^2) = ‖A E v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]; rfl
  have h : ‖v‖ ≤ ‖(A E).symm.toContinuousLinearMap‖ * ‖A E v‖ := by
    simpa using (A E).symm.toContinuousLinearMap.le_opNorm (A E v)
  have h' : ‖A E v‖ ≤ ‖(A E).toContinuousLinearMap‖ * ‖v‖ :=
    (A E).toContinuousLinearMap.le_opNorm v
  rw [he]
  unfold c
  price only [h, h']

def ucell (u : X 4 → E) (i : Fin (dim E)) (x) := cell i (u x)
lemma ucell_c {u : X 4 → E} {x} (hu : CAt 2 u x) (i) : CAt 2 (ucell u i) x := by
  unfold ucell; est

def Dtot (r : ℝ) (u : X 4 → E) (x) :=
  ∑ i, (len (gr (ucell u i) x)^2 + (ucell u i x / r)^2)

variable {u : X 4 → E} {x : X 4}

lemma Dtot_cmp (hu : CAt 2 u x) (r) :
    jetSq r u x ≤ c E * Dtot r u x ∧ Dtot r u x ≤ c E * jetSq r u x := by
  have he (i j) : gr (ucell u j) x i = cell j (pd i u x) := by
    unfold gr ucell; pdiff; rfl
  unfold Dtot jetSq
  simp_rw [len_sq, he]
  rw [sum_add_distrib, sum_comm]
  unfold ucell
  simp only [div_pow, ← sum_div, mul_add, mul_sum]
  constructor
  · apply add_le_add (sum_le_sum fun i _ => ?_)
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (cmp _).1 (sq_nonneg _)
    · rw [← mul_sum]; exact (cmp _).1
  · apply add_le_add (sum_le_sum fun i _ => (cmp _).2)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (cmp _).2 (sq_nonneg _)

lemma principal_cell (hu : CAt 2 u x) (G : Princip) (i) :
    principal G (ucell u i) x = cell i (principal G u x) := by
  simp only [principal, pds_cons, pds_nil, map_sum, map_smul]
  unfold ucell
  pdiff
  rfl

variable (p : Profile) (G : Princip) (u : X 4 → E)

/-- `mass` dominates the energy density including Hardy (`mass_jet`). -/
def mass (x) := ∑ i, p.diss (ucell u i) x

def J (i) (x) := ∑ j, p.flux G (ucell u j) i x
def H (i) (x) := ∑ j, p.hard (ucell u j) i x

variable {p G u} (g : p.Good)

lemma mass_nn : 0 ≤ mass p u x := by unfold mass diss; positivity

include g

lemma mass_jet (hu : CAt 2 u x) :
    jetSq (R p.k x) u x ≤ c E * mass p u x := by
  refine (Dtot_cmp hu _).1.trans (mul_le_mul_of_nonneg_left ?_ (cpos E).le)
  -- It suffices that 1/R² ≤ 1 + 1/s².
  unfold Dtot mass diss
  refine sum_le_sum fun i _ => ?_
  rw [add_assoc, div_pow, div_pow]
  apply add_le_add (le_refl _)
  unfold R Profile.s rad X.tail
  dsimp only
  have hk : 0 < p.k := zero_lt_one.trans_le g.k
  have hy : 0 ≤ ∑ i : Fin 3, x i.succ ^ 2 := by positivity
  generalize ∑ i : Fin 3, x i.succ ^ 2 = y at hy ⊢
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  price only [hk, hy]

lemma cJ (hG : CAt 1 G x) (hu : CAt 2 u x) (i) :
    CAt 1 (J p G u i) x := by
  unfold J
  exact ContDiffAt.sum fun _ _ => g.cflux hG (ucell_c hu _) _

lemma cH (hu : CAt 2 u x) (i) : CAt 1 (H p u i) x := by
  unfold H
  exact ContDiffAt.sum fun _ _ => g.chard (ucell_c hu _) _

omit g in
lemma H_zero (p) : H p u 0 = 0 := by
  funext y
  simp [H, hard, aux]

omit g in
lemma div_sum {ι : Type} [Fintype ι] {T : ι → Idx → X 4 → ℝ}
    (h : ∀ j i, CAt 1 (T j i) x) :
    div (fun i y => ∑ j, T j i y) x = ∑ j, div (T j) x := by
  unfold div
  rw [eq_comm, sum_comm]
  refine sum_congr rfl fun i _ => (pd_sum i (fun j _ => (h j i).diff1)).symm

lemma endpoints (hu : CAt 2 u x) (hg : ‖G x - flat‖ ≤ 1/100) :
    mass p u x / 2 ≤ J p G u 0 x + div (H p u) x ∧
    J p G u 0 x - div (H p u) x ≤ 1000 * c E * jetSq 1 u x := by
  unfold H J
  rw [div_sum (T := fun j => p.hard (ucell u j)) (fun j i => g.chard (ucell_c hu j) i)]
  have h (i) := g.endpoint (ucell_c hu i) hg
  constructor
  · rw [mass, sum_div, ← sum_add_distrib]
    exact sum_le_sum fun i _ => (h i).1
  · rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Dtot_cmp hu 1).2 (by norm_num))
    unfold Dtot
    rw [← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun i _ => by rw [div_one]; exact (h i).2

/-- Differential inequality for systems, with adjustable source weight. -/
lemma estimate (hG : CAt 1 G x) (hu : CAt 2 u x)
    (hs : ∀ i j, G x i j = G x j i)
    {w : ℝ} (hw : 0 < w) :
    div (J p G u) x ≤
      (p.bulk G x + 10^7 * w) * mass p u x + c E * ‖principal G u x‖^2 / w := by
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right
    (cmp (principal G u x)).2 hw.le))
  unfold J mass
  rw [div_sum (T := fun j => p.flux G (ucell u j))
      (fun j i => g.cflux hG (ucell_c hu j) i),
    mul_sum, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let A := cell i (principal G u x)
  let B := p.test (ucell u i) x
  let R := p.diss (ucell u i) x
  have young : A * B ≤ w * B^2 + A^2 / w := by
    field_simp
    price only [sq_nonneg (w * B - A)]
  have t : B^2 ≤ 10^7 * R := by
    have : 0 ≤ R := by unfold R diss; positivity
    price! only [this, g.test_le (u := ucell u i) (x := x)]
  apply (g.balance hG (ucell_c hu i) hs).trans
  rw [principal_cell hu]
  price! only [young, mul_le_mul_of_nonneg_left t hw.le]

omit g [FiniteDimensional ℝ E] in
lemma jet_zero {u : X 4 → E} (hz : u =ᶠ[𝓝 x] 0) (r) : jetSq r u x = 0 := by
  simp only [jetSq, hz.eq_of_nhds, pd_congr _ hz]
  simp [pd]

omit g in
lemma current_zero (p G) (hz : u =ᶠ[𝓝 x] 0) (i) :
    J p G u i x = 0 ∧ H p u i x = 0 := by
  have he j : ucell u j =ᶠ[𝓝 x] 0 := hz.mono fun y hy => by simp [ucell, hy]
  have h j : gr (ucell u j) x = 0 := by
    ext a
    change pd a (ucell u j) x = 0
    rw [pd_congr _ (he _)]
    simp [pd]
  simp [J, H, flux, raised, quad, hard, h, (he _).eq_of_nhds]

end Coord

/-! ## Tame coefficient conditions and absorption

We use exponent `ε` for Morawetz cost and singular allowance alike.
The actual profile exponent is half as large; this ensures its gain
dominates, by an infinite factor, whenever the radius is infinitesimal. -/

/-- Pointwise conditions. Principal part uniformly close to flat; tends to
flat at the axis. `F` is the **density** charged to the forcing (to be
nonnegative); derivative errors and lower-order costs in the equation
allowed at scale `W`, i.e. `1 + k ^ (-ε) / R`. -/
structure Here (K : Scale) (ε : ℝ) (G : ℋ Princip)
    (u : ℋ (X 4 → E)) (x : ℋ (X 4)) (F : ℋ ℝ) : Prop where
  symm : Ev (∀ i j, G x i j = G x j i)
  gap : Ev (‖G x - flat‖ ≤ 1/100)
  center : Cv (R K.val x) 0 → Cv (G x) flat
  deriv (i : Idx) : ordinary.Dom (pd i G x) (W K.val ε x)
  force : ordinary.Dom (‖principal G u x‖^2)
    (W K.val ε x * F + W K.val ε x ^ 2 * jetSq (R K.val x) u x)

def profile (k ε : ℝ) : Profile := ⟨k, ε / 2⟩

lemma good {k ε : ℝ} (hk : 1 ≤ k) (he : ε ∈ Ioc 0 1) : (profile k ε).Good :=
  ⟨hk, div_pos he.1 (by norm_num), div_le_div_of_nonneg_right he.2 (by norm_num)⟩

open Coord

variable {K : Scale} {ε : ℝ} {G : ℋ Princip} {u : ℋ (X 4 → E)}
variable {x : ℋ (X 4)} {F : ℋ ℝ}

private lemma singular (he : ε ∈ Ioc 0 1) (hr : Cv (R K.val x) 0)
    {M : ℝ} (hM : 0 ≤ M) :
    Ev (M * W K.val ε x ≤ (profile K.val ε).h x ∧
      ε / 4 ≤ (profile K.val ε).a x) := by
  have he0 := he.1
  have hb : Cv ((R K.val x) ^ (ε / 2)) 0 := by
    have : 0 < ε / 2 := by price
    simpa [Real.zero_rpow this.ne'] using hr.rpow_const (p := ε / 2) (Or.inr this.le)
  have hb' : Cv (8 * M * (R K.val x) ^ (ε / 2)) 0 := by
    simpa using hb.const_mul (8 * M)
  evt [hr.ev (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hb'.ev (ge_mem_nhds zero_lt_one)] with hr hb
  have hk := K.one_lt.le
  let R := R K.val x
  let s := rad K.val x
  obtain ⟨hp, hk', hr', hl, hu⟩ := radii hk x
  have hs : 0 < s ∧ s ≤ 1 ∧ s ≤ 2 * R := by price! only [hr, hp, hl, hu]
  have hq : 0 < R^(ε/2) ∧ R^(ε/2) ≤ s^(ε/2) ∧ s^(ε/2) ≤ 1 := by
    price! +logs only [he0, hp, hl, hs]
  have hw : W K.val ε x * s ≤ 4 * (R^(ε/2))^2 := by
    have : R ≤ (R^(ε/2))^2 ∧ K.val ^ (-ε) ≤ (R^(ε/2))^2 := by
      price! +logs only [he0, he.2, hp, hr', hk', hk]
    change (1 + _ / R) * _ ≤ _
    price! only [hp, this, hs]
  constructor
  · change M * _ ≤ (s^(ε/2) / (1 + s^(ε/2))) / s
    rw [le_div_iff₀ hs.1, mul_assoc]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hM
      _ ≤ R^(ε/2) / 2 := by price! only [hq, hb]
      _ ≤ _ := by price only [hq]
  · change ε / 4 ≤ ε / 2 * (1 - (s ^ (ε/2) / (1 + s ^ (ε/2))))
    price only [he0, hq]

private lemma upper_bound {a b : ℋ ℝ} (hb : Ev (0 ≤ b)) (h : ordinary.Dom a b) :
    ∃ M : ℝ, 0 ≤ M ∧ Ev (a ≤ M * b) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨|m|, abs_nonneg _, by evt [hm, hb]; price⟩

/-- The bulk coefficient absorbs even an arbitrarily large multiple of the
weight, modulo bounded errors. -/
lemma Here.absorption (h : Here K ε G u x F) (he : ε ∈ Ioc 0 1) (A : ℝ) :
    ∃ C, Ev ((profile K.val ε).bulk G x + A * W K.val ε x ≤ C) := by
  have he0 := he.1
  have hw : Ev (1 ≤ W K.val ε x) := Ev.all (W_one K.one_lt.le _ _)
  have hd : ordinary.Dom
      (3 + 10000 * (∑ i, ‖pd i G x‖) + A * W K.val ε x) (W K.val ε x) := by
    refine .add (.add ?_ (.const_mul (.sum _ fun i _ => (h.deriv i).norm) _)) (.const_mul .refl _)
    exact ⟨3, hw.mono fun hw => by rw [Real.norm_eq_abs]; price only [hw]⟩
  obtain ⟨M, hm, hg⟩ := upper_bound (hw.mono fun hw => zero_le_one.trans hw) hd
  unfold Profile.bulk
  by_cases hr : Cv (R K.val x) 0
  · refine ⟨0, ?_⟩
    have hgap : Cv ‖G x - flat‖ 0 := by simpa using ((h.center hr).sub_const flat).norm
    have hs := singular he hr (M := 32*M/ε) (by positivity)
    evt [hgap.ev (ge_mem_nhds (by positivity : 0 < ε / 1024)), hs, hg, hw] with hb hs hg hw
    have : 32 * ‖G x - flat‖ - (profile K.val ε).a x / 4 ≤ -(ε/32) := by
      price only [hb, hs.2]
    have : M * W K.val ε x + (profile K.val ε).h x *
        (32 * ‖G x - flat‖ - (profile K.val ε).a x / 4) ≤ 0 := by
      price only [this, he0, hs.1, hm, hw]
    price only [this, hg]
  · rw [cv_zero_iff, not_not] at hr
    obtain ⟨C, hc⟩ := hr
    refine ⟨M * (1 + |C|) + |C|, ?_⟩
    evt [hc, h.gap, hg] with hc hb hg
    have hk := K.one_lt.le
    have hR := R_pos hk x
    have hw : W K.val ε x ≤ 1 + |C| := by
      unfold W
      have : K.val ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk (by price)
      price only [this, hc, hR]
    have gd := good hk he
    let p := profile K.val ε
    have hR' : R K.val x ≤ p.s x := (radii hk x).2.2.2.1
    have bounds := gd.bounds x
    have hh : p.h x ≤ |C| := by
      unfold Profile.h
      price! only [bounds.2.1, hR, hR', hc]
    have : p.h x * (32 * ‖G x - flat‖ - p.a x / 4) ≤ |C| := by
      price! only [bounds, hb, hh]
    price! only [this, hg, hm, hw]

variable [FiniteDimensional ℝ E]

def corrected (p : Profile) (G : Princip) (u : X 4 → E) (x) :=
  J p G u 0 x + div (H p u) x

/-- Form ready to integrate. Correctors drop out in every slice. -/
structure Pointwise (k ε C : ℝ) (G : Princip) (u : X 4 → E)
    (f : X 4 → ℝ) (x : X 4) : Prop where
  source : 0 ≤ f x
  low : strong k u x ≤ (2*c E) * corrected (profile k ε) G u x
  high : J (profile k ε) G u 0 x - div (H (profile k ε) u) x ≤ 1000*c E * plain u x
  diff : div (J (profile k ε) G u) x + k ^ (-ε) * sink k u x ≤
    C * (corrected (profile k ε) G u x + f x)

lemma Here.pointwise {f : ℋ (X 4 → ℝ)} (h : Here K ε G u x (f x)) (he : ε ∈ Ioc 0 1)
    (hG : Ev (CAt 1 G x)) (hu : Ev (CAt 2 u x)) (hn : Ev (0 ≤ f x)) :
    ∃ C, Ev (Pointwise K.val ε C G u f x) := by
  -- Spend absorption at the cost of both the source and the desired weighted mass.
  obtain ⟨C, hC, hf⟩ := upper_bound
    (hn.mono fun hn => add_nonneg
      (mul_nonneg (zero_le_one.trans (W_one K.one_lt.le _ _)) hn)
      (mul_nonneg (sq_nonneg _) (jetSq_nonneg _ _ _)))
    (h.force.const_mul (c E))
  obtain ⟨t, ht⟩ := h.absorption he (10^7 + (C+1)*c E)
  refine ⟨2*|t| + C, ?_⟩
  evt [hf, ht, hG, hu, h.gap, h.symm, hn] with hf ht hG hu hg hs hn
  let p := profile K.val ε
  let w := W K.val ε x
  let m := mass p u x
  let F := f x
  let j := jetSq (R K.val x) u x
  have hw : 0 < w := zero_lt_one.trans_le (W_one K.one_lt.le ε x)
  have g : p.Good := good K.one_lt.le he
  have hm : 0 ≤ m := mass_nn
  have hj := mass_jet g hu
  -- Align radii explicitly (avoid expensive projection defeq on jets).
  rw [show p.k = K.val from rfl] at hj
  change j ≤ c E * m at hj
  obtain ⟨he, hh⟩ := endpoints g hu hg
  change m/2 ≤ corrected p G u x at he
  refine ⟨hn, hj.trans ?_, hh, ?_⟩
  · price! only [he, cpos E]
  have hj' : K.val ^ (-ε) * sink K.val u x ≤ w*j := by
    rw [sink, ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (jetSq_nonneg ..)
  calc
    _ ≤ (p.bulk G x + 10^7*w)*m + C*(w*F + w^2*j)/w + w*j :=
      add_le_add ((estimate g hG hu hs hw).trans (add_le_add le_rfl
        (div_le_div_of_nonneg_right hf hw.le))) hj'
    _ = (p.bulk G x + 10^7*w)*m + (C+1)*w*j + C*F := by field_simp; ring
    _ ≤ t*m + C*F := by
      have hs : 0 ≤ (C+1)*w := by positivity
      price! only [mul_le_mul_of_nonneg_left hj hs, mul_le_mul_of_nonneg_right ht hm]
    _ ≤ _ := by
      change _ ≤ _ * (_ + F)
      price! only [hm, hC, he, hn]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Mor
