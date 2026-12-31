module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Stack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Classical stability on separated stacks

Implements the horizontal stability condition. In this file:
* explicit matrices for the zero and first harmonic;
* the static countable-exception argument;
* rescaling and passage to a bounded limit of the pencils;
* bounds on the pair kernels, under the stack hypotheses;
* first harmonic: the triangular limit;
* zero harmonic: reduction to the two-site calculation.

All masses here are raw, as in `Book`. This corresponds primarily to ADS §H,
stability, “The zero harmonic” and “The first harmonic at bounded frequencies”.
We need only a raw growth bound of 0.45. We pass to the limit here
by rescaling columns and testing for eigenvectors, rather than estimating
the characteristic polynomial. In particular the final two-site gap calculation
works without ever removing cyclic variables from a characteristic polynomial.

The matrices themselves will be verified when applying the test; roughly,
these are the Hessians in the manuscript. There is a harmless constant
offset in the pair delay, corresponding to a term quadratic in total
energy (or momentum). In the zero harmonic the energy block has
* a lock term (binding),
* a self term (“delay + 3/2”, from two mass derivatives at fixed
  mass times radius),
* and the other-site interactions.
In the first harmonic the off-diagonal entries of the momentum block
are the G of ADS in our conventions, i.e. the velocity coupling at
fixed vertices. Its real part is `−delay − dt * pull`; our test is robust
to the choice of a skew part within bounds.

For the static condition we use analyticity as in the design argument
of §H. Common translation of all sites shifts the level; this shifts
the static matrix by a scalar multiple of the identity. The level is
nonconstant, as is clear on sending the sites to infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Ultra.Auction Ultra.Grow

section
namespace Sway

open Ultra WGeo
open scoped ComplexConjugate
open Complex (I)

variable {n : ℕ}

@[expose] public section

/-! ## Horizontal condition -/

/-- Entries of the motion pencil (Hermitian Hessian and signature). Two features
let us pass to a bounded limit: the off-diagonal *signature* block is simply i,
and it's safe to rescale the positions with inverse rescaling of the momenta. -/
structure Bow (n : ℕ) where
  zz : Fin n → Fin n → ℂ
  zp : Fin n → Fin n → ℂ
  pp : Fin n → Fin n → ℂ
  twist : Fin n → ℂ

/-- Test that no bad eigenvalue exists. -/
def Clear (h : Bow n) : Prop :=
  ∀ (w : ℂ) (_ : 0.45 ≤ |w.im|) (z x : Fin n → ℂ),
    (∀ i, ∑ j, (h.zz i j * z j + h.zp i j * x j) = w * (I * x i)) →
    (∀ i, ∑ j, (conj (h.zp j i) * z j + h.pp i j * x j) =
      w * (-I * z i + h.twist i * x i)) →
    z = 0 ∧ x = 0

section
variable (p : Pattern n)

def dt (i j : Fin n) := p.T i - p.T j
def rad (i j : Fin n) := p.R i + p.R j

def offset := Real.log 2 - 1

def delay (i j : Fin n) : ℝ :=
  Pair.F (dt p i j) (rad p i j) + offset

def fR (t r : ℝ) : ℝ :=
  -2*r*t*(3*t^2 - r^2) / (t^2+r^2)^3

def dRR (t r : ℝ) : ℝ :=
  (-3*t^4 + 6*t^2*r^2 + r^4) / (t^2+r^2)^3

/-- Complete an off-diagonal matrix using the symmetry under translations. -/
def close {A : Type} [AddCommGroup A] (e : Fin n → Fin n → A) (i j : Fin n) : A :=
  if i = j then -(∑ k ∈ Finset.univ.erase i, e k i) else e i j

def tt (i j : Fin n) :=
  p.m i * p.m j * Pair.fT (dt p i j) (rad p i j)

def tx (i j : Fin n) :=
  p.m i * (-p.pull i j + p.R j * fR (dt p i j) (rad p i j))

def xxBend (i j : Fin n) :=
  (p.m j / p.m i) * p.R i ^ 2 * dRR (dt p i j) (rad p i j)

def xx (i j : Fin n) : ℝ :=
  if i = j then
    p.lock i / p.m i + delay p i i + 3/2 +
      ∑ k ∈ Finset.univ.erase i, xxBend p i k
  else
    delay p i j - rad p i j * Pair.dR (dt p i j) (rad p i j) +
      p.R i * p.R j * dRR (dt p i j) (rad p i j)

/-- k=0 in coordinates (δT,δm). Here the signature is taken up to overall sign. -/
def levelBow : Bow n where
  zz i j := (close (tt p) i j : ℝ)
  zp i j := (close (tx p) i j : ℝ)
  pp i j := xx p i j
  twist _ := 0

/-- Imaginary part of the velocity coupling; we allow any bounded
skew part. -/
def Bend (b : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, |b i j| ≤ 100 ∧ b i j = -b j i

def stiffness (i j : Fin n) :=
  p.m i * p.m j * p.pull i j / dt p i j

variable (b : Fin n → Fin n → ℝ)

def tilt (i j : Fin n) : ℂ :=
  (p.m i * p.pull i j : ℝ) - I * (p.m i * b i j / dt p i j : ℝ)

def spin (i j : Fin n) : ℂ :=
  if i = j then
    ((-p.lock i + p.R i * p.dilation i) / p.m i - delay p i i : ℝ)
  else
    (-delay p i j - dt p i j * p.pull i j : ℝ) + I * b i j

/-- k=1 in vertex and momentum coordinates. -/
def planeBow : Bow n where
  zz i j := (close (stiffness p) i j : ℝ)
  zp := close (tilt p b)
  pp := spin p b
  twist i := (p.R i / p.m i : ℝ)

end

def PlaneClear (p : Pattern n) : Prop :=
  ∀ b, Bend b → Clear (planeBow p b)

class MotionClear [Horizontal] : Prop where
  clear {n : ℕ} (p : Pattern n) : Horizontal.ok p → Clear (levelBow p) ∧ PlaneClear p

@[instance_reducible] def horizontal : Horizontal where
  ok p := HorizontalTest.StaticClear p ∧ Clear (levelBow p) ∧ PlaneClear p

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Sway.horizontal

attribute [local instance] horizontal

theorem staticClear : @HorizontalTheory horizontal :=
  ⟨fun _ h => h.1⟩

theorem motionClear : @MotionClear horizontal :=
  ⟨fun _ h => h.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Sway.staticClear
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Sway.motionClear

end

/-! ## Static matrices: countable exceptions -/
open Filter Topology HorizontalTest

theorem levels [Nonempty (Fin n)] (p : Pattern n)
    (hR : ∀ i, 0 < p.R i) (hm : ∀ i, 0 < p.m i) (L : ℝ) :
    Set.Countable {s | (p.shift s).level = L} := by
  have ana : AnalyticOnNhd ℝ (fun s => (p.shift s).level) Set.univ := by
    intro x _
    simp only [Pattern.level, Pattern.shift, Pair.F, neg_sq]
    apply Finset.analyticAt_fun_sum
    intro i _
    have := hR i
    fun_prop (disch := positivity)
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  by_contra h
  have ct : (fun s => (p.shift s).level) = (fun _ => L) :=
    ana.eq_of_frequently_eq analyticOnNhd_const (z₀ := x) (frequently_iff_neBot.mpr ⟨h⟩)
  have each (i) (b : ℝ) : ∀ᶠ s in atTop, Pair.F (-(p.T i+s)) (p.R i) < b := by
    have t : Tendsto (fun s => Real.log ((p.T i+s)^2 + p.R i^2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _
        ((tendsto_pow_atTop (by decide)).comp (tendsto_atTop_add_const_left _ _ tendsto_id)))
    filter_upwards [t.eventually (eventually_gt_atTop (2 - 2*b))] with s hs
    have := hR i
    have : (p.T i+s)^2 / ((p.T i+s)^2 + p.R i^2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
    simp only [Pair.F, neg_sq]
    linarith
  obtain ⟨s, hs⟩ := (eventually_all.mpr fun i =>
    each i (Pair.F (-(p.T i+x)) (p.R i))).exists
  have lt : (p.shift s).level < (p.shift x).level :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left (hs i) (hm i)
  exact lt.ne ((congrFun ct s).trans (congrFun ct x).symm)

theorem matrix_shift (p : Pattern n) (hR : ∀ i, 0 < p.R i) (s : ℝ) (k : ℤ) :
    algebraMap ℂ _ (((p.shift s).level - p.level) / (2:ℂ)) - matrix p k =
      - matrix (p.shift s) k := by
  ext i j : 2
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [matrix, Matrix.of_apply]
  have shift (i j) : (p.shift s).T i - (p.shift s).T j = p.T i - p.T j :=
    add_sub_add_right_eq_sub _ _ _
  have sr (i) : (p.shift s).R i = p.R i := rfl
  have sm (i) : (p.shift s).m i = p.m i := rfl
  rw [shift, sr, sr, sm]
  split
  · suffices p.R i * (p.shift s).wind i =
        p.R i * p.wind i - ((p.shift s).level - p.level) / 2 by
      rw [this]
      push_cast
      ring
    have := hR i
    simp only [Pattern.wind, Pattern.lock, Pattern.dilation, shift, sr, sm]
    field_simp
    ring
  · simp

theorem shifts (p : Pattern n)
    (hR : ∀ i, 0 < p.R i) (hm : ∀ i, 0 < p.m i) :
    Set.Countable {s | ¬ StaticClear (p.shift s)} := by
  rcases isEmpty_or_nonempty (Fin n) with _|_
  · simp [StaticClear, Matrix.det_isEmpty]
  apply Set.Countable.mono _ (Set.countable_iUnion fun k =>
    (matrix p k).finite_spectrum.countable.biUnion fun z _ =>
      levels p hR hm (p.level + 2*z.re))
  intro s hs
  change ¬ StaticClear _ at hs
  unfold StaticClear at hs
  push Not at hs
  obtain ⟨k, _, _, h⟩ := hs
  rw [Set.mem_iUnion]
  refine ⟨k, Set.mem_iUnion₂.mpr ⟨((p.shift s).level - p.level) / (2:ℂ), ?_, ?_⟩⟩
  · rw [spectrum.mem_iff, matrix_shift _ hR, IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det, h]
    exact not_isUnit_zero
  · simp
    ring

/-! ## Limiting pencils -/

def stretch (h : Bow n) (r : Fin n → ℝ) : Bow n where
  zz i j := r i * r j * h.zz i j
  zp i j := r i / r j * h.zp i j
  pp i j := h.pp i j / (r i * r j)
  twist i := h.twist i / (r i)^2

theorem Clear.descale {h : Bow n} {r : Fin n → ℝ} (hr : ∀ i, r i ≠ 0)
    (hc : Clear (stretch h r)) : Clear h := by
  intro w hw z x hz hx
  have ne (i) : (r i : ℂ) ≠ 0 := by exact_mod_cast hr i
  refine (hc w hw (fun i => z i / r i) (fun i => x i * r i) ?_ ?_).elim fun a b =>
    ⟨funext fun i => (div_eq_zero_iff.mp (congrFun a i)).resolve_right (ne _),
      funext fun i => (mul_eq_zero.mp (congrFun b i)).resolve_right (ne _)⟩
  · intro i
    rw [← mul_assoc, ← mul_assoc, mul_assoc w I, ← hz, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [stretch]
    field_simp [ne]
  · intro i
    trans (∑ j, (conj (h.zp j i) * z j + h.pp i j * x j)) / r i
    · rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [stretch, map_mul, map_div₀, Complex.conj_ofReal]
      field_simp [ne]
    · rw [hx]
      simp only [stretch]
      field_simp

theorem witness (h : Bow n) (hh : ¬ Clear h) :
    ∃ w : ℂ, ∃ z x : Fin n → ℂ,
      ‖(z, x)‖ = 1 ∧ 0.45 ≤ |w.im| ∧
      (∀ i, ∑ j, (h.zz i j * z j + h.zp i j * x j) = w * (I * x i)) ∧
      (∀ i, ∑ j, (conj (h.zp j i) * z j + h.pp i j * x j) =
        w * (-I * z i + h.twist i * x i)) := by
  unfold Clear at hh
  push Not at hh
  obtain ⟨w,hw,z,x,hz,hx,hne⟩ := hh
  have ne : (z,x) ≠ 0 := fun e => hne (congrArg Prod.fst e) (congrArg Prod.snd e)
  let d : ℂ := (‖(z,x)‖ : ℂ)⁻¹
  refine ⟨w, d • z, d • x, ?_, hw, fun i => ?_, fun i => ?_⟩
  · change ‖d • (z,x)‖ = 1
    rw [norm_smul]
    unfold d
    rw [norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm I, mul_left_comm w, ← hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm (-I), mul_left_comm (h.twist i), ← mul_add, mul_left_comm w, ← hx,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem nearSum {α G : Type*} [TopologicalSpace G] [AddCommMonoid G] [ContinuousAdd G]
    {s : Finset α} {x : Hy (α → G)} {u : α → G}
    (h : ∀ i ∈ s, Near (𝓝 (u i)) (x i)) :
    Near (𝓝 (∑ i ∈ s, u i)) (∑ i ∈ s, x i) :=
  tendsto_finsetSum s fun i hi => (h i hi).tendsto

theorem nearEigen {a b w : Hy ℂ} {a' b' : ℂ} (ha : Near (𝓝 a') a)
    (hb : Near (𝓝 b') b) (ne : b' ≠ 0) (he : Ev (a = w * b)) :
    ∃ W, Near (𝓝 W) w :=
  ⟨_, (ha.div hb ne).congr (((hb.ev_ne (.const _) ne).and he).mono fun h =>
    (div_eq_iff h.1).mpr h.2)⟩

theorem Clear.lim (h : Hy (Bow n)) {g : Bow n} (clear : Clear g)
    (zz : ∀ i j, Near (𝓝 (g.zz i j)) (h.zz i j))
    (zp : ∀ i j, Near (𝓝 (g.zp i j)) (h.zp i j))
    (pp : ∀ i j, Near (𝓝 (g.pp i j)) (h.pp i j))
    (tw : ∀ i, Near (𝓝 (g.twist i)) (h.twist i)) :
    Ev (Clear h) := by
  by_contra he
  have bad := (ev_not.mpr he).mono fun hn => witness _ hn
  simp only [ev_exists, ev_and] at bad
  obtain ⟨w,z,x,hn,hi,hz,hx⟩ := bad
  obtain ⟨⟨Z,X⟩, hpair⟩ := exists_near_of_norm_le (hn.mono fun h => h.le)
  have ne : ¬(Z = 0 ∧ X = 0) := by
    have := hpair.norm.eq_of_const hn
    rintro ⟨rfl,rfl⟩
    simp at this
  have nz := hpair.fst.apply
  have nx := hpair.snd.apply
  have jz (i) := (Near.const I).mul (nx i)
  have jx (i) := ((Near.const (-I)).mul (nz i)).add ((tw i).mul (nx i))
  have cz (i) : Near (𝓝 (∑ j, (g.zz i j * Z j + g.zp i j * X j)))
      (∑ j, (h.zz i j * z j + h.zp i j * x j)) :=
    nearSum fun j _ => ((zz i j).mul (nz j)).add ((zp i j).mul (nx j))
  have cx (i) : Near (𝓝 (∑ j, (conj (g.zp j i) * Z j + g.pp i j * X j)))
      (∑ j, (conj (h.zp j i) * z j + h.pp i j * x j)) :=
    nearSum fun j _ =>
      (((zp j i).map_nhds Complex.continuous_conj.continuousAt).mul (nz j)).add
        ((pp i j).mul (nx j))
  have ex : ∃ W, Near (𝓝 W) w := by
    by_cases e : ∃ i, X i ≠ 0
    · obtain ⟨i,ei⟩ := e
      exact nearEigen (cz i) (jz i) (mul_ne_zero Complex.I_ne_zero ei) (hz.mono (· i))
    push Not at e
    obtain ⟨i,ei⟩ := Function.ne_iff.mp (show Z ≠ 0 from fun h => ne ⟨h, funext e⟩)
    change Z i ≠ 0 at ei
    exact nearEigen (cx i) (jx i) (by simp [e, ei]) (hx.mono (· i))
  obtain ⟨W,nw⟩ := ex
  exact ne (clear W
    ((Near.const _).le (nw.map_nhds Complex.continuous_im.abs.continuousAt) hi) Z X
    (fun i => (cz i).eq_of_eq (nw.mul (jz i)) (hz.mono (· i)))
    (fun i => (cx i).eq_of_eq (nw.mul (jx i)) (hx.mono (· i))))

/-! ## Stack estimates -/

lemma limitExists {G : Type*} [SeminormedAddCommGroup G] [ProperSpace G]
    {x : Hy G} (h : ‖x‖ ≲ 1) : ∃ y, Near (𝓝 y) x := by
  obtain ⟨_, he⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (he.mono fun h => (le_abs_self _).trans h)

lemma arrive {G : Type*} [SeminormedAddCommGroup G] {x : Hy G} {y : G}
    (h : ‖x - y‖ ≺ 1) : Near (𝓝 y) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  simp only [dist_eq_norm_sub]
  change Ev (‖x-y‖ < ε)
  aprice [h, he]

lemma arriveZero {G : Type*} [SeminormedAddCommGroup G] {x : Hy G}
    (h : ‖x‖ ≺ 1) : Near (𝓝 0) x :=
  arrive (by simpa only [sub_zero])

lemma land {x : Hy ℝ} {y : ℝ}
    (h : x - y ≺ 1) : Near (𝓝 y) x :=
  arrive (by ugrow [h])

lemma landZero {x : Hy ℝ}
    (h : x ≺ 1) : Near (𝓝 0) x :=
  arriveZero (by ugrow [h])

def liftScale (D : ℝ) : ℝ := √√D

/-- Label an index inner or outer. -/
abbrev Inner (a b : Fin n) (i : Fin n) := i = a ∨ i = b

end Sway
end

section
namespace StackLike

open Ultra WGeo Sway Filter Topology

variable {n : ℕ} {p : Hy (Pattern n)} {D : Hy ℝ} {a b : Fin n} {m : ℝ}
variable (h : StackLike p D a b m)

include h

theorem growth : 1 ≺ D ∧ Ev (0 < D) := by
  refine ⟨?_, h.grow.ev (eventually_gt_atTop _)⟩
  intro hn
  obtain ⟨C,hC⟩ := bound_one_iff.mp hn
  have e := h.grow.ev (eventually_gt_atTop C)
  obtain ⟨_,ge,lt⟩ := (hC.and e).exists_point
  exact lt.not_ge ((le_abs_self _).trans ge)

theorem lift :
    1 ≺ liftScale D ∧ liftScale D ^ 2 ≺ D ∧ Ev (liftScale D ≠ 0) := by
  unfold liftScale
  ugrow [h.growth]

theorem RP (i) : Ev (0 < p.R i) :=
  h.shape.mono fun g => g.R_pos _

theorem low (i) : 1 ≲ p.R i := by
  by_cases hi : i = a
  · subst i
    aprice [h.r1]
  by_cases hi' : i = b
  · subst i
    aprice [h.r2]
  ugrow [h.outer i hi hi', h.growth]

theorem radii (i j) :
    1 ≲ rad p i j ∧ rad p i j ≲ D ^ n ∧
    p.R i ≲ rad p i j ∧ p.R j ≲ rad p i j := by
  unfold rad
  ugrow [h.low i, h.RP i, h.RP j, h.upper i, h.upper j]

theorem gapErr {i j} (ne : i ≠ j) :
    |dt p i j| - rad p i j ≲ rad p i j / D := by
  have e : D * (|dt p i j| / rad p i j - 1) ≲ 1 := h.error i j ne
  have eq : Ev ((|dt p i j| / rad p i j - 1) * rad p i j =
      |dt p i j| - rad p i j) := by
    have nz : Ev (rad p i j ≠ 0) := by ugrow [(h.radii i j).1]
    filter_upwards [nz] with _ hn
    rw [sub_mul, div_mul_cancel₀ _ hn, one_mul]
  ugrow [eq, e, (h.radii i j).1, h.growth]

theorem spans {i j} (ne : i ≠ j) :
    dt p i j ≐ rad p i j := by
  ugrow [h.gapErr ne, (h.radii i j).1, h.growth]

theorem spans_le (i j) : dt p i j ≲ rad p i j := by
  rcases eq_or_ne i j with rfl|ne
  · simp only [dt, sub_self]
    exact Bound.zero
  exact (h.spans ne).1

theorem pulling {i j} (ne : i ≠ j) :
    p.pull i j ≲ (D * rad p i j)⁻¹ := by
  have diff : (dt p i j)^2 - (rad p i j)^2 ≲ (rad p i j)^2 / D := by
    have eq : Ev ((dt p i j)^2 - (rad p i j)^2 =
        (|dt p i j| + rad p i j) * (|dt p i j| - rad p i j)) :=
      .of_forall (by intro; rw [← sq_sub_sq, sq_abs])
    ugrow [eq, h.spans ne, h.gapErr ne]
  change Pair.f (dt p i j) (rad p i j) ≲ _
  unfold Pair.f
  ugrow [diff, h.spans ne, (h.radii i j).1]

theorem dRb (i j) :
    Pair.dR (dt p i j) (rad p i j) ≲ (rad p i j)⁻¹ := by
  unfold Pair.dR
  ugrow [h.spans_le i j, (h.radii i j).1]

theorem fTb (i j) :
    Pair.fT (dt p i j) (rad p i j) ≲ ((rad p i j)^2)⁻¹ := by
  unfold Pair.fT
  ugrow [h.spans_le i j, (h.radii i j).1]

theorem fRb (i j) :
    fR (dt p i j) (rad p i j) ≲ ((rad p i j)^2)⁻¹ := by
  unfold fR
  ugrow [h.spans_le i j, (h.radii i j).1]

theorem dRRb (i j) :
    dRR (dt p i j) (rad p i j) ≲ ((rad p i j)^2)⁻¹ := by
  unfold dRR
  ugrow [h.spans_le i j, (h.radii i j).1]

theorem slowLog (k : ℕ) (x : Hy ℝ) (hp : Ev (0 ≤ x)) (hx : 1 ≲ x)
    (hx' : x ≲ D ^ k) : Real.log x ≺ liftScale D := by
  have pow : Ev (0 < D^k) := h.growth.2.mono (fun hd => pow_pos hd _)
  have ex : Ev (D⁻¹ ≤ x ∧ x ≤ D^k * D) := by ugrow [h.growth, hp, hx, hx', pow]
  have l : Ev (-Real.log D ≤ Real.log x ∧ Real.log x ≤ k * Real.log D + Real.log D) := by
    filter_upwards [h.growth.2, ex] with _ dn xb
    have xp := lt_of_lt_of_le (inv_pos.mpr dn) xb.1
    rw [← Real.log_inv, ← Real.log_pow, ← Real.log_mul (by positivity) dn.ne']
    exact ⟨Real.log_le_log (by positivity) xb.1, Real.log_le_log xp xb.2⟩
  have ld : Real.log D ≺ liftScale D := by
    have e : Ev (0 ≤ Real.log D ∧ Real.log D ≤ 8 * √√√D) := by
      filter_upwards [near_atTop.mp h.grow 1] with _ hd
      have h1 : 0 < D := by positivity
      have := Real.log_le_sub_one_of_pos (show 0 < √√√D from by positivity)
      rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_sqrt h1.le] at this
      exact ⟨Real.log_nonneg hd, by linarith⟩
    unfold liftScale
    ugrow [e, h.growth]
  ugrow [l, ld]

theorem delay_le (i j) :
    delay p i j ≺ liftScale D := by
  have l : Real.log (dt p i j ^ 2 + rad p i j ^ 2) ≺ liftScale D := by
    apply h.slowLog (n+n)
    · exact .of_forall (by intro; positivity)
    · ugrow [(h.radii i j).1]
    simp_rw [pow_add]
    ugrow [(h.radii i j).2.1, h.spans_le i j]
  unfold delay Pair.F
  ugrow [l, h.lift.1]

theorem smallSide {i j} (ne : i ≠ j) (out : ¬ (Inner a b i ∧ Inner a b j)) :
    p.R i * p.R j ≲ (rad p i j)^2 / D := by
  rcases not_and_or.mp out with ho|ho
  · ugrow [h.separate i j (not_or.mp ho).1 (not_or.mp ho).2 ne, (h.radii i j).2.2, h.growth]
  · ugrow [h.separate j i (not_or.mp ho).1 (not_or.mp ho).2 ne.symm, (h.radii i j).2.2, h.growth]

theorem xx_le (i j) : xx p i j ≺ liftScale D := by
  rcases eq_or_ne i j with rfl|ne
  · have bend : (∑ k ∈ Finset.univ.erase i, xxBend p i k) ≲ 1 := by
      apply Bound.sum
      intro k _
      unfold xxBend
      ugrow [h.dRRb i k, h.scale i, h.scale k, (h.radii i k).2.2]
    simp only [xx, ↓reduceIte]
    ugrow [bend, h.delay_le i i, h.lift.1, h.locks i]
  · simp only [xx, ne, ↓reduceIte]
    ugrow [h.dRb i j, h.delay_le i j, h.lift.1, h.dRRb i j, (h.radii i j).2.2]

theorem bendAway {i j} (ne : i ≠ j) (out : ¬ (Inner a b i ∧ Inner a b j)) :
    Near (𝓝 0) (xxBend p i j) := by
  unfold xxBend
  apply landZero
  ugrow [h.smallSide ne out, h.dRRb i j, h.scale i, h.scale j, h.growth]

theorem ttAway {i j} (ne : i ≠ j) (out : ¬ (Inner a b i ∧ Inner a b j)) :
    tt p i j ≲ D⁻¹ := by
  unfold tt
  ugrow [h.smallSide ne out, h.fTb i j, h.scale i, h.scale j]

theorem txAway {i j} (ne : i ≠ j) (out : ¬ (Inner a b i ∧ Inner a b j)) :
    tx p i j ≲ D⁻¹ := by
  unfold tx
  ugrow [h.smallSide ne out, h.fRb i j, h.pulling ne, h.scale i, (h.radii i j).2.2]

omit h in
theorem close_le {x : Hy ℝ} {e : Hy (Fin n → Fin n → ℝ)} (i j : Fin n)
    (off : i ≠ j → e i j ≲ x) (diag : i = j → ∀ k, k ≠ i → e k i ≲ x) :
    close e i j ≲ x := by
  rcases eq_or_ne i j with rfl|ne
  · simp only [close, ↓reduceIte]
    exact (Bound.sum fun k hk => diag rfl k (Finset.mem_erase.mp hk).1).neg
  simp only [close, ne, ↓reduceIte]
  exact off ne

theorem slope_le (i j) : close (stiffness p) i j ≲ D⁻¹ := by
  have off {i j} (ne : i ≠ j) : stiffness p i j ≲ D⁻¹ := by
    unfold stiffness
    ugrow [h.pulling ne, h.spans ne, (h.radii i j).2.2, h.scale i, h.scale j]
  exact close_le i j off (fun _ _ => off)

variable {v : Hy (Fin n → Fin n → ℝ)} (hv : Ev (Bend v))
include hv

omit h in
lemma v_le (i j) : v i j ≲ 1 :=
  bound_one_iff.mpr ⟨_, hv.mono fun e => (e i j).1⟩

theorem spin_le (i j) : ‖spin p v i j‖ ≺ liftScale D := by
  rcases eq_or_ne i j with rfl|ne
  · have dil : p.dilation i ≲ 1 := by
      change (∑ j, p.m j * Pair.dR (dt p i j) (rad p i j)) ≲ _
      apply Bound.sum
      intro j _
      ugrow [h.dRb i j, (h.radii i j).2.2, h.scale j]
    simp only [spin, ↓reduceIte, Complex.norm_real]
    ugrow [dil, h.delay_le i i, h.locks i, h.scale i, h.lift.1]
  · simp only [spin, ne, ↓reduceIte]
    vgrow [h.pulling ne, h.spans ne, h.growth, h.delay_le i j, v_le hv i j, h.lift.1]

omit hv in
theorem tilt_re (i j) :
    (close (tilt p v) i j).re ≺ 1 := by
  have off {i j} (ne : i ≠ j) :
      (tilt p v i j).re ≲ D⁻¹ := by
    simp [tilt]
    ugrow [h.scale i, h.pulling ne, (h.radii i j).2.2]
  have : (close (tilt p v) i j).re ≲ D⁻¹ := by
    rcases eq_or_ne i j with rfl|ne
    · simp only [close, ↓reduceIte, Complex.neg_re, Complex.re_sum]
      apply Bound.neg
      exact Bound.sum fun _ hk => off (Finset.mem_erase.mp hk).1
    simp only [close, ne, ↓reduceIte]
    exact off ne
  ugrow [this, h.growth]

theorem tilt_im (i j) :
    (close (tilt p v) i j).im ≲ 1 := by
  have off {i j} (ne : i ≠ j) :
      (tilt p v i j).im ≲ 1 := by
    simp [tilt]
    ugrow [h.scale i, h.spans ne, (h.radii i j).2.2, v_le hv i j]
  rcases eq_or_ne i j with rfl|ne
  · simp only [close, ↓reduceIte, Complex.neg_im, Complex.im_sum]
    apply Bound.neg
    exact Bound.sum fun _ hk => off (Finset.mem_erase.mp hk).1
  simp only [close, ne, ↓reduceIte]
  exact off ne

/-! ## First harmonic: triangular limit

Here we grow all position columns like D to a small positive power,
shrinking all momentum columns by the same factor. Thus the position-position
and momentum-momentum blocks *both* go to zero. The scaled pencil
has a triangular limit (in fact, block diagonal in evolution form).
The diagonal blocks are limits of real matrices, symmetric with
respect to weights that may be singular in the limit. We exclude
nonreal eigenvalues without characteristic polynomials: an eigenvector
would eventually make every active row dissipative with the same strict
sign, contradicting exact symmetry with positive weights.
-/
open scoped ComplexConjugate
open Complex (I)
omit h hv

lemma balance (A : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (symm : ∀ i j, d i * A i j = d j * A j i) (x : Fin n → ℂ) :
    ∑ i, d i * (conj (x i) * ∑ j, A i j * x j).im = 0 := by
  simp_rw [Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
  let f i j := d i * (conj (x i) * (A i j * x j)).im
  have eq (i j) : f i j = -f j i := by
    simp [f]
    linear_combination ((x i).re * (x j).im - (x j).re * (x i).im) * symm i j
  change ∑ i, ∑ j, f i j = 0
  rw [← neg_eq_self]
  conv_lhs => rw [Finset.sum_comm]
  simp_rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (eq ..).symm

def Balanced (A : Fin n → Fin n → ℝ) : Prop :=
  ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ ∀ i j, d i * A i j = d j * A j i

lemma castNear {x : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) x) :
    Near (𝓝 (a : ℂ)) (Complex.ofReal x) :=
  h.map_nhds Complex.continuous_ofReal.continuousAt

lemma noGrowth {A : Hy (Fin n → Fin n → ℝ)} {M : Fin n → Fin n → ℝ}
    (near : ∀ i j, Near (𝓝 (M i j)) (A i j)) (hb : Ev (Balanced A))
    (x : Fin n → ℂ) {w : ℂ} (hw : w.im ≠ 0)
    (eq : ∀ i, ∑ j, M i j * x j = w * x i) :
    x = 0 := by
  have sign : Ev (∀ i, x i ≠ 0 →
      0 < w.im * (conj (x i) * ∑ j, A i j * x j).im) := by
    refine eventually_all.mpr fun i => ?_
    rcases eq_or_ne (x i) 0 with e|ne
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    have hx : Near (𝓝 (w * x i)) (∑ j, A i j * x j) := by
      rw [← eq]
      exact nearSum fun _ _ => (castNear (near ..)).mul (.const _)
    have hf := (Near.const w.im).mul
      (((Near.const (conj (x i))).mul hx).map_nhds Complex.continuous_im.continuousAt)
    apply (hf.ev_pos ?_).mono
    · exact fun h _ => h
    rw [mul_left_comm _ w, mul_comm (conj _) (x i), Complex.mul_conj, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hw) (Complex.normSq_pos.mpr ne)
  obtain ⟨_,pos,d,hd,symm⟩ := (sign.and hb).exists_point
  have zero := congrArg (w.im * ·) (balance A d symm x)
  simp only [mul_zero] at zero
  rw [Finset.mul_sum] at zero
  funext k
  change x k = 0
  by_contra ne
  refine (not_lt_of_ge zero.le) (Finset.sum_pos' ?_ ⟨k, Finset.mem_univ k, ?_⟩)
  · intro i _
    rcases eq_or_ne (x i) 0 with e|e
    · simp [e]
    rw [mul_left_comm]
    exact (mul_pos (hd i) (pos i e)).le
  rw [mul_left_comm]
  exact mul_pos (hd k) (pos k ne)

lemma Balanced.transpose {A : Fin n → Fin n → ℝ} (hb : Balanced A) :
    Balanced (fun i j => A j i) := by
  obtain ⟨d,hd,symm⟩ := hb
  refine ⟨_, fun i => inv_pos.mpr (hd i), fun i j => ?_⟩
  have := hd i
  have := hd j
  field_simp
  linear_combination symm j i

def straight (M : Fin n → Fin n → ℝ) : Bow n where
  zz _ _ := 0
  zp i j := I * M i j
  pp _ _ := 0
  twist _ := 0

theorem straight_clear {A : Hy (Fin n → Fin n → ℝ)} {M : Fin n → Fin n → ℝ}
    (near : ∀ i j, Near (𝓝 (M i j)) (A i j)) (hb : Ev (Balanced A)) :
    Clear (straight M) := by
  intro w hw z x hz hx
  have ne : w.im ≠ 0 := by intro e; rw [e] at hw; norm_num at hw
  constructor
  · apply noGrowth (A := fun i j => A j i) (M := fun i j => M j i)
      (fun i j => near j i) (hb.mono (fun h => h.transpose)) _ ne
    intro i
    apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
    rw [mul_left_comm _ w]
    simpa [straight, mul_assoc, ← Finset.mul_sum] using hx i
  · apply noGrowth near hb _ ne
    intro i
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [mul_left_comm _ w]
    simpa [straight, mul_assoc, ← Finset.mul_sum] using hz i

theorem tilt_balanced (p : Pattern n) (hp : p.Shape)
    (v : Fin n → Fin n → ℝ) (hv : Bend v) :
    Balanced (fun i j => (close (tilt p v) i j).im) := by
  refine ⟨_, fun i => inv_pos.mpr (hp.m_pos i), fun i j => ?_⟩
  rcases eq_or_ne i j with rfl|ne
  · rfl
  have := hp.m_pos i
  have := hp.m_pos j
  have dt : dt p i j = -dt p j i := (neg_sub _ _).symm
  simp [close, ne, ne.symm, tilt, dt, (hv i j).2]
  field_simp

include h hv

theorem first_for :
    Ev (Clear (planeBow p v)) := by
  let A : Hy (Fin n → Fin n → ℝ) := fun i j => (close (tilt p v) i j).im
  have hb : Ev (Balanced A) :=
    (h.shape.and hv).mono fun hyp => tilt_balanced _ hyp.1 _ hyp.2
  have limits (i j) : ∃ y, Near (𝓝 y) (A i j) :=
    limitExists (by unfold A; ugrow [h.tilt_im hv i j])
  choose M near using limits
  suffices Ev (Clear (stretch (planeBow p v) (fun _ => liftScale D))) from
    (this.and h.lift.2.2).mono fun hc => Clear.descale (fun _ => hc.2) hc.1
  apply Clear.lim _ (straight_clear near hb)
  · intro i j
    simp only [stretch, planeBow, straight]
    apply arriveZero
    simp only [norm_mul, Complex.norm_real]
    ugrow [h.slope_le i j, h.lift.2.1]
  · intro i j
    simp only [stretch, planeBow, straight]
    have lim := (castNear (landZero (h.tilt_re (v := v) i j))).add
      ((castNear (near i j)).mul (.const I))
    simp only [Complex.ofReal_zero, zero_add, A, Complex.re_add_im] at lim
    rw [mul_comm I]
    apply lim.congr
    filter_upwards [h.lift.2.2] with _ ne
    rw [div_self (by exact_mod_cast ne), one_mul]
  · intro i j
    simp only [stretch, planeBow, straight]
    apply arriveZero
    simp only [norm_div, norm_mul, Complex.norm_real]
    ugrow [h.spin_le hv i j, h.lift.1]
  · intro i
    simp only [stretch, planeBow, straight]
    apply arriveZero
    simp only [norm_div, norm_pow, Complex.norm_real]
    ugrow [h.scale i, h.lift.1]

omit hv in
theorem plane : Ev (PlaneClear p) := by
  unfold PlaneClear
  rw [ev_forall]
  intro v
  rw [ev_imp]
  exact h.first_for

omit h hv

/-! ## Zero harmonic: a two-site calculation

This time we grow just the **outer** position columns (time columns
in this harmonic), and shrink outer momentum columns (mass columns).
Again this gives a bounded limit. In fact, all the outer blocks of that limit Hessian vanish.

We first record the calculation for a limit supported on two sites,
then show convergence to an instance of it.
-/

def tile (a b : Fin n) (A B C D : ℝ) (i j : Fin n) : ℝ :=
  if i = a then (if j = a then A else if j = b then B else 0)
  else if i = b then (if j = a then C else if j = b then D else 0)
  else 0

def heart (a b : Fin n) (M u v X Y Z : ℝ) : Bow n where
  zz i j := tile a b (-M) M M (-M) i j
  zp i j := tile a b (-v) u v (-u) i j
  pp i j := tile a b X Z Z Y i j
  twist _ := 0

lemma tile_outer {i j} (out : ¬ (Inner a b i ∧ Inner a b j))
    (A B C D : ℝ) : tile a b A B C D i j = 0 := by
  rcases not_and_or.mp out with h|h <;>
    simp [tile, (not_or.mp h).1, (not_or.mp h).2]

lemma twoSum (ne : a ≠ b) {f : Fin n → ℂ}
    (hf : ∀ i, ¬ Inner a b i → f i = 0) :
    ∑ i, f i = f a + f b := by
  rw [← Finset.sum_subset (Finset.subset_univ {a,b})]
  · simp [ne]
  · exact fun i _ he => hf _ (by simpa [Sway.Inner] using he)

lemma reduced {M A Q : ℝ} (hg : M*Q + A^2 < 0.45^2) {w : ℂ} (hw : 0.45 ≤ |w.im|)
    (x t : ℂ) (e : M*t - A*x = w * (I*x)) (f : Q*x + A*t = w * (I*t)) :
    x = 0 ∧ t = 0 := by
  have ne : w.im ≠ 0 := by intro h; rw [h] at hw; norm_num at hw
  have det : (M : ℂ)*Q + A^2 + w^2 ≠ 0 := by
    intro eq
    have re := congrArg Complex.re eq
    have im := congrArg Complex.im eq
    simp [sq] at re im
    have prod : w.re * w.im = 0 := by linarith only [im]
    rw [(mul_eq_zero.mp prod).resolve_right ne] at re
    linarith only [sq_abs w.im, pow_le_pow_left₀ (by norm_num) hw 2, hg, re]
  constructor
  · apply (mul_eq_zero.mp _).resolve_left det
    linear_combination (I*w - A) * e + M * f + (x*w^2) * Complex.I_sq
  · apply (mul_eq_zero.mp _).resolve_left det
    linear_combination Q * e + (A + I*w) * f + (t*w^2) * Complex.I_sq

lemma heart_clear (ne : a ≠ b) {M u v X Y Z : ℝ}
    (hg : M * (X+Y-2*Z) + (u+v)^2 < 0.45^2) :
    Clear (heart a b M u v X Y Z) := by
  intro w hw z x hz hx
  simp only [heart, Complex.conj_ofReal, zero_mul, add_zero] at hz hx
  have wn : w ≠ 0 := by rintro rfl; norm_num at hw
  have za := hz a
  have zb := hz b
  have xa := hx a
  have xb := hx b
  rw [twoSum ne] at za zb xa xb
  all_goals try
    intro j hj
    simp [tile, (not_or.mp hj).1, (not_or.mp hj).2]
  simp only [tile, ne.symm, ↓reduceIte, Complex.ofReal_neg] at za zb xa xb
  have xsum : x b = -x a := by
    apply mul_left_cancel₀ wn
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination - za - zb
  rw [xsum] at za xa xb
  have rd : x a = 0 ∧ z b - z a = 0 := by
    apply reduced hg hw
    · push_cast
      linear_combination za
    · push_cast
      linear_combination xa - xb
  rw [rd.1, sub_eq_zero.mp rd.2] at xa
  have z0 : z a = 0 := by simpa [wn] using xa.symm
  suffices ∀ i, z i = 0 ∧ x i = 0 from
    ⟨funext fun i => (this i).1, funext fun i => (this i).2⟩
  intro i
  rcases eq_or_ne i a with e|ha
  · rw [e]; exact ⟨z0, rd.1⟩
  rcases eq_or_ne i b with e|hb
  · rw [e, sub_eq_zero.mp rd.2, z0, xsum, rd.1, neg_zero]
    exact ⟨rfl,rfl⟩
  simpa [wn, tile, ha, hb] using And.intro (hx i).symm (hz i).symm

def innerX (c m : ℝ) := c + (-Real.log 4 / 2 + offset) + 3/2 + m/18
def innerY (c m : ℝ) := c + (-Real.log 16 / 2 + offset) + 3/2 + (4/m)/18
def across := -Real.log 18 / 2 + offset + 3/2 + 2/18

def pairBow (a b : Fin n) (m c d : ℝ) :=
  heart a b (m/18) (2/18) (-m/18) (innerX c m) (innerY d m) across

lemma log_margin : Real.log 18 - Real.log 4 / 2 - Real.log 16 / 2 ≤ 0.86 := by
  have he : Real.log (3/2) ≤ 0.43 := (Real.log_le_iff_le_exp (by norm_num)).mpr
    (le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg (by norm_num)))
  have h : Real.log 18 + Real.log 18 - (Real.log 4 + Real.log 16) =
      (4:ℕ) * Real.log (3/2) := by
    rw [← Real.log_mul, ← Real.log_mul, ← Real.log_div, ← Real.log_pow] <;> norm_num
  linarith

lemma pair_clear (ne : a ≠ b) (mass : 2.35 ≤ m ∧ m ≤ 2.36)
    {c d : ℝ} (hc : c ≤ 0.22) (hd : d ≤ 0.41) :
    Clear (pairBow a b m c d) := by
  apply heart_clear ne
  have pos : 0 < m := by linarith
  have xx : innerX c m + innerY d m - 2*across ≤ 1.5 := by
    have : 4/m ≤ 1.71 := (div_le_iff₀ pos).mpr (by linarith)
    unfold innerX innerY across
    linarith [log_margin]
  have mix : (2/18 + -m/18)^2 ≤ 0.0004 := by
    linarith only [mass.2, mul_nonneg (sub_nonneg.mpr mass.1) (sub_nonneg.mpr mass.2)]
  calc
    _ ≤ (2.36/18) * 1.5 + 0.0004 :=
      add_le_add (mul_le_mul_of_nonneg_left xx (by positivity) |>.trans (by linarith only [mass.2])) mix
    _ < _ := by norm_num

def stretchOuter (D : ℝ) (a b : Fin n) (i : Fin n) : ℝ :=
  if Inner a b i then 1 else liftScale D

/-! ### Convergence of the coefficients -/

structure Off (p : Hy (Pattern n)) (i j : Fin n) (M u Z r : ℝ) : Prop where
  time : Near (𝓝 M) (tt p i j)
  mix : Near (𝓝 u) (tx p i j)
  energy : Near (𝓝 Z) (xx p i j)
  bend : Near (𝓝 r) (xxBend p i j)

theorem nearF {t r : ℝ} {x y : Hy ℝ}
    (hx : Near (𝓝 t) x) (hy : Near (𝓝 r) y) (pos : 0 < r) :
    Near (𝓝 (Pair.F t r)) (Pair.F x y) := by
  have N := (hx.pow 2).add (hy.pow 2)
  have nz : t^2 + r^2 ≠ 0 := by positivity
  exact (((N.map_nhds (Real.continuousAt_log nz)).neg.div (.const 2) two_ne_zero).add
    ((hx.pow 2).div N nz))

lemma pairOff {i j : Fin n} (ne : i ≠ j) {x y r s t : ℝ}
    (mx : Near (𝓝 x) (p.m i)) (my : Near (𝓝 y) (p.m j))
    (ri : Near (𝓝 r) (p.R i)) (rj : Near (𝓝 s) (p.R j))
    (ht : Near (𝓝 t) (dt p i j)) (pos : x ≠ 0) (pr : 0 < r+s) :
    Off p i j
      (x * y * Pair.fT t (r+s))
      (x * (-Pair.f t (r+s) + s * fR t (r+s)))
      (Pair.F t (r+s) + offset - (r+s) * Pair.dR t (r+s) + r*s*dRR t (r+s))
      ((y/x) * r^2 * dRR t (r+s)) := by
  have hr := ri.add rj
  have t2 := ht.pow 2
  have r2 := hr.pow 2
  have cross := ((Near.const 6).mul t2).mul r2
  have t3 := (Near.const 3).mul t2
  have N := t2.add r2
  have nz : t^2 + (r+s)^2 ≠ 0 := by positivity
  have n3 := pow_ne_zero 3 nz
  have n2 := pow_ne_zero 2 nz
  have bend := ((((Near.const (-3)).mul (ht.pow 4)).add cross).add (hr.pow 4)).div (N.pow 3) n3
  have f := (ht.mul (t2.sub r2)).div (N.pow 2) n2
  have ft := ((cross.sub (ht.pow 4)).sub (hr.pow 4)).div (N.pow 3) n3
  have fr := ((((Near.const (-2)).mul hr).mul ht).mul (t3.sub r2)).div (N.pow 3) n3
  have dr := (hr.neg.mul (t3.add r2)).div (N.pow 2) n2
  refine ⟨(mx.mul my).mul ft, mx.mul (f.neg.add (rj.mul fr)), ?_,
    ((my.div mx pos).mul (ri.pow 2)).mul bend⟩
  simp only [xx, ne, ↓reduceIte]
  exact (((nearF ht hr pr).add (.const offset)).sub (hr.mul dr)).add ((ri.mul rj).mul bend)

include h

lemma offFwd : Off p a b (m/18) (2/18) across (m/18) := by
  have dt : Near (𝓝 (-3)) (dt p a b) := by
    simpa [dt] using (land h.gap).neg
  unfold across
  convert pairOff h.ne (land h.m1) (land h.m2) (land h.r1) (land h.r2) dt
    one_ne_zero (by norm_num) using 1
  all_goals norm_num [Pair.fT, Pair.f, fR, Pair.F, Pair.dR, dRR] <;> ring

lemma offBack : Off p b a (m/18) (-m/18) across ((4/m)/18) := by
  unfold across
  convert pairOff h.ne.symm (land h.m2) (land h.m1) (land h.r2) (land h.r1)
    (land h.gap) (by linarith [h.mass.1]) (by norm_num) using 1
  all_goals norm_num [Pair.fT, Pair.f, fR, Pair.F, Pair.dR, dRR]; ring

omit h

lemma nearOneTerm {f : Hy (Fin n → ℝ)} {x : ℝ} {i j : Fin n} (ne : i ≠ j)
    (xj : Near (𝓝 x) (f j))
    (rest : ∀ k, k ≠ i → k ≠ j → Near (𝓝 0) (f k)) :
    Near (𝓝 x) (∑ k ∈ Finset.univ.erase i, f k) := by
  let z k := if k = j then x else 0
  have sum : ∑ k ∈ Finset.univ.erase i, z k = x := by simp [z,ne.symm]
  rw [← sum]
  apply nearSum
  intro k hk
  rcases eq_or_ne k j with rfl|nk
  · simpa [z] using xj
  · simpa [z,nk] using rest k (Finset.mem_erase.mp hk).1 nk

lemma xxSingle {c r y : ℝ} {i j : Fin n} (ne : i ≠ j)
    (lock : Near (𝓝 c) (p.lock i / p.m i))
    (ri : Near (𝓝 r) (p.R i)) (pos : 0 < r)
    (bend : Near (𝓝 y) (xxBend p i j))
    (rest : ∀ k, k ≠ i → k ≠ j → Near (𝓝 0) (xxBend p i k)) :
    Near (𝓝 (c + (Pair.F 0 (r+r) + offset) + 3/2 + y)) (xx p i i) := by
  simp only [xx, delay, dt, sub_self, ↓reduceIte]
  refine ((lock.add ((nearF (.const 0) (ri.add ri) ?_).add (.const offset))).add
    (.const _)).add (nearOneTerm ne bend rest)
  exact add_pos pos pos

lemma closeCore {u v : ℝ} {e : Hy (Fin n → Fin n → ℝ)}
    (ne : a ≠ b)
    (fwd : Near (𝓝 u) (e a b))
    (back : Near (𝓝 v) (e b a))
    (rest : ∀ i j, ¬ Inner a b i → i ≠ j → Near (𝓝 0) (e i j))
    {i j} (hi : Inner a b i) (hj : Inner a b j) :
    Near (𝓝 (tile a b (-v) u v (-u) i j)) (close e i j) := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp only [tile, close, ne.symm, ne, ↓reduceIte]
  · exact (nearOneTerm ne back (fun k ki kj => rest k _ (not_or.mpr ⟨ki,kj⟩) ki)).neg
  · exact fwd
  · exact back
  · exact (nearOneTerm ne.symm fwd (fun k ki kj => rest k _ (not_or.mpr ⟨kj,ki⟩) ki)).neg

lemma closeAway {e : Hy (Fin n → Fin n → ℝ)}
    (small : ∀ {i j}, i ≠ j → ¬ (Inner a b i ∧ Inner a b j) → e i j ≲ D⁻¹)
    {i j} (out : ¬ (Inner a b i ∧ Inner a b j)) :
    close e i j ≲ D⁻¹ := by
  apply close_le i j (fun ne => small ne out)
  rintro rfl k ne
  exact small ne fun ⟨_,hi⟩ => out ⟨hi,hi⟩

include h
variable {c d : ℝ}
    (la : Near (𝓝 c) (p.lock a / p.m a))
    (lb : Near (𝓝 d) (p.lock b / p.m b))

include la lb in
lemma xxCore {i j} (hi : Inner a b i) (hj : Inner a b j) :
    Near (𝓝 (tile a b (innerX c m) across across (innerY d m) i j)) (xx p i j) := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp only [tile, h.ne.symm, ↓reduceIte]
  · have := xxSingle h.ne la (land h.r1) (by norm_num) h.offFwd.bend fun k ki kj =>
      h.bendAway ki.symm fun he => not_or.mpr ⟨ki,kj⟩ he.2
    norm_num [Pair.F] at this
    convert this using 2
    unfold innerX
    ring
  · exact h.offFwd.energy
  · exact h.offBack.energy
  · have := xxSingle h.ne.symm lb (land h.r2) (by norm_num) h.offBack.bend fun k ki kj =>
      h.bendAway ki.symm fun he => not_or.mpr ⟨kj,ki⟩ he.2
    norm_num [Pair.F] at this
    convert this using 2
    unfold innerY
    ring

lemma outer_scale (i) :
    1 ≲ stretchOuter D a b i ∧ stretchOuter D a b i ≲ liftScale D := by
  by_cases g : Inner a b i <;>
    simp only [stretchOuter, g, ↓reduceIte] <;>
    ugrow [h.lift.1]

lemma outer_gain {i j} (out : ¬ (Inner a b i ∧ Inner a b j)) :
    liftScale D ≲ stretchOuter D a b i * stretchOuter D a b j := by
  have one {i} (o : ¬ Inner a b i) : liftScale D ≲ stretchOuter D a b i := by
    simp only [stretchOuter, o, ↓reduceIte]
    exact .rfl
  rcases not_and_or.mp out with hi|hj
  · ugrow [one hi, (h.outer_scale j).1]
  · ugrow [one hj, (h.outer_scale i).1]

include la lb in
lemma limitCore (hc : c ≤ 0.22) (hd : d ≤ 0.41) :
    Ev (Clear (stretch (levelBow p) (stretchOuter D a b))) := by
  apply Clear.lim _ (pair_clear h.ne h.mass hc hd)
  · intro i j
    simp only [levelBow, stretch, pairBow, heart]
    by_cases core : Inner a b i ∧ Inner a b j
    · simp only [stretchOuter, core.1, core.2, ↓reduceIte, Complex.ofReal_one, one_mul]
      apply castNear
      refine closeCore h.ne h.offFwd.time h.offBack.time ?_ core.1 core.2
      intro k l o ne
      have small := h.ttAway ne (fun he => o he.1)
      apply landZero
      ugrow [small, h.growth]
    · rw [tile_outer core, Complex.ofReal_zero]
      apply arriveZero
      simp only [norm_mul, Complex.norm_real]
      ugrow [closeAway h.ttAway core, (h.outer_scale i).2, (h.outer_scale j).2, h.lift.2.1]
  · intro i j
    simp only [levelBow, stretch, pairBow, heart]
    by_cases core : Inner a b i ∧ Inner a b j
    · simp only [stretchOuter, core.1, core.2, ↓reduceIte, Complex.ofReal_one, div_one, one_mul]
      apply castNear
      refine closeCore h.ne h.offFwd.mix h.offBack.mix ?_ core.1 core.2
      intro k l o ne
      have small := h.txAway ne (fun he => o he.1)
      apply landZero
      ugrow [small, h.growth]
    · rw [tile_outer core, Complex.ofReal_zero]
      apply arriveZero
      simp only [norm_mul, norm_div, Complex.norm_real]
      ugrow [closeAway h.txAway core, (h.outer_scale i).2, (h.outer_scale j).1, h.lift.1, h.lift.2.1]
  · intro i j
    simp only [levelBow, stretch, pairBow, heart]
    by_cases core : Inner a b i ∧ Inner a b j
    · simpa only [stretchOuter, core.1, core.2, ↓reduceIte, Complex.ofReal_one,
        one_mul, div_one] using castNear (h.xxCore la lb core.1 core.2)
    · rw [tile_outer core, Complex.ofReal_zero]
      apply arriveZero
      simp only [norm_div, norm_mul, Complex.norm_real]
      ugrow [h.outer_gain core, h.xx_le i j]
  · intro i
    simp only [levelBow, stretch, pairBow, heart, zero_div]
    exact .const _

lemma level_ok : Ev (Clear (levelBow p)) := by
  have lim (i) : ∃ x, Near (𝓝 x) (p.lock i / p.m i) :=
    limitExists (by ugrow [h.locks i])
  obtain ⟨_,la⟩ := lim a
  obtain ⟨_,lb⟩ := lim b
  have hlim := h.limitCore la lb (la.le (.const _) h.lock1) (lb.le (.const _) h.lock2)
  filter_upwards [hlim, h.lift.2.2] with _ hc ne
  refine Clear.descale (fun i => ?_) hc
  unfold stretchOuter
  split
  · exact one_ne_zero
  exact ne

end StackLike
end

namespace Sway

attribute [local instance] horizontal

public theorem stackHoriz : @StackHoriz horizontal where
  shifts := shifts
  stack_ok _ _ _ _ _ h := (h.level_ok.and h.plane).mono fun both hs => ⟨hs,both⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Sway.stackHoriz

end Sway

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
