module

public import OAI.NumberTheory.Langlands.Row.Fork
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CostRules.Cost
public import OAI.NumberTheory.Langlands.Charts.Volume.Recovery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.HasBridge.Bridge
import OAI.LinearAlgebra.Langlands.BinaryPolar

/-!
# Recovering fork prices by polarization

A harmonic comparison principle in P1 separation. The recovered value on a projected chart will turn
out to be harmonic under binary polarization; it differs from the upper
chart projection price by an approximable defect. This means it is the
maximal harmonic minorant. Use `compare` to get cost-controlled transitions.

Second part: purity mechanism. When geometric realization is split into a
barycenter of two systems, the twist estimate forces identical chart values.
See `HasBridge.identical`. The argument steps between any two charts on a
path; after scaling differences by √n one has approximate common
subgradients at every point, with bounded slope error. Telescope, then let n
grow. Combining these two results will allow purity of the entire generated
system.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Polar

open LinearAlgebra.Langlands

variable {C : Ac} [Tensor C] [Rows C]
variable {H : Charts C} {U V : H.Volume}

structure Candidate (V : H.Volume) (v : ∀ {A}, H A → A.Fork → ℝ) : Prop where
  upper {A} (x : H A) (p : A.Fork) : v x p ≤ V.val x p.proj
  split {A} (x : H A) (p : A.Fork) :
    v (H.mul x x) p.either + v (H.mul x x) p.both =
      2 * (A.dim * v x p + p.L.dim * V.val x (.refl _))

structure Repaired (V : H.Volume) (v : ∀ {A}, H A → A.Fork → ℝ) : Prop
    extends Candidate V v where
  approximate {A} (x : H A) (p : A.Fork) {ε : ℝ} :
    0 < ε → ∃ a : V.Adviser, a.val x p.proj ≤ v x p + ε

def Super (cost : ∀ {A : Row C}, A.Fork → ℝ) : Prop :=
  ∀ {A} (p : Row.Fork A), cost p.either + cost p.both ≤ 2 * (A.dim * cost p)

lemma super_of_rules {w : ∀ {A B : Row C}, A.Proj B → ℝ} (hw : CostRules w)
    {t : ℝ} (ht : 0 ≤ t) : Super (fun p => t * w p.proj) := by
  intro A p
  have z := p.submod_cross (hw.submod _)
  rw [hw.mul, hw.mul, hw.refl] at z
  linarith only [mul_le_mul_of_nonneg_left z ht]

lemma super_zero : Super (C := C) (fun _ => 0) := by intro A p; simp


structure Stable (U V : H.Volume) (c : ∀ {A : Row C}, A.Fork → ℝ)
    (r : ∀ {A}, H A → H A → A.Fork → Prop) : Prop where
  whole {A} {x y : H A} {p} : r x y p → U.val x (.refl _) = V.val y (.refl _)
  price {A} {x y : H A} {p} : r x y p → U.val x p.proj ≤ V.val y p.proj + c p
  either {A} {x y : H A} {p} : r x y p → r (H.mul x x) (H.mul y y) p.either
  both {A} {x y : H A} {p} : r x y p → r (H.mul x x) (H.mul y y) p.both

variable {c : ∀ {A : Row C}, A.Fork → ℝ}
  {r : ∀ {A}, H A → H A → A.Fork → Prop}
  {u v : ∀ {A}, H A → A.Fork → ℝ}

/-- On a polar-stable family of comparison problems, any upper-bounded
harmonic candidate is already dominated by *each* adviser, allowing a
superharmonic cost margin (in total units).

The difference (allowing margin), divided by source dimension, is a binary
polar price. Its only possible defect is due to advisers being below V, hence
controlled by a constant times the smaller side probability. -/
lemma compare_adviser (hu : Candidate U u) (a : V.Adviser) (hc : Super c)
    (hr : Stable U V c r)
    {A} {x y : H A} {p} (h : r x y p) :
    u x p ≤ a.val y p.proj + c p := by
  let g {A} (x y : H A) (p : A.Fork) := a.val y p.proj + c p - u x p
  let P (s t : ℝ) := ∃ (A : Row C) (x y : H A) (p : Row.Fork A), r x y p ∧ s = p.prob ∧ t = g x y p / A.dim
  have hp : BinaryPolar P := by
    constructor
    · rintro _ _ ⟨A, x, y, p, h, rfl, rfl⟩; exact p.prob_pos.le
    · rintro _ _ ⟨A, x, y, p, h, rfl, rfl⟩; exact p.prob_lt_one.le
    rintro _ _ ⟨A, x, y, p, h, rfl, rfl⟩
    refine ⟨_, _, ⟨_, _, _, _, hr.both h, p.prob_both.symm, rfl⟩,
      ⟨_, _, _, _, hr.either h, p.prob_either.symm, rfl⟩, ?_⟩
    rw [← add_div, ← add_div, Row.dim_mul, ← div_div, div_le_div_iff_of_pos_right A.dim_pos,
      div_le_iff₀ A.dim_pos]
    have z := p.submod_cross (a.submod (H.mul y y))
    rw [a.mul_left, a.mul_right, ← hr.whole h] at z
    dsimp only [g]
    linarith only [z, hu.split x p, hc p]
  obtain ⟨k, hk⟩ := a.close
  have bound {s t} (hz : P s t) :
      -t ≤ |k| * s ∧ -t ≤ |k| * (1-s) := by
    obtain ⟨A, x, y, p, h, rfl, rfl⟩ := hz
    have hb : -g x y p ≤ |k| * min p.L.dim p.R.dim := calc
      _ ≤ V.val y p.proj - a.val y p.proj := by
        unfold g
        linarith only [hu.upper x p, hr.price h]
      _ ≤ _ := (hk y p).trans (mul_le_mul_of_nonneg_right (le_abs_self k)
        (le_min p.L.dim_pos.le p.R.dim_pos.le))
    rw [p.one_sub_prob, Row.Fork.prob, ← neg_div]
    constructor
    · rw [← mul_div_assoc, div_le_div_iff_of_pos_right A.dim_pos]
      exact hb.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (abs_nonneg k))
    · rw [← mul_div_assoc, div_le_div_iff_of_pos_right A.dim_pos]
      exact hb.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (abs_nonneg k))
  have z := hp.cost_nonneg (fun h => (bound h).1) (fun h => (bound h).2) ⟨_, _, _, _, h, rfl, rfl⟩
  rw [le_div_iff₀ A.dim_pos, zero_mul] at z
  exact sub_nonneg.mp z

/-- Passing projection-price comparisons to recovered prices. -/
lemma compare (hu : Candidate U u) (hv : Repaired V v) (hc : Super c)
    (hr : Stable U V c r)
    {A} {x y : H A} {p} (h : r x y p) :
    u x p ≤ v y p + c p := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a, ha⟩ := hv.approximate y p hε
  linarith only [ha, compare_adviser hu a hc hr h]

/-- A repaired price is the maximal candidate. -/
lemma maximal (hv : Repaired V v) (hu : Candidate V u)
    {A} (x : H A) (p : A.Fork) :
    u x p ≤ v x p := by
  have hr : Stable V V (fun _ => 0) (fun x y _ => x = y) := by
    constructor <;> rintro A x y p rfl <;> simp
  simpa using compare hu hv super_zero hr (x := x) (p := p) rfl

end Polar

namespace HasBridge

open Filter Topology

/-- Error term of the form Δx·Δp may be eliminated by bisection. -/
private lemma bisect {d p : ℝ → ℝ} {c : ℝ}
    (h : ∀ q r, d q - d r ≤ (r - q) * (p q - p r) + c * |r - q|) (q r : ℝ) :
    d q - d r ≤ c * |r - q| := by
  have bound (k : ℕ) (q r : ℝ) :
      d q - d r ≤ (2⁻¹)^k * ((r - q) * (p q - p r)) + c * |r - q| := by
    induction k generalizing q r with
    | zero => simpa using h q r
    | succ k ih =>
      let s := (q+r)/2
      have h1 := ih q s
      have h2 := ih s r
      rw [show s-q = (r-q)/2 by unfold s; ring, abs_div, abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)] at h1
      rw [show r-s = (r-q)/2 by unfold s; ring, abs_div, abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)] at h2
      rw [pow_succ]
      linarith only [h1, h2]
  have ht : Tendsto (fun k : ℕ => (2⁻¹ : ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [zero_mul, zero_add] using
    ge_of_tendsto' ((ht.mul_const ((r-q)*(p q-p r))).add_const (c*|r-q|)) (fun k => bound k q r)


private lemma increments {f g : ℝ → ℝ} {a b : ℝ}
    (h : ∀ (k : ℕ) (q : ℝ), ∃ p, ∀ r : ℝ,
      Real.sqrt (2^k) * (f q - f r) ≤ (r-q)*p + a*|r-q| ∧
      Real.sqrt (2^k) * (g q - g r) ≤ (r-q)*p + b*|r-q|) (q r : ℝ) :
    f q - g q = f r - g r := by
  suffices ∀ q r, f q - g q ≤ f r - g r from le_antisymm (this q r) (this r q)
  intro q r
  by_contra! hh
  have ht : Tendsto (fun k : ℕ => Real.sqrt (2^k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨k, hk⟩ := ((ht.atTop_mul_const (sub_pos.mpr hh)).eventually
    (eventually_gt_atTop ((a+b)*|r-q|))).exists
  choose p hp using h k
  have h0 := bisect (d := fun x => Real.sqrt (2^k) * (f x - g x)) (p := p) (c := a+b)
    (by
      intro u v
      have hg := (hp v u).2
      rw [abs_sub_comm] at hg
      linarith only [(hp u v).1, hg]) q r
  linarith only [hk, h0]


open scoped Ac
variable {C : Ac} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}

/-- Monotone product-additive valuation on whole charts. -/
structure Plain (V : H.Volume) (f : ∀ {A}, H A → ℝ) : Prop where
  origin (A) : f (H.origin A) = 0
  shift {A} (x : H A) (t : ℝ) : f (H.shift x t) = f x + t
  square {A} (x : H A) : f (H.mul x x) = f x + f x
  mono {A} {x y : H A} : V.W x (aid _) y → f x ≤ f y

variable {f g : ∀ {A}, H A → ℝ}

lemma Plain.sq (hf : Plain V f) {A} (x : H A) (k : ℕ) :
    f (H.sq x k) = 2^k * f x := by
  induction k with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ k ih =>
    change f (H.mul (H.sq x k) (H.sq x k)) = _
    rw [hf.square, ih, pow_succ]
    ring

lemma Plain.endpt (hf : Plain V f) {A} {x y : H A} {s}
    (h : V.W.Iso x (.refl _) (H.shift y s)) :
    f x = f y + s :=
  (le_antisymm (hf.mono h.1) (hf.mono h.2)).trans (hf.shift y s)

/-- Rescaling an increment bound. -/
private lemma peel {n α y z w d t p : ℝ} (hn : 0 < n) (ha : 0 < α)
    (h1 : α * (n*y - w) ≤ d * Real.sqrt n)
    (h2 : w ≤ n*z + t*(n*p)) :
    Real.sqrt n * (y-z) ≤ t * (Real.sqrt n * p) + α⁻¹ * d := by
  have h3 : n*y - w ≤ α⁻¹ * d * Real.sqrt n := by
    apply le_of_mul_le_mul_left _ ha
    simpa only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] using h1
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos hn)
  rw [← mul_assoc, Real.mul_self_sqrt hn.le, mul_add, mul_left_comm _ t, ← mul_assoc _ _ p,
    Real.mul_self_sqrt hn.le]
  linarith only [h2, h3]

/-- Two constituents of a convex split have identical chart prices. -/
lemma identical (hb : HasBridge V) (hf : Plain V f) (hg : Plain V g)
    {α β : ℝ} (ha : 0 < α) (hc : 0 < β)
    (e : ∀ {A} (x : H A), V.v x (.refl _) = α*f x + β*g x)
    {A} (x : H A) :
    f x = g x := by
  obtain ⟨z, u, v, ⟨s, hu⟩, ⟨t, hv⟩, hz⟩ := hb x (H.origin A)
  suffices h : f (z u) - g (z u) = f (z v) - g (z v) by
    rw [hf.endpt hu, hg.endpt hu, hf.endpt hv, hg.endpt hv, hf.origin, hg.origin] at h
    linarith only [h]
  apply increments (a := α⁻¹) (b := β⁻¹) (f := fun q => f (z q)) (g := fun q => g (z q))
  intro k q
  obtain ⟨p, -, h⟩ := hz q k
  refine ⟨Real.sqrt (2^k)*p, ?_⟩
  intro r
  obtain ⟨w, hprice, hbelow⟩ := h 0 |r-q| (abs_nonneg _)
  rw [e, e] at hprice
  have hq := hbelow q 0 (fun i => by
    rw [zero_mul, sub_self, zero_mul, add_zero]
    exact sub_nonpos.mpr (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hr := hbelow r ((r-q)*(2^k*p)) (fun i => by
    rw [← abs_mul]
    linarith only [le_abs_self ((r-q)*(i-2^k*p))])
  have hfq := hf.mono hq
  have hgq := hg.mono hq
  rw [hf.shift, hf.sq, add_zero] at hfq
  rw [hg.shift, hg.sq, add_zero] at hgq
  constructor
  · have hfr := hf.mono hr
    rw [hf.shift, hf.sq] at hfr
    refine peel (by positivity) ha ?_ hfr
    linarith only [hprice, mul_le_mul_of_nonneg_left hgq hc.le]
  · have hgr := hg.mono hr
    rw [hg.shift, hg.sq] at hgr
    refine peel (by positivity) hc ?_ hgr
    linarith only [hprice, mul_le_mul_of_nonneg_left hfq ha.le]

end HasBridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
