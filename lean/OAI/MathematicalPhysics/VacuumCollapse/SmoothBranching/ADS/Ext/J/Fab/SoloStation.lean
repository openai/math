module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMAInstruments
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJFabShop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FabSoloRestore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Solo moment grid

Polynomial interpolation using a curve instead of the tensor
grid in jbelt. Normalize the three variables (level, charge,
position); use points whose shadows are
`(u, u^m, u^(m^2))` with distinct `u`. Then the evaluation
matrix on the monomials with powers less than `m` has a
Vandermonde shadow, using base-m encoding of the powers.
This suffices also for polynomials in `Reed.args`, by clearing
negative powers of charge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped DPrice

section
namespace Solo
open ZoomCalc
open scoped Matrix

namespace Moment

/-- Use encoding i = a + m (b + m c). -/
abbrev Grid (m : ℕ) := Fin (m * (m * m))

variable {m : ℕ}

def a (i : Grid m) := i.val % m
def b (i : Grid m) := i.val / m % m
def c (i : Grid m) := i.val / m / m

theorem digit_lt (i : Grid m) : a i < m ∧ b i < m ∧ c i < m := by
  have hm : 0 < m := by
    cases m
    · exact Fin.elim0 i
    · exact Nat.succ_pos _
  exact ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, by
    rw [c, Nat.div_lt_iff_lt_mul hm, Nat.div_lt_iff_lt_mul hm, Nat.mul_comm (_ * _)]
    exact i.isLt⟩

theorem digits (i : Grid m) : a i + m * (b i + m * c i) = i.val := by
  rw [a, b, c, Nat.mod_add_div, Nat.mod_add_div]

theorem exists_digit (x y z : ℕ) (hx : x < m) (hy : y < m) (hz : z < m) :
    ∃ i : Grid m, a i = x ∧ b i = y ∧ c i = z := by
  have hm := Nat.zero_lt_of_lt hx
  have e := Nat.add_mul_div_left x (y + m * z) hm
  rw [Nat.div_eq_of_lt hx, zero_add] at e
  have e' := Nat.add_mul_div_left y z hm
  rw [Nat.div_eq_of_lt hy, zero_add] at e'
  have lt : x + m * (y + m * z) < m * (m * m) := by
    rwa [mul_comm m (m * m), ← Nat.div_lt_iff_lt_mul hm, e, ← Nat.div_lt_iff_lt_mul hm, e']
  refine ⟨⟨_, lt⟩, ?_⟩
  simp only [a, b, c, e, e', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    and_self]

variable [Zoom]

/-- Monomials on normalized arguments. Scaling factors
`L` (level) and `B` (position). -/
def moment (L B : K) (i : Grid m) (r : Reed) : K :=
  (L * r.level) ^ a i * r.q ^ b i * (B * r.B) ^ c i

def table (L B : K) (r : Grid m → Reed) : Matrix (Grid m) (Grid m) K :=
  Matrix.of fun i j => moment L B j (r i)

structure GridOK (L B : K) (r : Grid m → Reed) : Prop where
  level_scale : L ≠ 0
  scale : B ≠ 0
  shadow : ∃ u : Grid m → ℝ, Function.Injective u ∧ ∀ i,
    Shadows (L * (r i).level) (u i) ∧
    Shadows (r i).q (u i ^ m) ∧
    Shadows (B * (r i).B) (u i ^ (m * m))
  q_ne (i) : (r i).q ≠ 0

namespace GridOK

private theorem shadow_det {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι K} {N : Matrix ι ι ℝ} (h : ∀ i j, Shadows (M i j) (N i j)) :
    Shadows M.det N.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  refine Shadows.sum (fun σ _ => (Shadows.intCast _).mul ?_)
  suffices ∀ s : Finset ι, Shadows (∏ i ∈ s, M (σ i) i) (∏ i ∈ s, N (σ i) i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact .one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h _ _).mul ih

theorem matrix {L B : K} {r : Grid m → Reed} (h : GridOK L B r) :
    (table L B r).det ≠ 0 ∧ Price 0 (table L B r)⁻¹ := by
  obtain ⟨u, inj, sh⟩ := h.shadow
  have shM (i j) : Shadows (table L B r i j) (Matrix.vandermonde u i j) := by
    obtain ⟨f, g, w⟩ := sh i
    rw [Matrix.vandermonde_apply, ← digits j, Nat.mul_add, ← Nat.mul_assoc, pow_add, pow_add,
      pow_mul, pow_mul, ← mul_assoc]
    exact ((f.pow _).mul (g.pow _)).mul (w.pow _)
  have d := (shadow_det shM).exactPrice (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  have p : Price 0 (table L B r) := fun i j => (shM i j).price
  exact ⟨d.ne_zero, by simpa using p.matrix_invZ d.low⟩

theorem q_price {L B : K} {r : Grid m → Reed} (h : GridOK L B r) (i) :
    Price 0 (r i).q := by
  obtain ⟨_, -, w⟩ := h.shadow
  exact (w i).2.1.price

end GridOK

def solve (L B : K) (r : Grid m → Reed) (z : Reed) : Grid m → K :=
  (fun j => moment L B j z) ᵥ* (table L B r)⁻¹

/-- Interpolation weights with negative powers allowed through q⁻ᵈ. -/
def coeff (d : ℕ) (L B : K) (r : Grid m → Reed) (z : Reed) (i : Grid m) : K :=
  solve L B r z i * (r i).q ^ d / z.q ^ d

variable {L B : K} {r : Grid m → Reed}

theorem GridOK.solve_works (h : GridOK L B r) (z : Reed) (j : Grid m) :
    ∑ i, solve L B r z i * moment L B j (r i) = moment L B j z := by
  change ((solve L B r z) ᵥ* (table L B r)) j = _
  rw [solve, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.matrix.1),
    Matrix.vecMul_one]

private theorem mono_eval (L B : K) (d : ℕ) (e : Fin 4 → ℕ) (he : e 1 ≤ d)
    (j : Grid m) (ha : a j = e 3) (hb : b j = e 0 + (d - e 1)) (hc : c j = e 2)
    (z : Reed) (hz : z.q ≠ 0) :
    (∏ k, z.args k ^ e k) * z.q ^ d * (L ^ a j * B ^ c j) = moment L B j z := by
  rw [moment, ha, hb, hc, Fin.prod_univ_four, pow_add, pow_sub₀ z.q hz he]
  change z.q ^ e 0 * z.q⁻¹ ^ e 1 * z.B ^ e 2 * z.level ^ e 3 * _ * _ = _
  rw [inv_pow, mul_pow, mul_pow]
  ring

theorem GridOK.monomial (h : GridOK L B r) (d : ℕ) (hm : 2 * d < m)
    (e : Fin 4 → ℕ) (he : ∀ k, e k ≤ d) {z : Reed} (hz : z.q ≠ 0) :
    ∑ i, coeff d L B r z i * (∏ k, (r i).args k ^ e k) = ∏ k, z.args k ^ e k := by
  obtain ⟨j, ha, hb, hc⟩ := exists_digit (m := m) (e 3) (e 0 + (d - e 1)) (e 2)
    (by have := he 3; omega) (by have := he 0; omega) (by have := he 2; omega)
  have me := mono_eval L B d e (he 1) j ha hb hc
  apply mul_right_cancel₀ (pow_ne_zero d hz)
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (a j) h.level_scale)
    (pow_ne_zero (c j) h.scale))
  rw [me _ hz, ← h.solve_works, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← me _ (h.q_ne i), coeff, mul_right_comm (_ / _), div_mul_cancel₀ _ (pow_ne_zero d hz)]
  ring

theorem GridOK.eval (h : GridOK L B r) (d : ℕ) (hm : 2 * d < m)
    (P : MvPolynomial (Fin 4) KC) (deg : P.totalDegree ≤ d) {z : Reed} (hz : z.q ≠ 0) :
    ∑ i, (coeff d L B r z i : KC) * P.eval (fun k => ((r i).args k : KC)) =
    P.eval (fun k => (z.args k : KC)) := by
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have et := (MvPolynomial.le_totalDegree he).trans deg
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at et
  have bd : ∀ k, e k ≤ d := fun k =>
    (Finset.single_le_sum (f := ⇑e) (fun i _ => Nat.zero_le _) (Finset.mem_univ k)).trans et
  have := congrArg KC.ofK (h.monomial d hm e bd hz)
  simp only [KC.ofK_sum, KC.ofK_mul, Fin.prod_univ_four, KC.ofK_pow] at this
  rw [Fin.prod_univ_four, ← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_four, mul_left_comm]

theorem lifts_coeff (d : ℕ) (L B : K) (r : Grid m → Reed) (i : Grid m) :
    LiftsOn (fun z => coeff d L B r z i) {z | z.q ≠ 0} := by
  have f : LiftsOn (fun z => solve L B r z i) {z | z.q ≠ 0} := by
    unfold solve Matrix.vecMul dotProduct moment
    exact .sum fun _ _ => .mul (.mul
      (.mul (.pow (.mul (.const _) (.snd (.snd .id))) _)
        (.pow (.snd (.fst .id)) _))
      (.pow (.mul (.const _) (.fst (.fst .id))) _)) (.const _)
  unfold coeff
  exact .div (.mul f (.const _)) (.pow (.snd (.fst .id)) _) fun _ hn => pow_ne_zero _ hn

theorem GridOK.coeff_price (h : GridOK L B r) (d : ℕ) {z : Reed}
    {p : ℝ} (hp : p ≤ 0) (hl : Price p (L * z.level)) (hq : Price p z.q)
    (hb : Price p (B * z.B)) (hz : Low 0 z.q) (i : Grid m) :
    Price (3 * m * p) (coeff d L B r z i) := by
  have moment_price : Price (3 * m * p) (fun j : Grid m => moment L B j z) := by
    intro j
    obtain ⟨x, y, w⟩ := digit_lt j
    refine (((hl.pow _).mul (hq.pow _)).mul (hb.pow _)).mono ?_
    rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonpos_right _ hp
    exact_mod_cast (show a j + b j + c j ≤ 3 * m by omega)
  have solve_price := (moment_price.vecMulZ h.matrix.2) i
  simpa only [coeff, solve, mul_zero, add_zero, sub_zero] using
    (solve_price.mul ((h.q_price i).pow d)).div (hz.pow d)

end Moment

/-! ## From proper grids to a restoration formula -/

open Solo.Moment

variable [Zoom] [Request] [Design] [Forecast]

abbrev degree (s : Stage) := s.m.v 230.08

abbrev base (s : Stage) := 2 * degree s + 2

abbrev Row (s : Stage) := Grid (base s)

def spin (t : Bool) : K := if t then 1 else -1

variable {s : Stage}

omit [Request] [Design] [Forecast] in
theorem spin_valid (t : Bool) : spin t = 1 ∨ spin t = -1 := by
  cases t
  · exact .inr rfl
  · exact .inl rfl

/-- A proper grid for each spin, labeling samples. -/
structure Charts (s : Stage) where
  L : K
  B : K
  sample : Bool → Row s → Reed
  zero : Price 0 L
  size : Price s.belt B
  grid (t) : GridOK L B (sample t)
  direction (t i) : (sample t i).spin = spin t

namespace Charts

variable (g : Charts s)

def coord (z : Reed) (t : Bool) (i : Row s) :=
  coeff (degree s) g.L g.B (g.sample t) z i

theorem coord_price {z : Reed} (hz : s.OnBelt z) (t : Bool) (i : Row s) :
    Price (-s.ny (s.v 230.1)) (g.coord z t i) := by
  refine ((g.grid t).coeff_price (degree s) (p := -(2 * s.bandN))
    ?_ ?_ ?_ ?_ hz.low i).mono ?_
  · eprice [s.weight_pos]
  · exact (g.zero.mul hz.level).mono (by eprice [s.weight_pos])
  · exact hz.charge.mono (by eprice [s.weight_pos])
  · exact (g.size.mul hz.position).mono (by eprice [s.weight_pos])
  · unfold base degree
    push_cast
    eprice [s.weight_pos]

variable {X : Type} (place : Bool → Row s → X)

open scoped Classical

def delta (t : Bool) (z : Reed) (x : X) : K :=
  ∑ i, if x = place t i then g.coord z t i else 0

def fill (z : Reed) (x : X) : K :=
  (1 - z.spin) * (2 : K)⁻¹ * g.delta place false z x +
  (1 + z.spin) * (2 : K)⁻¹ * g.delta place true z x

theorem lifts {R : Type} [Reps X R] [DiscreteZ X] :
    LiftsOn (Function.uncurry (g.fill place)) {z | s.OnBelt z.1} := by
  let S : Set (Reed × X) := {z | s.OnBelt z.1}
  have sp : LiftsOn (fun z => z.1.spin) S := .fst (.snd (.fst .id))
  have d (t : Bool) : LiftsOn (fun z => g.delta place t z.1 z.2) S :=
    .sum fun i _ =>
      (.if_then_else (.eq (.snd .id) (.const _))
        ((lifts_coeff (degree s) _ _ _ i).comp (.fst .id) fun _ hz => hz.low.ne_zero)
        (.const 0))
  exact .add (.mul (.mul (.sub (.const _) sp) (.const _)) (d false))
    (.mul (.mul (.add (.const _) sp) (.const _)) (d true))

theorem select {z : Reed} (t : Bool) (h : z.spin = spin t) (x : X) :
    g.fill place z x = g.delta place t z x := by
  rw [fill, h]
  cases t <;> simp [spin] <;> field_simp <;> ring

private theorem exists_spin {z : Reed} (h : s.OnBelt z) : ∃ t, z.spin = spin t :=
  h.spin.elim (fun e => ⟨true, e⟩) (fun e => ⟨false, e⟩)

theorem fill_price {z : Reed} (h : s.OnBelt z) (x : X) :
    Price (-s.ny (s.v 230.1)) (g.fill place z x) := by
  obtain ⟨t, ht⟩ := exists_spin h
  rw [g.select place t ht, delta]
  refine Price.sum fun i _ => ?_
  split
  · exact g.coord_price h _ _
  · exact .zero

theorem fill_at (t : Bool) (hi : Function.Injective (place t)) {z : Reed} (h : z.spin = spin t)
    (i : Row s) : g.fill place z (place t i) = g.coord z t i := by
  rw [g.select place t h, delta]
  simp only [hi.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem fill_support (t : Bool) {z : Reed} (h : z.spin = spin t) {x : X}
    (hx : g.fill place z x ≠ 0) : x ∈ Set.range (place t) := by
  by_contra hn
  refine hx ?_
  rw [g.select place t h, delta]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hn ⟨i, e.symm⟩

variable (b : Book) (crew : Team)

/-- Integral form. We only need counting on functions
with ordinary finite support. -/
def Counts : Prop :=
  ∀ (f : b.Wave → KC) (w : Finset b.Wave), (∀ x ∉ w, f x = 0) →
    (∫ᶻ x, f x ∂tabZ b.Wave) = ∑ x ∈ w, f x

theorem restores (e : Bool → Row s → b.Wave) (count : Counts b)
    (inj : ∀ t, Function.Injective (e t)) (team : ∀ t i, b.team (e t i) = crew)
    (sample : ∀ t i, b.reed s (e t i) = g.sample t i) :
    b.Restores s crew (g.fill e) where
  lifts := g.lifts e
  price _ x h := g.fill_price e h x
  support z x h hx := by
    obtain ⟨t, ht⟩ := exists_spin h
    obtain ⟨i, rfl⟩ := g.fill_support e t ht hx
    exact ⟨team _ _, by rw [sample, g.direction, ht]⟩
  reproduce P z deg h := by
    obtain ⟨t, ht⟩ := exists_spin h
    symm
    rw [count _ (Finset.univ.image (e t))]
    · rw [Finset.sum_image (inj t).injOn]
      simp only [g.fill_at e t (inj t) ht, sample]
      exact (g.grid t).eval (degree s) (by unfold base; omega) P deg h.low.ne_zero
    · intro x hx
      have : g.fill e z x = 0 := by
        by_contra hn
        obtain ⟨i, rfl⟩ := g.fill_support e t ht hn
        exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rw [this, KC.ofK_zero, zero_mul]

end Charts

/-! ## Placing the nodes -/

abbrev Seat (s : Stage) := Bool × Row s

/-- Consecutive levels starting at a sufficiently large integer.
Use different levels for the two spins, so their position
coordinates will also be distinct. -/
structure Curve (s : Stage) where
  center : ℝ
  start : ℕ

namespace Curve

variable (p : Curve s)

abbrev spread (s : Stage) := base s * base s - base s

def index (i : Seat s) := (Fintype.equivFin (Seat s) i).val

def level (i : Seat s) := p.start + index i

def u (i : Seat s) : ℝ := p.level i / (p.start : ℝ)

def q (i : Seat s) := p.u i ^ base s

def pos (i : Seat s) := p.center * p.u i ^ spread s

structure Good : Prop where
  ne : p.center ≠ 0
  start : 0 < p.start
  location (i : Seat s) : |p.pos i - p.center| < 0.01

open Filter Topology

theorem exists_curve (s : Stage) (c : ℝ) (hc : c ≠ 0) :
    ∃ p : Curve s, p.center = c ∧ p.Good := by
  let f (n : ℕ) : Curve s := ⟨c, n⟩
  have lim (i : Seat s) : Tendsto (fun n => (f n).u i) atTop (𝓝 1) := by
    rw [← add_zero (1 : ℝ)]
    refine (tendsto_const_nhds.add
      (tendsto_natCast_atTop_atTop.const_div_atTop (index i : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [u, f, level, add_div, hn.ne']

  have loc (i : Seat s) : ∀ᶠ n in atTop, |(f n).pos i - c| < 0.01 := by
    have lt := (((lim i).pow (spread s)).const_mul c).sub_const c
    rw [one_pow, mul_one, sub_self] at lt
    have la := lt.abs
    rw [abs_zero] at la
    exact la.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.01))
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr loc)).exists
  exact ⟨f n, rfl, hc, hn, h⟩

private theorem growth (s : Stage) : base s < base s * base s := by
  have : 1 < base s := by unfold base; omega
  nlinarith

theorem position_charge (i : Seat s) :
    p.pos i * p.q i = p.center * p.u i ^ (base s * base s) := by
  rw [pos, q, mul_assoc, ← pow_add, spread, Nat.sub_add_cancel (growth s).le]

namespace Good

variable {p} (h : p.Good)
include h

theorem pos_u (i : Seat s) : 0 < p.u i := by
  have := h.start
  unfold u level
  positivity

theorem pos_q (i : Seat s) : 0 < p.q i := pow_pos (h.pos_u i) _

theorem inj_u : Function.Injective p.u := by
  intro i j eq
  rw [u, u, div_left_inj' (by exact_mod_cast h.start.ne'), Nat.cast_inj, level, level,
    add_right_inj] at eq
  exact (Fintype.equivFin _).injective (Fin.ext eq)

theorem inj_pos : Function.Injective p.pos :=
  fun _ _ e => h.inj_u <|
    (pow_left_strictMonoOn₀ (Nat.sub_pos_of_lt (growth s)).ne').injOn
      (h.pos_u _).le (h.pos_u _).le (mul_left_cancel₀ h.ne e)

end Good

def L : K := (p.start : K)⁻¹

def B : K := (K.real p.center)⁻¹ * mon s.belt

/-- Condition on the final carrier data near a node. -/
structure Tracks (i : Seat s) (z : Reed) : Prop where
  level : z.level = p.level i
  q : Shadows z.q (p.q i)
  pos : Shadows (mon s.belt * z.B) (p.pos i * p.q i)
  spin : z.spin = Solo.spin i.1

namespace Good

variable {p} (h : p.Good)
include h

theorem scale_L : ExactPrice 0 p.L := by
  have h' : ExactPrice 0 (p.start : K) := by
    simpa using ExactPrice.real (by exact_mod_cast h.start.ne' : (p.start : ℝ) ≠ 0)
  simpa only [L, neg_zero] using h'.inv

theorem scale_B : ExactPrice s.belt p.B := by
  simpa only [B, neg_zero, zero_add] using ((ExactPrice.real h.ne).inv.mul (ExactPrice.mon s.belt))

theorem grid {sample : Seat s → Reed} (tr : ∀ i, p.Tracks i (sample i)) (t : Bool) :
    GridOK p.L p.B (fun i => sample (t, i)) where
  level_scale := h.scale_L.ne_zero
  scale := h.scale_B.ne_zero
  q_ne i := (tr _).q.ne_zero (h.pos_q _).ne'
  shadow := by
    refine ⟨fun i => p.u (t, i), fun i j e => (Prod.mk.inj (h.inj_u e)).2,
      fun i => ⟨?_, (tr (t, i)).q, ?_⟩⟩
    · rw [(tr (t, i)).level, L, mul_comm, ← div_eq_mul_inv]
      exact Shadows.div (.natCast _) (.natCast _) (by exact_mod_cast h.start.ne')
    · rw [B, mul_assoc]
      have := ((Shadows.real p.center).inv h.ne).mul (tr (t, i)).pos
      rwa [position_charge, inv_mul_cancel_left₀ h.ne] at this

def charts {sample : Seat s → Reed} (tr : ∀ i, p.Tracks i (sample i)) : Charts s where
  L := p.L
  B := p.B
  sample t i := sample (t, i)
  zero := h.scale_L.price
  size := h.scale_B.price
  grid := h.grid tr
  direction _ _ := (tr _).spin

theorem restores (b : Book) (crew : Team)
    (e : Seat s → b.Wave) (count : Charts.Counts b) (inj : Function.Injective e)
    (team : ∀ i, b.team (e i) = crew) (tr : ∀ i, p.Tracks i (b.reed s (e i))) :
    ∃ F, b.Restores s crew F :=
  ⟨_, (h.charts (sample := fun i => b.reed s (e i)) tr).restores b crew
    (fun t i => e (t, i)) count (fun _ _ _ eq => (Prod.mk.inj (inj eq)).2)
    (fun _ _ => team _) (fun _ _ => rfl)⟩

end Good

/-! ## Seed pitches -/

def Y (i : Seat s) := mon (-s.belt) * K.real (p.pos i)
def Q (i : Seat s) := K.real (p.q i)

theorem pos_Y (i : Seat s) : mon s.belt * p.Y i = K.real (p.pos i) := by
  rw [Y, ← mul_assoc, ← mon_add, add_neg_cancel, mon_zero, one_mul]

theorem tracks {i : Seat s} {z : Reed}
    (hl : z.level = p.level i) (hs : z.spin = spin i.1)
    (hq : High 0 (z.q - p.Q i))
    (hb : Price 0 (z.B - p.Y i * p.Q i)) :
    p.Tracks i z where
  level := hl
  q := by
    unfold Q at hq
    simpa only [zero_add, sub_add_cancel] using hq.shadows.add (Shadows.real (p.q i))
  pos := by
    have hi : High 0 (mon s.belt * (z.B - p.Y i * p.Q i)) := by
      dprice s.weight_pos [hb]
    rw [mul_sub, ← mul_assoc, p.pos_Y, Q, ← map_mul] at hi
    simpa only [zero_add, sub_add_cancel] using hi.shadows.add (Shadows.real (p.pos i * p.q i))
  spin := hs

theorem price_Y (i : Seat s) : Price (-s.belt) (p.Y i) := by
  rw [Y]
  simpa only [add_zero] using (Price.mon (-s.belt)).mul (Price.real (p.pos i))

namespace Good

variable {p} (h : p.Good)
include h

theorem pos_Q (i : Seat s) : 0 < p.Q i :=
  (Shadows.real _).pos (h.pos_q i)

theorem exact_Q (i : Seat s) : ExactPrice 0 (p.Q i) :=
  .real (h.pos_q i).ne'

theorem location_near (i : Seat s) (y : K) (hy : Price 0 (y - p.Y i)) :
    |mon s.belt * y - K.real p.center| < 0.01 := by
  have hi : High 0 (mon s.belt * (y - p.Y i)) := by dprice s.weight_pos [hy]
  rw [mul_sub, pos_Y] at hi
  have e := hi.shadows.add (Shadows.real (p.pos i))
  rw [zero_add, sub_add_cancel] at e
  have := (e.sub (Shadows.real p.center)).abs.lt (Shadows.real _) (h.location i)
  norm_num at this ⊢
  simpa only [map_ofNat, one_div] using this

theorem spaced {i j : Seat s} (hne : i ≠ j) :
    ExactPrice (-s.belt) (p.Y i - p.Y j) := by
  rw [Y, Y, ← mul_sub, ← map_sub]
  simpa only [add_zero] using
    (ExactPrice.mon (-s.belt)).mul (ExactPrice.real (sub_ne_zero.mpr (h.inj_pos.ne hne)))

theorem identify {i j : Seat s} {y y' : K} (hy : Price 0 (y - p.Y i))
    (hy' : Price 0 (y' - p.Y j)) (d : Price (-s.ny 10) (y - y')) : i = j := by
  by_contra hne
  have hi : High (-s.belt) (p.Y i - p.Y j) := by
    dprice s.weight_pos [hy, hy', d,
      show p.Y i - p.Y j = (y - y') - (y - p.Y i) + (y' - p.Y j) by ring]
  exact (h.spaced hne).low hi

end Good
end Curve

end Solo
end

/-!
# Solo stations

We choose either Solo family independently. The data consists
of a moment curve (discretized into separated locations). At
each point we put a bonded pair. There are no locks or probes.
We give the geography of this seed.

First are some shared lemmas for bonded pairs at equal levels.
-/

open ZoomCalc Det Plane

variable [Zoom]

/-! ## Splitting a pair of pitches -/

/-- Bond formed by two positive-charge carriers at equal spin
and level, second of higher charge. -/
structure Couple where
  q : K
  r : K
  y : K
  z : K
  σ : K
  level : K

namespace Couple

def x (p : Couple) : Coord := (p.y * p.q, p.q)
def x' (p : Couple) : Coord := (p.z * p.r, p.r)

def chord (p : Couple) : Bond :=
  ((p.x, p.σ, p.level), (p.x', p.σ, p.level))

variable [Request] [Design] [Forecast]

abbrev fee (s : Stage) := s.fy s.e

/-- Variance increment needed for the pole target. -/
def radius (s : Stage) (η : ℝ) := (mon η - s.κ) / s.c

variable {s : Stage}

theorem positive (h : Bounds s.toPlane) {η : ℝ} (hη : 0 < η) :
    0 < radius s η := by
  have a := ((Price.mon η).high hη).abs_lt h.κ.exactPrice.low
  rw [abs_of_pos (mon_pos _), abs_of_pos h.κ_pos] at a
  exact div_pos_of_neg_of_neg (sub_neg.mpr a) h.c_neg

theorem radius_app (h : Bounds s.toPlane) {η : ℝ} (hη : 0 < η) :
    Appreciable (radius s η) := by
  obtain ⟨r, hr, hr'⟩ := h.κ
  obtain ⟨w, hw, hw'⟩ := h.c
  refine ⟨_, (((Price.mon η).high hη).shadows.sub hr).div hw hw', ?_⟩
  rw [zero_sub]
  exact div_ne_zero (neg_ne_zero.mpr hr') hw'

theorem radius_eq (h : Bounds s.toPlane) (η : ℝ) :
    s.κ + s.c * radius s η = mon η := by
  rw [radius, mul_div_cancel₀ _ h.c.ne, add_sub_cancel]

/-- Required squared pitch opening. -/
def width (s : Stage) (q r : K) := radius s (fee s) * (r - q) / (q * r)

/-- Make the mate pitch above the first. -/
def above (s : Stage) (y q r : K) := y + (width s q r).sqrt

theorem above_eq (h : Bounds s.toPlane) (y : K) {q r : K} (hq : 0 < q) (hr : q < r) :
    (above s y q r - y) ^ 2 = width s q r := by
  have pos := positive h (show 0 < fee s by eprice [s.weight_pos])
  rw [above, add_sub_cancel_left, K.sq_sqrt]
  exact (div_pos (mul_pos pos (sub_pos.mpr hr)) (mul_pos hq (hq.trans hr))).le

structure Good (p : Couple) (s : Stage) (t : ℝ) : Prop where
  bounds : Bounds s.toPlane
  pos : 0 < p.q
  lt : p.q < p.r
  ratio : (p.r - p.q) / p.q < K.real t
  charge : Limited (p.q / s.n)
  step : Appreciable (p.r - p.q)
  spin : p.σ = 1 ∨ p.σ = -1
  int : IntK p.level
  nonneg : 0 ≤ p.level
  height : Limited (p.level / p.q)
  pitch : Price (-s.belt) p.y
  width : (p.z - p.y) ^ 2 = Couple.width s p.q p.r

namespace Good

variable {p : Couple} {t : ℝ} (h : p.Good s t)
include h

theorem pos' : 0 < p.r := h.pos.trans h.lt

theorem pitch_x : p.x.pitch = p.y := mul_div_cancel_right₀ _ h.pos.ne'
theorem pitch_x' : p.x'.pitch = p.z := mul_div_cancel_right₀ _ h.pos'.ne'

theorem height' : Limited (p.level / p.r) :=
  h.height.of_le (div_nonneg h.nonneg h.pos'.le)
    (div_le_div_of_nonneg_left h.nonneg h.pos h.lt.le)

private theorem slope_eq :
    p.q * p.r / (p.r - p.q) * (p.z - p.y) ^ 2 = radius s (fee s) := by
  rw [h.width, Couple.width]
  have := h.pos.ne'
  have := h.pos'.ne'
  have := (sub_pos.mpr h.lt).ne'
  field_simp

theorem setpoint : s.κ + s.c * (p.x.offset p.x') = mon (fee s) := by
  rw [Coord.offset_eq h.pos.ne' h.pos'.ne' (sub_pos.mpr h.lt).ne', h.pitch_x, h.pitch_x']
  change s.κ + s.c * (p.q * p.r / (p.r - p.q) * _) = _
  rw [h.slope_eq, radius_eq h.bounds]

theorem gap : p.chord.Gap s = mon (fee s) := by
  change s.κ + s.c * p.q * p.r / (p.r - p.q) * (p.x'.pitch - p.x.pitch) ^ 2 = _
  rw [h.pitch_x, h.pitch_x', mul_assoc, mul_div_assoc, mul_assoc, h.slope_eq,
      radius_eq h.bounds]

theorem valid : p.chord.Valid s t (fee s) where
  fst := ⟨h.spin, h.int, h.nonneg⟩
  snd := ⟨h.spin, h.int, h.nonneg⟩
  pos := h.pos
  lt := h.lt
  ratio := h.ratio
  charge := h.charge
  low := h.step.inv.limited
  spin := rfl
  le_level := le_rfl
  level := h.height'
  central := Or.inl ⟨rfl, by
    rw [mul_div_right_comm]
    exact h.height'.mul h.step.limited⟩
  gap := by rw [h.gap]; exact .mon _

theorem inv : Limited p.q⁻¹ := by
  have m := (Limited.real t).of_le
    (div_pos (sub_pos.mpr h.lt) h.pos).le h.ratio.le
  simpa only [← mul_div_assoc, inv_mul_cancel₀ h.step.ne, one_div] using
    h.step.inv.limited.mul m

theorem low : Low 0 p.q := by
  dprice s.weight_pos [h.pos.ne', h.inv.price]

theorem low' : Low 0 p.r :=
  h.low.of_abs_le (by rw [abs_of_pos h.pos, abs_of_pos h.pos']; exact h.lt.le)

theorem unit : Limited ((p.z - p.y) * p.q) := by
  have a := (radius_app h.bounds (show 0 < fee s by eprice [s.weight_pos])).limited
  have w : Limited (p.q / p.r) :=
    Limited.one.of_le (div_pos h.pos h.pos').le ((div_le_one h.pos').mpr h.lt.le)
  have l : Limited (((p.z - p.y) * p.q) ^ 2) := by
    rw [mul_pow, h.width, Couple.width, pow_two, ← mul_assoc, ← div_div]
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ h.pos.ne', ← mul_div_right_comm, mul_div_assoc]
    exact (a.mul h.step.limited).mul w
  obtain ⟨r, hr⟩ := l
  have := hr.sqrt.limited
  rw [← sq_abs, K.sqrt_sq (abs_nonneg _)] at this
  exact this.of_abs_le (by rw [abs_abs])

theorem shift : Limited (p.z - p.y) := by
  simpa only [mul_inv_cancel_right₀ h.pos.ne'] using h.unit.mul h.inv

theorem pitch' : Price (-s.belt) p.z :=
  by simpa only [sub_add_cancel] using
    (h.shift.price.mono (show -s.belt ≤ 0 by eprice [s.weight_pos])).add h.pitch

theorem price : Price (-s.bandN) p.q := by
  have n : ExactPrice (s.fy (-s.β)) s.n := .mon _
  simpa only [div_mul_cancel₀ _ n.ne_zero] using
    (h.charge.price.mul n.price).mono (show -s.bandN ≤ _ by eprice [s.weight_pos])

theorem price' : Price (-s.bandN) p.r := by
  simpa only [sub_add_cancel] using
    (h.step.price.mono (show -s.bandN ≤ 0 by eprice [s.weight_pos])).add h.price

theorem bench : Coord.Two p.x p.x' s.pitchR := by
  have n : 0 ≤ s.pitchR := by eprice [s.weight_pos]
  have m : -s.pitchR ≤ -s.bandN := by eprice [s.weight_pos]
  have b : -s.pitchR ≤ -s.belt + -s.bandN := by eprice [s.weight_pos]
  exact ⟨⟨⟨(h.pitch.mul h.price).mono b, h.price.mono m⟩, h.low.mono n⟩,
         ⟨⟨(h.pitch'.mul h.price').mono b, h.price'.mono m⟩, h.low'.mono n⟩,
         h.step.exactPrice.low.mono n⟩

end Good
end Couple

namespace Solo

variable [Request] [Design] [Forecast]

/-! ## Blueprint
The indexing types are finite. The crew has no commands (Bay),
locks or probes, making the verification mostly trivial aside
from geography.
-/

variable {s : Stage}

/-- Choices in laying out this Solo component. -/
structure Plan (s : Stage) extends Curve s where
  weight : Weight
  ratio : ℝ

namespace Plan

variable (p : Plan s)

def pair (i : Seat s) : Couple :=
  let q := p.Q i
  let r := K.real p.ratio * q
  let y := p.Y i
  ⟨q, r, y, Couple.above s y q r, spin i.1, p.level i⟩

abbrev Slot (s : Stage) := Seat s × Bool

def shop : Shop where
  Wave := Tablet.of (Slot s)
  Lock := Tablet.empty
  Probe := Tablet.empty
  freq _ := 0
  voice i := (spin i.1.1, p.level i.1, 0)
  weight _ := p.weight
  bond i := (i.1, !i.2)
  lock := isEmptyElim
  probe := isEmptyElim
  lockTeam := isEmptyElim
  layer := isEmptyElim
  tone := isEmptyElim
  amp _ := mon (s.amplitude p.weight)
  rig := { Bay := Tablet.empty
           demand := isEmptyElim
           early := isEmptyElim
           M := 2 * strings s p.weight.team + 3
           tuner := isEmptyElim }
  target := isEmptyElim
  crew := p.weight.team
  first i := !i.2
  bucket _ := 0

def x : p.shop.Chart
  | (i, false) => (p.pair i).x
  | (i, true) => (p.pair i).x'

theorem lifts_x : Lifts p.x := lifts_standard (D := Slot s) _

omit [Zoom] [Request] [Design] [Forecast] in
theorem lifts_void {A R B S : Type} [Reps A R] [Reps B S] [Nonempty S]
    [IsEmpty A] {f : A → B} : Lifts f :=
  ⟨fun [Ultra.UIdx] _ => Classical.ofNonempty, fun a => isEmptyElim a⟩

theorem card : Price 0 (tabCard p.shop.Wave) := by
  change Price 0 (tabCard (Slot s))
  rw [tabCard_fintype]
  exact .natCast _

theorem card_void (s : Stage) : Price (-s.volume) (tabCard Tablet.empty) := by
  let : Fintype Tablet.empty := Fintype.ofFinite _
  rw [tabCard_fintype, Fintype.card_eq_zero, Nat.cast_zero]
  exact .zero

theorem clear {a : Ink p.shop.Wave} (h : a.word = 0) : p.shop.Clear a :=
  ⟨0, by rw [h, Book.read, Word.zero_dot], by rw [Word.len_zero]; exact Nat.zero_le _⟩

-- Local instances used for bookkeeping.

local instance : IsEmpty p.shop.Lock := inferInstanceAs (IsEmpty Tablet.empty)
local instance : IsEmpty p.shop.Probe := inferInstanceAs (IsEmpty Tablet.empty)
local instance : IsEmpty p.shop.rig.Bay := inferInstanceAs (IsEmpty Tablet.empty)

theorem rig_valid : p.shop.rig.Valid (depth s) where
  demand_lifts := lifts_void
  early_lifts := lifts_void
  tuner_lifts := lifts_void
  bound := isEmptyElim
  injective a := isEmptyElim a.1
  own := isEmptyElim
  away := isEmptyElim

theorem voice_lifts : Lifts p.shop.voice := lifts_standard (D := Slot s) _

theorem wired : p.shop.Wired s where
  rig := p.rig_valid
  first_lifts := lifts_standard (D := Slot s) _
  second _ := rfl
  spares := Nat.le_add_left _ _
  tuner_first := isEmptyElim
  idle := isEmptyElim
  only _ := rfl
  knobs := Nat.le_add_right _ (3 + 1)
  tuner_weight := isEmptyElim
  target_lifts := lifts_void
  mesh := isEmptyElim
  locks _ _ := isEmptyElim
  probes _ _ := isEmptyElim
  clear _ _ h := by
    apply p.clear
    obtain ⟨c, hc⟩ := h
    rw [hc, show c = 0 from Finsupp.ext isEmptyElim, Word.zero_dot]
  bucket_lifts := .const _
  stamped :=
    ⟨p.shop.Wave, id, p.card, .id, fun _ _ h => (Prod.mk.inj h).2⟩

theorem paid : p.shop.Paid s p.x := ⟨isEmptyElim, isEmptyElim⟩

theorem structural : p.shop.Structural s where
  lifts_weight := .const _
  lifts_bond := lifts_standard (D := Slot s) _
  lifts_lock := lifts_void
  lifts_lockTeam := letI : Nonempty Team := ⟨.soloR⟩; lifts_void
  lifts_probe := lifts_void
  lifts_layer := lifts_void
  lifts_tone := lifts_void
  wave_card := p.card.mono (by eprice [s.weight_pos])
  lock_card := card_void s
  probe_card := card_void s
  weight_bond _ := rfl
  bond_bond
    | (_, true) | (_, false) => rfl
  bond_ne i h := Bool.not_ne_self _ (congrArg Prod.snd h)
  need := isEmptyElim
  lock_team := isEmptyElim
  lock_support := isEmptyElim
  lock_simple := isEmptyElim
  probe_support := isEmptyElim
  probe_simple := isEmptyElim
  res_uniq := isEmptyElim
  res_bond := isEmptyElim
  probe_uniq := isEmptyElim
  res_count := isEmptyElim
  res_pair := isEmptyElim
  tan_count := isEmptyElim
  probe_len := isEmptyElim
  expansion z _ _ := by
    rw [show z = 0 from Finsupp.ext isEmptyElim, Book.locks, Word.zero_dot]
    simp [Book.count]

structure Good (t : ℝ) : Prop where
  bounds : Bounds s.toPlane
  team : p.weight = .soloR ∨ p.weight = .soloT
  center : K.real p.center = p.weight.team.middle
  curve : p.toCurve.Good
  lt : 1 < p.ratio
  small : p.ratio < 1 + t
  irr : p.ratio ∉ Set.range (fun z : ℤ × ℤ => (z.1 : ℝ) / z.2)

omit [Zoom] [Request] [Design] [Forecast] in
theorem avoid {a b : ℝ} {D : Set ℝ} (hab : a < b) (hD : D.Countable) :
    (Set.Ioo a b \ D).Nonempty := by
  refine Set.sdiff_nonempty.mpr fun sub => ?_
  have := (hD.mono sub).measure_zero MeasureTheory.volume
  rw [Real.volume_Ioo] at this
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' this

theorem exists_good (s : Stage) (h : Bounds s.toPlane) {t : ℝ} (ht : 0 < t)
    {c : Team} (hc : c = .soloR ∨ c = .soloT) :
    ∃ p : Plan s, p.Good t ∧ p.shop.crew = c := by
  obtain ⟨w, hw, rfl⟩ : ∃ w : Weight, (w = .soloR ∨ w = .soloT) ∧ w.team = c := by
    rcases hc with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  obtain ⟨m, hm, eq⟩ : ∃ m : ℝ, m ≠ 0 ∧ K.real m = w.team.middle := by
    rcases hw with rfl | rfl
    · exact ⟨-0.9, by norm_num, by norm_num [Team.middle, Weight.team]; rw [map_ofNat, map_ofNat]⟩
    · exact ⟨0.9, by norm_num, by norm_num [Team.middle, Weight.team]; rw [map_ofNat, map_ofNat]⟩
  obtain ⟨f, rfl, hf⟩ := Curve.exists_curve s m hm
  obtain ⟨r, ⟨a, b⟩, ir⟩ := avoid (show 1 < 1 + t by linarith)
    (Set.countable_range (fun z : ℤ × ℤ => (z.1 : ℝ) / z.2))
  exact ⟨⟨f, w, r⟩, ⟨h, hw, eq, hf, a, b, ir⟩, rfl⟩

namespace Good

variable {p} {t : ℝ} (h : p.Good t)
include h

theorem notPort : p.weight ≠ .tanPort := by rcases h.team with e | e <;> simp [e]

theorem notHigh : p.weight.high = false := by rcases h.team with e | e <;> rw [e] <;> rfl

theorem notTan : p.weight.team ≠ .tanner := by
  rcases h.team with e | e <;> simp [e, Weight.team]

theorem pole : s.pole p.weight = Couple.fee s := by
  rcases h.team with e | e <;> simp [e, Params.pole, Couple.fee]

theorem priced : p.shop.Priced s where
  lifts_amp := .const _
  amp_pos _ := mon_pos _
  amp_price _ _ := .mon _
  port_price _ e := (h.notPort e).elim
  port_low _ e := (h.notPort e).elim
  probe_price := isEmptyElim

theorem pair (i : Seat s) : (p.pair i).Good s t := by
  have q := h.curve.pos_Q i
  have r : (p.pair i).q < (p.pair i).r :=
    lt_mul_of_one_lt_left q (Shadows.one.lt (Shadows.real _) h.lt)
  have e : Appreciable (p.Q i) := ⟨_, .real _, (h.curve.pos_q i).ne'⟩
  have step : (p.pair i).r - (p.pair i).q = (K.real p.ratio - 1) * p.Q i :=
    (by rw [sub_mul, one_mul]; rfl)
  refine ⟨h.bounds, q, r, ?_, ?_, ?_, spin_valid _, IntK.natCast _, Nat.cast_nonneg _,
    ?_, p.price_Y i, Couple.above_eq h.bounds _ q r⟩
  · rw [step]
    change _ / p.Q i < _
    rw [mul_div_cancel_right₀ _ q.ne']
    exact ((Shadows.real _).sub .one).lt (.real _) (by linarith [h.small])
  · have n : ExactPrice (s.fy (-s.β)) s.n := .mon _
    exact ((e.price.div n.low).high (by eprice [s.weight_pos])).shadows.limited
  · rw [step]
    exact Appreciable.mul
      ⟨_, (Shadows.real _).sub .one, (sub_pos.mpr h.lt).ne'⟩ e
  · rw [div_eq_mul_inv]
    exact (Shadows.natCast _).limited.mul e.inv.limited

theorem bench : p.shop.Bench s p.x where
  lifts := p.lifts_x
  pair
    | (i, false) => (h.pair i).bench
    | (i, true) => (h.pair i).bench.symm
  spaced := isEmptyElim

theorem fixed : p.shop.Fixed s p.x := by
  rintro ⟨i, _ | _⟩ f
  · change _ = mon (s.pole p.weight)
    rw [h.pole]
    exact (h.pair i).setpoint
  · cases f

theorem valid (j : Slot s) (hj : p.shop.first j = true) :
    Bond.Valid (p.shop.pipe p.x j, p.shop.pipe p.x (p.shop.bond j))
      s t (s.pole p.weight) := by
  rw [h.pole]
  rcases j with ⟨i, _ | _⟩
  · exact (h.pair i).valid
  · cases hj

theorem charge (j : Slot s) : 0 < (p.x j).q ∧ ExactPrice 0 (p.x j).q := by
  rcases j with ⟨i, _ | _⟩
  · exact ⟨(h.pair i).pos, h.curve.exact_Q i⟩
  · have a := (ExactPrice.real (zero_lt_one.trans h.lt).ne').mul (h.curve.exact_Q i)
    exact ⟨(h.pair i).pos', by rw [add_zero] at a; exact a⟩

theorem pitch (j : Slot s) : Price 0 ((p.x j).pitch - p.Y j.1) := by
  rcases j with ⟨i, _ | _⟩
  · change Price 0 ((p.pair i).x.pitch - (p.pair i).y)
    rw [(h.pair i).pitch_x, sub_self]
    exact .zero
  · change Price 0 ((p.pair i).x'.pitch - (p.pair i).y)
    rw [(h.pair i).pitch_x']
    exact (h.pair i).shift.price

theorem location (j : Slot s) :
    |mon s.belt * (p.x j).pitch - p.weight.team.middle| < 0.01 := by
  rw [← h.center]
  exact h.curve.location_near _ _ (h.pitch j)

theorem close {j k : Slot s} (same : j.1 = k.1) :
    Price 0 ((p.x j).pitch - (p.x k).pitch) := by
  have a := h.pitch j
  rw [same] at a
  simpa using a.sub (h.pitch k)

theorem identify {j k : Slot s} (d : Price (-s.ny 10) ((p.x j).pitch - (p.x k).pitch)) :
    j.1 = k.1 :=
  h.curve.identify (h.pitch j) (h.pitch k) d

private theorem irrationality {k l : ℤ} (hkl : k ≠ 0 ∨ l ≠ 0) :
    (k : ℝ) + l * p.ratio ≠ 0 := by
  by_cases hl : l = 0
  · have hk := hkl.resolve_right (not_not.mpr hl)
    simpa [hl]
  · intro eq
    refine h.irr ⟨(-k, l), ?_⟩
    dsimp
    rw [Int.cast_neg, div_eq_iff (by exact_mod_cast hl : (l : ℝ) ≠ 0)]
    linarith

private theorem charge_sum (i : Seat s) {k l : ℤ} (hkl : k ≠ 0 ∨ l ≠ 0) :
    ExactPrice 0 (k • (p.x (i, false)) + l • (p.x (i, true))).q := by
  change ExactPrice 0 (k • (p.Q i) + l • (K.real p.ratio * p.Q i))
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← add_mul]
  have e := (ExactPrice.real (h.irrationality hkl)).mul (h.curve.exact_Q i)
  rwa [add_zero, map_add, map_mul, map_intCast, map_intCast] at e

private theorem pitch_sum (i : Seat s) {k l : ℤ} (hkl : k ≠ 0 ∨ l ≠ 0) :
    Price 0 ((k • p.x (i, false) + l • p.x (i, true)).pitch - p.Y i) := by
  let c := k • p.x (i, false) + l • p.x (i, true)
  have q : ExactPrice 0 c.q := h.charge_sum i hkl
  let u := p.pair i
  have e : c.b - u.y * c.q = l * (u.z - u.y) * u.r := by
    change k • (u.y * u.q) + l • (u.z * u.r) - u.y * (k • u.q + l • u.r) = _
    simp only [zsmul_eq_mul]
    ring
  change Price 0 (c.pitch - u.y)
  rw [Coord.pitch, div_sub' q.ne_zero, mul_comm c.q, e]
  have r : Price 0 u.r := (h.charge (i, true)).2.price
  dprice s.weight_pos [q, r, show Price 0 (u.z - u.y) from (h.pair i).shift.price]

omit h in
private theorem two {w : Word (Slot s)} (i : Seat s) (hw : w ≠ 0)
    (hs : ∀ j ∈ w.support, j.1 = i) :
    ∃ k l : ℤ, (k ≠ 0 ∨ l ≠ 0) ∧
      w = Finsupp.single (i, false) k + Finsupp.single (i, true) l := by
  have eq : w = Finsupp.single (i, false) (w (i, false)) +
      Finsupp.single (i, true) (w (i, true)) := by
    ext ⟨j, b⟩
    by_cases h : i = j
    · subst j
      cases b <;> simp
    · have u : w (j, b) = 0 := by
        by_contra n
        exact h (hs _ (Finsupp.mem_support_iff.mpr n)).symm
      simp [h, u]
  refine ⟨_, _, ?_, eq⟩
  by_contra! e
  exact hw (by simpa [e.1, e.2] using eq)

/-- Any nonzero local word, by irrationality. -/
theorem balance {a : Ink (Slot s)} (ha : a.word ≠ 0) (hc : p.shop.Cluster p.x a) :
    ExactPrice 0 (a.word.dot p.x).q ∧
    ∀ i ∈ a, Price 0 ((a.word.dot p.x).pitch - (p.x i.2).pitch) := by
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (s := a) fun e =>
    ha (by rw [e, Ink.word_zero])
  have same (i) (hi : i ∈ a) : i.2.1 = z.2.1 :=
    h.identify ((hc i hi z hz).mono (by eprice [s.weight_pos]))
  have supp (j) (hj : j ∈ a.word.support) : j.1 = z.2.1 := by
    obtain ⟨u, hu⟩ := Word.mem_support_iff.mp hj
    exact same _ (Multiset.mem_of_le a.ink_word_le hu)
  obtain ⟨k, l, n, e⟩ := two _ ha supp
  erw [e, Word.add_dot, Word.single_dot, Word.single_dot]
  refine ⟨h.charge_sum _ n, fun i hi => ?_⟩
  have v := h.pitch i.2
  rw [same _ hi] at v
  simpa using (h.pitch_sum z.2.1 n).sub v

/-- The arithmetic repair preserves the coarse moment curve, so
the restored basis survives in the actual album. -/
theorem restores (f : p.shop.Tuning) (hf : p.shop.Nearby s
    (fun i => ((p.shop.album f).reed s i).1) p.x)
    (count : Charts.Counts (p.shop.album f).toBook) :
    ∃ F, (p.shop.album f).Restores s p.shop.crew F := by
  refine h.curve.restores _ _ (fun i => (i, false)) count
    (fun _ _ e => (Prod.mk.inj e).1) (fun _ => rfl) ?_
  intro i
  have u := hf (i, false)
  have e : 0 < room s := by eprice [s.weight_pos]
  exact p.tracks rfl rfl (u.snd.high e) (u.fst.mono e.le)

end Good
end Plan
end Solo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab
