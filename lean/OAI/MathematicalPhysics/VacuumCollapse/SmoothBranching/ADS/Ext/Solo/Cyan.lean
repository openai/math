module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# The cyan price

At a finite set of distinct (standard real) nodes we have prices for
every coefficient of the interpolant: gain at least $δ$ per degree.
These estimates immediately pay for a whole stencil whenever low
moments vanish. We call the predicate `Cyan`: in effect it's
just ordinary price with extra information about variation.

The main facts we'll use:
* arithmetic laws including multiplication (and forming/reading
  vector and matrix values);
* `Cyan.testC` to use vanishing low moments;
* `Cyan.inv` to take inverses (possibly with a smaller step).

For the parameters and stencils of ADS bchirp this saves having
to build or estimate actual analytic continuations of any solutions
in the interpolation parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

/-- Nodes for a stencil and step in price. -/
structure Swatch (ι : Type) where
  node : ι → ℝ
  inj : Function.Injective node
  δ : ℝ
  nonneg : 0 ≤ δ

namespace Swatch

variable {ι : Type} (s : Swatch ι)

/-- Change step. -/
def step (δ : ℝ) (h : 0 ≤ δ) : Swatch ι := { s with δ, nonneg := h }

/-- Change or restrict the node set. -/
def pull {κ : Type} (e : κ → ι) (he : Function.Injective e) : Swatch κ where
  node := s.node ∘ e
  inj := s.inj.comp he
  δ := s.δ
  nonneg := s.nonneg

def x [Zoom] (i : ι) : K :=
  K.real (s.node i)

def z [Zoom] (i : ι) : KC :=
  s.x i

/-- Degree indices. -/
abbrev Ix (ι : Type) [Fintype ι] :=
  Fin (Fintype.card ι)

variable [Fintype ι]

def vand : Matrix (Ix ι) (Ix ι) ℝ :=
  Matrix.vandermonde (s.node ∘ (Fintype.equivFin ι).symm)

private theorem unit : IsUnit s.vand.det :=
  (Matrix.det_vandermonde_ne_zero_iff.mpr
    (s.inj.comp (Fintype.equivFin ι).symm.injective)).isUnit

variable [Zoom]

def row (j : Ix ι) (i : ι) : K :=
  K.real ((s.vand)⁻¹ j (Fintype.equivFin ι i))

/-- Coefficient of the interpolant. -/
def coef {A : Type} [AddCommGroup A] [Module K A] (f : ι → A) (j : Ix ι) : A :=
  ∑ i, s.row j i • f i

private theorem eval_vand (i : ι) (j : Ix ι) :
    s.x i ^ j.val = K.real (s.vand (Fintype.equivFin ι i) j) := by
  simp [x, vand, Matrix.vandermonde_apply]

theorem row_eval (j k : Ix ι) :
    ∑ i, s.row j i * s.x i ^ k.val = if j = k then 1 else 0 := by
  simp_rw [row, eval_vand, ← map_mul]
  rw [← map_sum, Equiv.sum_comp (Fintype.equivFin ι)
    (fun i => (s.vand)⁻¹ j i * s.vand i k), ← Matrix.mul_apply,
    Matrix.nonsing_inv_mul _ s.unit, Matrix.one_apply]
  split <;> simp

theorem eval_row [DecidableEq ι] (i l : ι) :
    ∑ j : Ix ι, s.x i ^ j.val * s.row j l = if i = l then 1 else 0 := by
  simp_rw [row, eval_vand, ← map_mul]
  rw [← map_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ s.unit, Matrix.one_apply]
  simp

theorem interp {A : Type} [AddCommGroup A] [Module K A]
    (f : ι → A) (i : ι) : ∑ j : Ix ι, (s.x i ^ j.val) • s.coef f j = f i := by
  classical
  simp_rw [coef, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, eval_row]

omit [Fintype ι] in
theorem price_x_pow (i : ι) (n : ℕ) : Price 0 (s.x i ^ n) := by
  rw [x, ← map_pow]
  exact Price.real _

theorem price_row (j : Ix ι) (i : ι) : Price 0 (s.row j i) :=
  Price.real _

end Swatch

open Swatch (Ix)

variable [Zoom] {ι : Type} [Fintype ι] {s : Swatch ι}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A]

/-- Coefficient price condition. -/
def Cyan (s : Swatch ι) (p : ℝ) (f : ι → A) : Prop :=
  ∀ j, Price (p + s.δ * j.val) (s.coef f j)

namespace Cyan

variable {p q δ : ℝ} {f g : ι → A}

theorem mono (h : Cyan s p f) (e : q ≤ p) : Cyan s q f :=
  fun j => (h j).mono (by gcongr)

theorem step (h : Cyan s p f) (hδ : 0 ≤ δ) (l : δ ≤ s.δ) :
    Cyan (s.step δ hδ) p f :=
  fun j => (h j).mono (show p + δ * j.val ≤ _ by gcongr)

theorem congr (h : Cyan s p f) (e : ∀ i, f i = g i) : Cyan s p g :=
  funext e ▸ h

section Linear

variable [PriceGroup A]

theorem zero : Cyan s p (fun _ => (0 : A)) := by
  intro j
  simp only [Swatch.coef, smul_zero, Finset.sum_const_zero]
  exact Price.zero

theorem neg (h : Cyan s p f) : Cyan s p (fun i => - f i) := by
  intro j
  simp only [Swatch.coef, smul_neg, Finset.sum_neg_distrib]
  exact (h j).neg

theorem add (hf : Cyan s p f) (hg : Cyan s p g) :
    Cyan s p (fun i => f i + g i) := by
  intro j
  simp only [Swatch.coef, smul_add, Finset.sum_add_distrib]
  exact (hf j).add (hg j)

theorem sub (hf : Cyan s p f) (hg : Cyan s p g) :
    Cyan s p (fun i => f i - g i) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem sum {α : Type*} {S : Finset α} {b : ι → α → A}
    (h : ∀ a ∈ S, Cyan s p (fun i => b i a)) : Cyan s p (fun i => ∑ a ∈ S, b i a) := by
  intro j
  simp only [Swatch.coef, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Price.sum (fun a ha => h a ha j)

variable [PriceSMul K A]

theorem price (h : Cyan s p f) (i : ι) : Price p (f i) := by
  rw [← s.interp f i]
  exact Price.sum (fun j _ => ((s.price_x_pow i _).smul (h j)).mono (by
    rw [zero_add]; exact le_add_of_nonneg_right (mul_nonneg s.nonneg (by positivity))))

/-- Crudely turn uniform price into cyan. -/
theorem of_price (h : ∀ i, Price (p + s.δ * Fintype.card ι) (f i)) :
    Cyan s p f := by
  intro j
  have := s.nonneg
  exact Price.sum (fun i _ => ((s.price_row j i).smul (h i)).mono (by
    rw [zero_add]; gcongr; exact j.isLt.le))

/-- Monomials, not necessarily of low degree. -/
theorem monomial (n : ℕ) {a : A} (h : Price (p + s.δ * n) a) :
    Cyan s p (fun i => (s.x i ^ n) • a) := by
  rcases lt_or_ge n (Fintype.card ι) with hn | hn
  · let k : Ix ι := ⟨n, hn⟩
    intro j
    simp only [Swatch.coef, smul_smul]
    rw [← Finset.sum_smul, s.row_eval j k]
    by_cases e : j = k
    · rw [ite_eq_left e, one_smul, e]
      exact h
    · rw [ite_eq_right e, zero_smul]
      exact Price.zero
  · have := s.nonneg
    exact of_price (fun i => ((s.price_x_pow i n).smul h).mono (by
      rw [zero_add]; gcongr))

theorem const {a : A} (h : Price p a) :
    Cyan s p (fun _ => a) := by
  simpa using monomial (s := s) (p := p) 0 (a := a) (by simpa)

theorem pull {κ : Type} [Fintype κ] (h : Cyan s p f)
    (e : κ → ι) (he : Function.Injective e) :
    Cyan (s.pull e he) p (fun i => f (e i)) := by
  simp_rw [← s.interp f]
  exact sum (fun j _ => monomial (s := s.pull e he) j.val (h j))

end Linear

section Pi

variable {α β : Type} {B : α → Type} [∀ j, AddCommGroup (B j)]
    [∀ j, Module K (B j)] [∀ j, Prices (B j)] {F : ι → ∀ j, B j}
    {M : ι → Matrix α β A}

theorem pi_iff : Cyan s p F ↔ ∀ j, Cyan s p (fun i => F i j) := by
  simp only [Cyan, Swatch.coef, price_pi_iff, Finset.sum_apply, Pi.smul_apply]
  exact forall_comm

theorem apply (h : Cyan s p F) (j : α) : Cyan s p (fun i => F i j) :=
  pi_iff.mp h j

theorem matrix_iff : Cyan s p M ↔ ∀ j k, Cyan s p (fun i => M i j k) :=
  (pi_iff (F := fun i j k => M i j k)).trans (forall_congr' fun _ => pi_iff)

theorem entry (h : Cyan s p M) (j : α) (k : β) : Cyan s p (fun i => M i j k) :=
  matrix_iff.mp h j k

end Pi

theorem linear {B : Type} [AddCommGroup B] [Module K B] [Prices B] (h : Cyan s p f)
    (L : A →ₗ[K] B) (hp : ∀ {r} {x : A}, Price r x → Price r (L x)) :
    Cyan s p (fun i => L (f i)) := by
  intro j
  simpa only [Swatch.coef, map_sum, map_smul] using hp (h j)

theorem smul {R : Type} [Ring R] [Module K R] [Prices R] [Module R A]
    [IsScalarTower K R A] [SMulCommClass K R A]
    [PriceGroup A] [PriceSMul K A] [PriceSMul R A]
    {u : ι → R} (h : Cyan s p u) (g : Cyan s q f) :
    Cyan s (p + q) (fun i => u i • f i) := by
  simp_rw [← s.interp u, ← s.interp f, Finset.sum_smul, Finset.smul_sum]
  refine sum (fun j _ => sum (fun k _ => ?_))
  have e : Price (p + q + s.δ * ((j.val + k.val : ℕ) : ℝ)) (s.coef u j • s.coef f k) := by
    rw [Nat.cast_add, mul_add, add_add_add_comm]
    exact (h j).smul (g k)
  refine (monomial _ e).congr (fun i => ?_)
  rw [pow_add, mul_smul, smul_assoc, smul_comm (_ : K) (_ : R)]

section Ring

variable {R : Type} [Ring R] [Module K R] [Prices R] [PriceGroup R] [PriceSMul K R]

theorem one [PriceOne R] : Cyan s 0 (fun _ => (1 : R)) :=
  const Price.one

variable [PriceMul R] [IsScalarTower K R R] [SMulCommClass K R R]
variable {u v : ι → R}

theorem mul (h : Cyan s p u) (g : Cyan s q v) :
    Cyan s (p + q) (fun i => u i * v i) :=
  h.smul g

theorem pow [PriceOne R] (h : Cyan s p u) (n : ℕ) :
    Cyan s (n * p) (fun i => u i ^ n) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, pow_zero]; exact one
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, pow_succ]
    exact ih.mul h

end Ring

theorem prod {α : Type*} {S : Finset α} {r : α → ℝ}
    {R : Type} [CommRing R] [Module K R] [Prices R] [PriceGroup R] [PriceSMul K R]
    [PriceMul R] [PriceOne R] [IsScalarTower K R R] [SMulCommClass K R R] {u : ι → α → R}
    (h : ∀ a ∈ S, Cyan s (r a) (fun i => u i a)) :
    Cyan s (∑ a ∈ S, r a) (fun i => ∏ a ∈ S, u i a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact one
  | @insert a S ha ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact h.1.mul (ih h.2)

section Test

variable [PriceGroup A] [PriceSMul K A]

private theorem moment {R : Type} [Ring R] [Module R A] [Prices R] [PriceSMul R A]
    {w : ι → R} (n : ℕ)
    (h : Cyan s p f) (hw : ∀ i, Price q (w i))
    (hm : ∀ j : ℕ, j < n → ∀ a : A, ∑ i, w i • (s.x i ^ j) • a = 0) :
    Price (p + q + s.δ * n) (∑ i, w i • f i) := by
  simp_rw [← s.interp f, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Price.sum
  intro j _
  rcases lt_or_ge j.val n with hn | hn
  · rw [hm j.val hn]
    exact Price.zero
  have := s.nonneg
  refine Price.sum (fun i _ => ((hw i).smul ((s.price_x_pow i _).smul (h j))).mono ?_)
  rw [zero_add, ← add_assoc q p, add_comm q p]
  gcongr

/-- Test with weights annihilating the low powers. -/
theorem test (h : Cyan s p f) {w : ι → K} (n : ℕ)
    (hw : ∀ i, Price q (w i))
    (hm : ∀ j : ℕ, j < n → ∑ i, w i * s.x i ^ j = 0) :
    Price (p + q + s.δ * n) (∑ i, w i • f i) :=
  moment n h hw (fun j hj a => by
    simp only [smul_smul, ← Finset.sum_smul, hm j hj, zero_smul])

/-- Test with complex weights. -/
theorem testC [Module KC A] [PriceSMul KC A] [IsScalarTower K KC A]
    (h : Cyan s p f) {w : ι → KC} (n : ℕ)
    (hw : ∀ i, Price q (w i))
    (hm : ∀ j : ℕ, j < n → ∑ i, w i * s.z i ^ j = 0) :
    Price (p + q + s.δ * n) (∑ i, w i • f i) := by
  apply moment n h hw
  intro j hj a
  simp_rw [← IsScalarTower.algebraMap_smul KC ((_ : K) ^ j), map_pow, smul_smul]
  change ∑ i, (w i * s.z i ^ j) • a = 0
  rw [← Finset.sum_smul, hm j hj, zero_smul]

end Test

theorem ofK {b : ι → K} (h : Cyan s p b) :
    Cyan s p (fun i => (b i : KC)) :=
  h.linear (Algebra.linearMap K KC) (fun hp => hp.ofK)

theorem node : Cyan s (-s.δ) s.x := by
  simpa using monomial (a := (1 : K)) (p := -s.δ) (s := s) 1 (by
    rw [Nat.cast_one, mul_one, neg_add_cancel]; exact Price.one)

theorem nodeC : Cyan s (-s.δ) s.z :=
  node.ofK

/-! ## Inverting a family -/

/-- Away from the constant coefficient, reducing the step improves
cyan price. -/
theorem var [PriceGroup A] [PriceSMul K A] (h : Cyan s p f) (i : ι)
    (hδ : 0 ≤ δ) (l : δ ≤ s.δ) :
    Cyan (s.step δ hδ) (p + s.δ - δ) (fun j => f j - f i) := by
  simp_rw [← s.interp f, ← Finset.sum_sub_distrib]
  apply sum
  intro k _
  rcases Nat.eq_zero_or_pos k.val with hk | hk
  · simp only [hk, pow_zero, sub_self]
    exact zero
  have pcoef : Price (p + s.δ - δ + δ * k.val) (s.coef f k) := by
    apply (h k).mono
    have hk' : (1 : ℝ) ≤ k.val := by exact_mod_cast hk
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hk')]
  have hi := (s.price_x_pow i k.val).smul pcoef
  refine (monomial (s := s.step δ hδ) k.val pcoef).sub (const (hi.mono ?_))
  rw [zero_add]
  exact le_add_of_nonneg_right (by positivity)

section

variable {R : Type} [Field R] [Module K R] [Prices R] [PriceGroup R] [PriceSMul K R]
    [PriceMul R] [PriceInv R] [IsScalarTower K R R] [SMulCommClass K R R] {b : ι → R}

theorem inv_of_var (hb : ∀ i, Low q (b i))
    (hv : ∀ i, Cyan s q (fun j => b j - b i)) :
    Cyan s (-q) (fun i => (b i)⁻¹) := by
  classical
  -- Interpolate, taking one node at a time:
  -- 1/y = 1/x - (y-x)/x * (1/y).
  suffices h : ∀ S : Finset ι, ∃ r : ι → R,
      Cyan s (-q) r ∧ ∀ i ∈ S, r i = (b i)⁻¹ by
    obtain ⟨_, c, e⟩ := h Finset.univ
    exact c.congr (fun i => e i (Finset.mem_univ _))
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨_, zero, fun i hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i S _ ih =>
    obtain ⟨r, cr, e⟩ := ih
    have hi := const (s := s) (hb i).inv
    refine ⟨_, hi.sub ((((hv i).mul hi).mul cr).mono (by simp)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp
    rw [e j hj]
    field_simp [(hb j).ne_zero, (hb i).ne_zero]
    ring

/-- Reducing the step, if needed, to read the inverse. -/
theorem inv (h : Cyan s p b) (hb : ∀ i, Low q (b i))
    (hδ : 0 ≤ δ) (l : δ ≤ s.δ) (e : δ ≤ p + s.δ - q) :
    Cyan (s.step δ hδ) (-q) (fun i => (b i)⁻¹) :=
  inv_of_var hb (fun i => (h.var i hδ l).mono (le_sub_comm.mp e))

theorem inv_exact (h : Cyan s p b) (hb : ∀ i, Low p (b i)) :
    Cyan s (-p) (fun i => (b i)⁻¹) :=
  inv_of_var hb (fun i => h.sub (const (h.price i)))

end

end Cyan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
