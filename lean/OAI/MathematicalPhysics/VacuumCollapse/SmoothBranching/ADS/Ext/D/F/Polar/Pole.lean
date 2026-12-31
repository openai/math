module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pit

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Couple

/-!
# The polarization pole

For emission as in ADS `demit`, "Real screen lead". Summing the transport
divisions on the hard rays of a paying transaction gives a matrix. It must
be small through order two in ray inclination: otherwise glider insertions
would be too expensive. Yet we need a *lower bound* on its polarization
components to actually force emission.

Here is this calculation to fourth order at an arbitrary paying point.
In an adapted null frame, the null hard momenta (after contraction factor)
are of the planar form

  P = −L N(t),   N = u + t²v/2 − t x.

For target frequency k, the matrix is the sum of P⊗P/k(P). We pair
with an arbitrary e; expand via a short recurrence in slope t. The
approximate conservation of total P kills the first three coefficients.
Later we'll specialize the test e to the different polarizations to
make the next two coefficients explicit. All done over the symbolic
complex field, with prices; no reality needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Pole

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Matrix

variable [Zoom]

abbrev V := Fin 4 → KC
abbrev M := Matrix (Fin 4) (Fin 4) KC

def N (t : KC) : V := ![1, t ^ 2 / 2, 0, -t]

section

variable (k : V) (e : M)

def a : KC := k 3 / k 0
def b : KC := k 1 / k 0
def beta : KC := k 2 / k 0

def den (t : KC) : KC :=
  1 - t * a k + t ^ 2 * (b k / 2)

def num (t : KC) : KC :=
  N t ⬝ᵥ (e *ᵥ N t)

def p0 : KC := e 0 0
def p1 : KC := -(e 0 3 + e 3 0)
def p2 : KC := e 3 3 + (e 0 1 + e 1 0) / 2
def p3 : KC := -((e 1 3 + e 3 1) / 2)
def p4 : KC := e 1 1 / 4

def c0 : KC := p0 e
def c1 : KC := p1 e + a k * c0 e
def c2 : KC := p2 e + a k * c1 k e - (b k / 2) * c0 e
def c3 : KC := p3 e + a k * c2 k e - (b k / 2) * c1 k e
def c4 : KC := p4 e + a k * c3 k e - (b k / 2) * c2 k e

def tail (t : KC) : KC :=
  ((a k - t * (b k / 2)) * c4 k e - (b k / 2) * c3 k e) / den k t

theorem dot_N (t : KC) : k ⬝ᵥ N t = k 0 + k 1 * (t ^ 2 / 2) - k 3 * t := by
  rw [dotProduct, Fin.sum_univ_four]
  change _ * 1 + _ + _ * 0 + _ * (-t) = _
  rw [mul_one, mul_zero, add_zero, mul_neg, sub_eq_add_neg]
  rfl

theorem den_eq (t : KC) (h : k 0 ≠ 0) : k ⬝ᵥ N t = k 0 * den k t := by
  rw [dot_N, den, a, b]
  linear_combination
    t * (mul_div_cancel₀ (k 3) h) - t ^ 2 / 2 * (mul_div_cancel₀ (k 1) h)

theorem num_eq (t : KC) :
    num e t = p0 e + t * p1 e + t^2 * p2 e + t^3 * p3 e + t^4 * p4 e := by
  rw [num, dotProduct_comm, dot_N, mulVec, dot_N, mulVec, dot_N, mulVec, dot_N, p0, p1, p2, p3, p4]
  ring

theorem expand (t : KC) (h : den k t ≠ 0) :
    num e t / den k t = c0 e + t * c1 k e + t^2 * c2 k e +
      t^3 * c3 k e + t^4 * c4 k e + t^5 * tail k e t := by
  apply (div_eq_iff h).mpr
  rw [num_eq, add_mul, mul_assoc (t^5), tail, div_mul_cancel₀ _ h, den]
  linear_combination
    -(c0.eq_def e) - t * c1.eq_def k e - t^2 * c2.eq_def k e
    - t^3 * c3.eq_def k e - t^4 * c4.eq_def k e

end

variable {ε η p : ℝ} {k k' : V} {e e' : M}

structure OK (ε : ℝ) (k : V) : Prop where
  nn : 0 ≤ ε
  price : Price (-ε) k
  low : Low ε (k 0)

/-- Two nearby targets. -/
structure Both (η ε : ℝ) (k k' : V) : Prop where
  nn : 0 ≤ ε
  cost : Couple η (-ε) k k'
  low : Low ε (k 0)
  low' : Low ε (k' 0)

theorem OK.refl (K : OK ε k) : Both η ε k k :=
  ⟨K.nn, Couple.refl K.price, K.low, K.low⟩

private theorem two : Low 0 (2 : KC) := by zprice []

namespace Both
variable (K : Both η ε k k')
include K

theorem inv : Couple η (-3*ε) (k 0)⁻¹ (k' 0)⁻¹ :=
  ((K.cost.apply 0).inv K.low K.low').mono (by price [])

theorem ratio (i) : Couple η (-4*ε) (k i / k 0) (k' i / k' 0) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ((K.cost.apply i).mul K.inv).mono (by price [])

theorem hor : Couple η (-4*ε) (a k) (a k') := K.ratio _

theorem ax : Couple η (-4*ε) (beta k) (beta k') := K.ratio _

theorem back : Couple η (-4*ε) (b k / 2) (b k' / 2) := (K.ratio _).div_unit two

variable (h : Couple η p e e')
include h

theorem run1 : Couple η (p - 4*ε) (c1 k e) (c1 k' e') :=
  let z := ((h.entry 0 3).add (h.entry 3 0)).neg
  (z.add' (K.hor.mul (h.entry 0 0))).mono (by price [K.nn])

theorem run2 : Couple η (p - 8*ε) (c2 k e) (c2 k' e') :=
  let z := (h.entry 3 3).add (((h.entry 0 1).add (h.entry 1 0)).div_unit two)
  ((z.add' (K.hor.mul (K.run1 h))).sub' (K.back.mul (h.entry 0 0))).mono (by price [K.nn])

theorem run3 : Couple η (p - 12*ε) (c3 k e) (c3 k' e') :=
  let z := (((h.entry 1 3).add (h.entry 3 1)).div_unit two).neg
  ((z.add' (K.hor.mul (K.run2 h))).sub' (K.back.mul (K.run1 h))).mono (by price [K.nn])

theorem run4 : Couple η (p - 16*ε) (c4 k e) (c4 k' e') :=
  let z := (h.entry 1 1).div_unit (show Low 0 (4 : KC) by zprice [])
  ((z.add' (K.hor.mul (K.run3 h))).sub' (K.back.mul (K.run2 h))).mono (by price [K.nn])

end Both

theorem Both.left (K : Both η ε k k') : OK ε k :=
  ⟨K.nn, K.cost.left, K.low⟩

theorem OK.sec (K : OK ε k) {t} (h : High (4*ε) t) :
    Low 0 (den k t) := by
  have V := K.refl (η := 0)
  rw [den]
  zprice [K.nn, V.hor.left, V.back.left, h]

theorem OK.tail_bd (K : OK ε k) (he : Price p e) {t} (h : High (4*ε) t) :
    Price (p - 20*ε) (tail k e t) := by
  have V := K.refl (η := 0)
  have f := Couple.refl (η := 0) he
  have left : Price (-4*ε) (a k - t * (b k / 2)) :=
    V.hor.left.sub ((h.price.mul V.back.left).mono (by price [K.nn]))
  have x := left.mul (V.run4 f).left
  have y := V.back.left.mul (V.run3 f).left
  exact ((x.sub (y.mono (by price [K.nn]))).div (K.sec h)).mono (by price [])

/-! ## Summing the expansion -/

variable {ι : Type} [Fintype ι]

def moment (L t : ι → KC) (j : ℕ) : KC :=
  ∑ i, L i * (t i)^j

/-- Paying rays: slopes small (scale D), first three moments negligible
while the next two are as predicted up to an error of relative scale η. -/
structure Paying (η D : ℝ) (d : KC) (L t : ι → KC) (s r : KC) : Prop where
  pos : 0 < η
  room : η ≤ D
  scale : ExactPrice D d
  mass (i) : ExactPrice 0 (L i)
  small (i) : Price D (t i)
  zero : Price (5*D) (moment L t 0)
  one : Price (5*D) (moment L t 1)
  two : Price (5*D) (moment L t 2)
  three : Couple η (3*D) (moment L t 3) (d^3 * s)
  four : Couple η (4*D) (moment L t 4) (d^4 * r)

/-- Pairing without the common factor `-1/(k 0)`. -/
def pole (k : V) (e : M) (L t : ι → KC) : KC :=
  ∑ i, L i * (num e (t i) / den k (t i))

theorem pole_expand (L t : ι → KC) (hk : ∀ i, den k (t i) ≠ 0) (e : M) :
    pole k e L t =
      moment L t 0 * c0 e + moment L t 1 * c1 k e + moment L t 2 * c2 k e +
      moment L t 3 * c3 k e + moment L t 4 * c4 k e +
      ∑ i, L i * (t i)^5 * tail k e (t i) := by
  simp only [pole, moment, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [expand k e (t i) (hk i)]
  simp only [mul_add, mul_assoc, pow_zero, pow_one, one_mul]

namespace Paying
variable {D : ℝ} {d : KC} {L t : ι → KC} {s r : KC} (H : Paying η D d L t s r)
include H

theorem through4 (gap : 4*ε < D) (K : OK ε k) (he : Price p e) :
    Price (5*D + p - 20*ε)
      (pole k e L t - moment L t 3 * c3 k e - moment L t 4 * c4 k e) := by
  have V := K.refl (η := 0)
  have f := Couple.refl (η := 0) he
  have ht (i) := (H.small i).high gap
  rw [pole_expand L t (fun i => (K.sec (ht i)).ne_zero)]
  have eq (a b c z : KC) : a + b + c + z - b - c = a + z := by abel
  rw [eq]
  have he0 : Price p (c0 e) := he 0 0
  refine ((Price.add ?_ ?_).add ?_).add (Price.sum ?_)
  · exact (H.zero.mul he0).mono (by price [K.nn])
  · exact (H.one.mul (V.run1 f).left).mono (by price [K.nn])
  · exact (H.two.mul (V.run2 f).left).mono (by price [K.nn])
  · intro i _
    exact (((H.mass i).price.mul ((H.small i).pow 5)).mul (K.tail_bd he (ht i))).mono (by price [])

theorem through3 (gap : 4*ε < D) (K : OK ε k) (he : Price p e) :
    Price (4*D + p - 20*ε) (pole k e L t - moment L t 3 * c3 k e) := by
  have h := H.four.left.mul (((K.refl (η := 0)).run4 (.refl he)).left)
  zprice [h, H.through4 gap K he, gap, K.nn]

theorem lead3 (gap : 4*ε < D) (K : Both η ε k k') (he : Couple η p e e') :
    Couple η (3*D + p - 20*ε) (pole k e L t) (d^3 * s * c3 k' e') := by
  have rhs := H.three.mul (K.run3 he)
  have lhs := H.through3 gap K.left he.left
  refine Couple.trans ?_ (rhs.mono (by price [K.nn]))
  exact Couple.of_right (rhs.left.mono (by price [K.nn])) (lhs.mono (by price [H.room])) H.pos.le

theorem lead4 (gap : 4*ε < D) (K : Both η ε k k') (he : Couple η p e e')
    (zero : c3 k e = 0) :
    Couple η (4*D + p - 20*ε) (pole k e L t) (d^4 * r * c4 k' e') := by
  have rhs := H.four.mul (K.run4 he)
  have lhs := H.through4 gap K.left he.left
  rw [zero, mul_zero, sub_zero] at lhs
  refine Couple.trans ?_ (rhs.mono (by price [K.nn]))
  exact Couple.of_right (rhs.left.mono (by price [K.nn])) (lhs.mono (by price [H.room])) H.pos.le

end Paying

/-! ## Pole matrix -/

open EE

def inFrame (F : M) (k : V) : V := Fᵀ *ᵥ k

def read (F e : M) : M := Fᵀ * e * F

/-- The price-improved sum: divide at cubic slope scale. -/
def S (d : KC) (P : ι → V) (k : V) : M :=
  (d^3)⁻¹ • ∑ i, (k ⬝ᵥ P i)⁻¹ • vecMulVec (P i) (P i)

/-- Paying in a given frame. -/
def Paid (η D : ℝ) (d : KC) (P : ι → V) (F : M) (s r : KC) : Prop :=
  ∃ L t : ι → KC, Paying η D d L t s r ∧ ∀ i, P i = -(L i) • (F *ᵥ N (t i))

variable {F : M}

theorem force (k : V) {P : V} {L t : KC} (h : P = -L • (F *ᵥ N t))
    (ne : inFrame F k 0 ≠ 0) :
    k ⬝ᵥ P = -L * (inFrame F k 0 * den (inFrame F k) t) := by
  rw [h, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose,
    ← den_eq _ _ ne, inFrame]

theorem measured {P : V} {L t : KC} (h : P = -L • (F *ᵥ N t)) (e : M) :
    pair e (vecMulVec P P) = L^2 * num (read F e) t := by
  rw [pair_comm, Pit.pair_square, h, smul_dotProduct, mulVec_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, neg_mul_neg, pow_two, num, read,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (N t), vecMul_transpose]

variable {D : ℝ} {d : KC} {L t : ι → KC} {s r : KC} {P : ι → V}

theorem to_pole (H : Paying η D d L t s r)
    (shape : ∀ i, P i = -(L i) • (F *ᵥ N (t i))) (ne : inFrame F k 0 ≠ 0) (e : M) :
    pair e (S d P k) =
      (pole (inFrame F k) (read F e) L t / d^3) * -(inFrame F k 0)⁻¹ := by
  rw [S, pair_smul, pair_sum, Finset.mul_sum, pole, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_smul, force k (shape i) ne, measured (shape i)]
  have low := (H.mass i).low.ne_zero
  field_simp

namespace Paid
variable (H : Paid η D d P F s r) (gap : 4*ε < D)
include H gap

theorem low (K : OK ε (inFrame F k)) (i) : Low ε (k ⬝ᵥ P i) := by
  obtain ⟨L, t, G, shape⟩ := H
  rw [force k (shape i) K.low.ne_zero]
  zprice [G.mass i, K.low, K.sec ((G.small i).high gap)]

omit H gap in
private theorem scale (hd : d ≠ 0) (j : ℕ) (w h x : KC) :
    w * (h * x) = d^j * w * x / d^j * h := by
  rw [mul_assoc (d^j), mul_div_cancel_left₀ _ (pow_ne_zero _ hd), mul_comm h, mul_assoc]

theorem cubic (K : Both η ε (inFrame F k) k') (he : Couple η p (read F e) e') :
    Couple η (p - 23*ε) (pair e (S d P k)) (s * (-(k' 0)⁻¹ * c3 k' e')) := by
  obtain ⟨L, t, G, shape⟩ := H
  have ne := G.scale.low.ne_zero
  rw [to_pole G shape K.low.ne_zero,
    scale ne 3 s]
  have dl : Low (3*D) (d^3) := by zprice [G.scale]
  exact (((G.lead3 gap K he).div_const dl).mul K.inv.neg).mono (by price [])

theorem quartic (K : Both η ε (inFrame F k) k') (he : Couple η p (read F e) e')
    (zero : c3 (inFrame F k) (read F e) = 0) :
    Couple η (p - 23*ε) (pair e (S d P k) / d) (r * (-(k' 0)⁻¹ * c4 k' e')) := by
  obtain ⟨L, t, G, shape⟩ := H
  have ne := G.scale.low.ne_zero
  rw [to_pole G shape K.low.ne_zero, mul_div_right_comm, div_div, ← pow_succ,
    scale ne 4 r]
  have dl : Low (4*D) (d^4) := by zprice [G.scale]
  exact (((G.lead4 gap K he zero).div_const dl).mul K.inv.neg).mono (by price [])

theorem cost (K : OK ε (inFrame F k)) (f : Price 0 F) :
    Price (-23*ε) (S d P k) := by
  intro i j
  let e : M := single i j 1
  have pe : Price 0 e := by
    intro i' j'
    simp only [e, single_apply]
    split <;> zprice []
  have re : Price 0 (read F e) := by
    rw [read]
    zprice [pe, f]
  have hp := (H.cubic gap K.refl (.refl re)).left
  simpa [pair, e, single_apply, ite_and] using hp

end Paid

/-! ## How to recognize paying transactions -/

open Geo.Meridian

/-- Unit size templates and frame momenta. Here `p` are covector
components *in the frame*, `P` vectors in world coordinates.
`w`, `v` are templates for longitudinal momentum and scaled slope. -/
structure Matches (η D : ℝ) (d : KC) (P p : ι → V) (F : M)
    (w v : ι → KC) : Prop where
  pos : 0 < η
  room : η ≤ D
  scale : ExactPrice D d
  weight (i) : ExactPrice 0 (w i)
  rate (i) : Price 0 (v i)
  long (i) : Price η (p i 1 - w i)
  slope (i) : Price η (p i 3 / p i 1 / d - v i)
  axial (i) : p i 2 = 0
  null (i) : p i ⬝ᵥ (nullGram *ᵥ p i) = 0
  raised (i) : P i = F *ᵥ (nullGram *ᵥ p i)
  balance : Price (5*D) (∑ i, p i)

namespace Matches

theorem gramVec (x : V) : nullGram *ᵥ x = ![-x 1, -x 0, x 2, x 3] := by
  simp [nullGram]
  exact ⟨rfl, rfl, rfl, rfl⟩

variable {p : ι → V} {w v : ι → KC} (H : Matches η D d P p F w v)
include H

private theorem mass (i) : ExactPrice 0 (p i 1) := by
  zprice [H.weight i, H.long i, H.pos]

omit H [Fintype ι] in
def tilt (x : V) := x 3 / x 1

private theorem tilt_pair (i) : Couple η D (tilt (p i)) (d * v i) := by
  have a : Couple η 0 (tilt (p i) / d) (v i) :=
    Couple.of_right (H.rate i) ((H.slope i).mono (by simp)) H.pos.le
  simpa only [add_zero, mul_div_cancel₀ _ H.scale.low.ne_zero] using
    (Couple.refl H.scale.price).mul a

private theorem linear (i) : p i 1 * tilt (p i) = p i 3 :=
  mul_div_cancel₀ _ (H.mass i).low.ne_zero

private theorem parabola (i) : p i 1 * tilt (p i)^2 = 2 * p i 0 := by
  apply mul_left_cancel₀ (H.mass i).low.ne_zero
  rw [← mul_assoc, ← pow_two, ← mul_pow, H.linear]
  have n := H.null i
  rw [gramVec, dotProduct, Fin.sum_univ_four] at n
  change _ * -p i 1 + _ * -p i 0 + _ * p i 2 + _ * p i 3 = 0 at n
  rw [H.axial] at n
  linear_combination n

private theorem amount (j : ℕ) :
    Couple η (j*D) (moment (fun i => p i 1) (fun i => tilt (p i)) j)
      (d^j * moment w v j) := by
  rw [moment, moment, Finset.mul_sum]
  refine Couple.sum fun i _ => ?_
  rw [mul_left_comm, ← mul_pow]
  have m : Couple η 0 (p i 1) (w i) :=
    ⟨(H.mass i).price, (H.weight i).price, (H.long i).mono (by simp)⟩
  exact (m.mul ((H.tilt_pair i).pow j)).mono (by simp)

theorem paid : Paid η D d P F (moment w v 3) (moment w v 4) := by
  refine ⟨(fun i => p i 1), (fun i => tilt (p i)),
    ⟨H.pos, H.room, H.scale, H.mass, fun i => (H.tilt_pair i).left, ?_, ?_, ?_,
      (H.amount 3).mono (by simp), (H.amount 4).mono (by simp)⟩, ?_⟩
  · simpa only [moment, pow_zero, mul_one, Finset.sum_apply] using H.balance 1
  · simpa only [moment, pow_one, H.linear, Finset.sum_apply] using H.balance 3
  · simp only [moment, H.parabola, ← Finset.mul_sum, ← Finset.sum_apply]
    zprice [H.balance 0]
  · intro i
    rw [H.raised, ← mulVec_smul, gramVec]
    congr 1
    funext j
    rw [Pi.smul_apply, smul_eq_mul]
    fin_cases j
    · exact (mul_one _).symm
    · change -p i 0 = -(p i 1) * (tilt (p i)^2 / 2)
      linear_combination H.parabola i / 2
    · change p i 2 = _ * 0
      rw [H.axial, mul_zero]
    · change p i 3 = _ * -tilt (p i)
      rw [neg_mul_neg, H.linear]

end Matches

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Pole
