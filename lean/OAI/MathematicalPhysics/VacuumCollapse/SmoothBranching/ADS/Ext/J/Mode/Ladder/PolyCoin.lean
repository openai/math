module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage.Valid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Twig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldCharacter

/-!
# Joint oscillator calculus: the coefficient ring

Beginning of the ladder calculation. We must compare answers of
the isolated-angle solver across oscillator parameters (polynomial
approximation). We must also compute the leading symbols of isolated
variations, for certain Jacobi proxies on the plane. We do both with
one calculus: alongside the quantum wave we carry a classical symbol
on phase space, following it even through turning points.

Here we set up some parameters and the ring of scalar coefficients
with their prices and degree bookkeeping. They are polynomials in the
pitch, energy, inverse charge and (in the polynomial approximation
application) charge. In "tight" applications the last variable is
forbidden, and we also control prices. We call the coefficients
"coins" (think of their quantum and classical evaluations as two
faces).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Det
open scoped Matrix ComplexConjugate

variable [Zoom]

/-- A sign. -/
def UnitSign (a : K) : Prop := a = 1 ∨ a = -1

namespace UnitSign

variable {a : K}

theorem one : UnitSign 1 := .inl rfl

theorem neg (h : UnitSign a) : UnitSign (-a) := by
  rcases h with rfl | rfl
  · exact .inr rfl
  · rw [neg_neg]
    exact one

theorem sq (h : UnitSign a) : a ^ 2 = 1 := by
  rcases h with rfl | rfl <;> simp

theorem complex_sq (h : UnitSign a) : (a : KC) ^ 2 = 1 := by
  rcases h with rfl | rfl <;> simp

theorem price (h : UnitSign a) : Price 0 a := by
  rcases h with rfl | rfl
  · exact .one
  · exact .neg .one

theorem int (h : UnitSign a) : IntK a := by
  rcases h with rfl | rfl
  · exact .one
  · exact .neg .one

theorem cases (h : UnitSign a) {b : K} (h' : UnitSign b) :
    b = a ∨ b = -a := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

theorem mul (h : UnitSign a) {b : K} (h' : UnitSign b) : UnitSign (a * b) := by
  rcases h with rfl | rfl
  · simpa using h'
  · simpa using h'.neg

end UnitSign

/-- Coordinates for the coefficient calculus: pitch, energy,
inverse charge, charge. -/
abbrev Knobs := Fin 4 → K

variable [Request] [Design] [Forecast]

structure Setup where
  s : Stage
  valid : s.Valid
  ε : K
  σ : K
  sign : UnitSign ε
  spin : UnitSign σ
  tight : Prop

/-- Range of reed parameters on which we want a joint formula. -/
structure Row (g : Setup) where
  r : Reed
  test : g.s.TestReed r
  spin : r.spin = g.σ
  sign : |r.q| = g.ε * r.q

variable {g : Setup}

namespace Row

variable (r : Row g)

abbrev q := r.r.q
abbrev y := r.r.B / r.q
abbrev l := r.r.level
abbrev note := g.s.baseNote r.r

theorem tuned : g.s.Tuned r.note := r.test
theorem valid : r.note.Valid := r.tuned.valid
theorem int : IntK r.l := r.valid.int
theorem nonneg : 0 ≤ r.l := r.valid.nonneg

theorem low : Low 0 r.q := r.tuned.audible.low
theorem ne : r.q ≠ 0 := r.low.ne_zero
theorem cne : (r.q : KC) ≠ 0 := by simpa using r.ne

theorem abs_eq : |r.q| = g.ε * r.q := r.sign

theorem sign_abs : g.ε * |r.q| = r.q := by
  rw [r.abs_eq, ← mul_assoc, ← sq, g.sign.sq, one_mul]

theorem sign_inv : g.ε / r.q = |r.q|⁻¹ := by
  have h := r.ne
  field_simp
  exact r.sign_abs

def energy : K := (2 * r.l + 1) / |r.q|

theorem energy_eq : r.energy = (2 * r.l + 1) * g.ε / r.q := by
  rw [mul_div_assoc, r.sign_inv]
  exact div_eq_mul_inv _ _

/-- Quantum parameters. -/
def desk : Knobs := ![r.y, r.energy, r.q⁻¹, r.q]

end Row

namespace Setup

abbrev w (g : Setup) := leafRate g.s

theorem w_nonneg (g : Setup) : 0 ≤ g.w := by
  eprice [g.s.weight_pos]

/-- Price for constants of grade d. -/
def fee (g : Setup) (d : ℕ) := -(d * g.w)

theorem fee_zero (g : Setup) : g.fee 0 = 0 := by simp [fee]

theorem fee_add (g : Setup) (d e : ℕ) : g.fee (d + e) = g.fee d + g.fee e := by
  simp only [fee, Nat.cast_add, add_mul, neg_add]

theorem fee_one (g : Setup) : g.fee 1 = -g.w := by simp [fee]

theorem fee_anti (g : Setup) : Antitone g.fee :=
  fun _ _ h => neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) g.w_nonneg)

theorem fee_nonpos (g : Setup) (d : ℕ) : g.fee d ≤ 0 :=
  (g.fee_anti (Nat.zero_le d)).trans_eq g.fee_zero

end Setup

inductive Coin (g : Setup) : ℕ → (Knobs → KC) → Prop where
  | const {d : ℕ} {b : KC} (h : g.tight → Price (g.fee d) b) : Coin g d (fun _ => b)
  | coord (i : Fin 4) (h : g.tight → i ≠ 3) : Coin g 1 (fun p => (p i : KC))
  | add {d c c'} : Coin g d c → Coin g d c' → Coin g d (fun p => c p + c' p)
  | mul {d e c c'} : Coin g d c → Coin g e c' → Coin g (d + e) (fun p => c p * c' p)

namespace Coin
open scoped DPrice

variable {d e : ℕ} {c c' : Knobs → KC}

theorem const₀ {b : KC} (h : Price 0 b) : Coin g d (fun _ => b) :=
  .const fun _ => h.mono (g.fee_nonpos _)

theorem zero : Coin g d (fun _ => 0) := .const₀ .zero
theorem one : Coin g d (fun _ => 1) := .const₀ .one

theorem cong (h : Coin g d c) (e : ∀ p, c p = c' p) : Coin g d c' :=
  funext e ▸ h

theorem mono (h : Coin g d c) (le : d ≤ e) : Coin g e c := by
  rw [← Nat.add_sub_of_le le]
  exact (h.mul one).cong fun _ => mul_one _

theorem mul_const₀ (h : Coin g d c) {b} (hb : Price 0 b) :
    Coin g d (fun p => c p * b) :=
  h.mul (e := 0) (.const₀ hb)

theorem neg (h : Coin g d c) : Coin g d (fun p => -c p) :=
  (h.mul_const₀ (.neg .one)).cong fun _ => mul_neg_one _

theorem sub (h : Coin g d c) (h' : Coin g d c') :
    Coin g d (fun p => c p - c' p) :=
  (h.add h'.neg).cong fun _ => (sub_eq_add_neg ..).symm

theorem star (h : Coin g d c) : Coin g d (fun p => conj (c p)) := by
  induction h with
  | const h => exact .const fun t => (h t).conj
  | coord i hi => simpa using (coord i hi)
  | add _ _ ih ih' => exact (ih.add ih').cong fun _ => (map_add ..).symm
  | mul _ _ ih ih' => exact (ih.mul ih').cong fun _ => (map_mul ..).symm

theorem re (h : Coin g d c) : Coin g d (fun p => ((c p).re : KC)) := by
  have h2 : Price 0 (2 : KC)⁻¹ := by dprice []
  refine ((h.add h.star).mul_const₀ h2).cong fun p => ?_
  rw [← div_eq_mul_inv, div_eq_iff (by norm_num : (2 : KC) ≠ 0)]
  ext <;> simp [mul_two]

theorem pitch : Coin g 1 (fun p => (p 0 : KC)) := .coord _ fun _ => by decide
theorem energy : Coin g 1 (fun p => (p 1 : KC)) := .coord _ fun _ => by decide
theorem inv : Coin g 1 (fun p => (p 2 : KC)) := .coord _ fun _ => by decide
theorem charge (h : ¬g.tight) : Coin g 1 (fun p => (p 3 : KC)) :=
  .coord _ fun t => False.elim (h t)

theorem price (h : Coin g d c) (t : g.tight) {p : Knobs}
    (hp : ∀ i, i ≠ 3 → Price 0 (p i)) : Price (g.fee d) (c p) := by
  induction h with
  | const h => exact h t
  | coord i h => exact (hp i (h t)).ofK.mono (g.fee_nonpos _)
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' =>
    rw [g.fee_add]
    exact ih.mul ih'

theorem lip (h : Coin g d c) (t : g.tight) {p p' : Knobs} {v : ℝ}
    (hp : ∀ i, i ≠ 3 → Price 0 (p i)) (hp' : ∀ i, i ≠ 3 → Price 0 (p' i))
    (hv : ∀ i, i ≠ 3 → Price v (p i - p' i)) :
    Price (v + g.fee d) (c p - c p') := by
  induction h with
  | const _ => simp
  | coord i h =>
    rw [← KC.ofK_sub]
    exact (hv i (h t)).ofK.mono (add_le_of_nonpos_right (g.fee_nonpos _))
  | add _ _ ih ih' =>
    rw [add_sub_add_comm]
    exact ih.add ih'
  | @mul d e f g h h' ih ih' =>
    rw [Setup.fee_add]
    rw [show f p * g p - f p' * g p' = f p * (g p - g p') + (f p - f p') * g p' by ring]
    exact ((h.price t hp |>.mul ih').mono (le_of_eq (by ring))).add
          ((ih.mul (h'.price t hp')).mono (le_of_eq (by ring)))

theorem lowDegree (h : Coin g d c) {f : K → Knobs} {D : ℕ} (hf : LowDegree D f) :
    LowDegree (d * D) (fun x => c (f x)) := by
  induction h with
  | const h => exact .const _
  | coord i _ =>
    rw [one_mul]
    exact (hf.apply i).map (Algebra.linearMap K KC)
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => rw [add_mul]; exact ih.mul ih'

theorem lifts (h : Coin g d c) : Lifts c := by
  induction h with
  | const h => exact .const _
  | coord i _ => exact (.ofK (LiftsOn.id.apply i))
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'

theorem hol (h : Coin g d c) : Hol c Set.univ := by
  induction h with
  | const h => exact .const _
  | coord i _ => exact fun _ ha _ => .ofK (ha.apply i)
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'

/-! ## Polynomial evaluation -/

open MvPolynomial

private def RealPoly {g : Setup} (d : ℕ) (f : Row g → K) : Prop :=
  ∃ p : MvPolynomial (Fin 4) K, p.totalDegree ≤ d ∧
    ∀ r, eval r.r.args p = f r

namespace RealPoly

variable {f f' : Row g → K}

private theorem const (b : K) : RealPoly d (fun _ : Row g => b) :=
  ⟨C b, by simp, by simp⟩

private theorem cong (h : RealPoly d f) (e : ∀ r, f r = f' r) :
    RealPoly d f' :=
  funext e ▸ h

private theorem arg (i : Fin 4) (hd : 1 ≤ d) : RealPoly d (fun r : Row g => r.r.args i) :=
  ⟨X i, by simpa [totalDegree_X], by simp⟩

private theorem add (h : RealPoly d f) (h' : RealPoly d f') :
    RealPoly d (fun r => f r + f' r) := by
  obtain ⟨p, hp, rp⟩ := h
  obtain ⟨q, hq, rq⟩ := h'
  refine ⟨p + q, (totalDegree_add ..).trans (max_le hp hq), fun r => ?_⟩
  rw [map_add, rp, rq]

private theorem sub (h : RealPoly d f) (h' : RealPoly d f') :
    RealPoly d (fun r => f r - f' r) := by
  obtain ⟨p, hp, rp⟩ := h
  obtain ⟨q, hq, rq⟩ := h'
  refine ⟨p - q, (totalDegree_sub ..).trans (max_le hp hq), fun r => ?_⟩
  rw [map_sub, rp, rq]

private theorem mul (h : RealPoly d f) (h' : RealPoly e f') :
    RealPoly (d + e) (fun r => f r * f' r) := by
  obtain ⟨p, hp, rp⟩ := h
  obtain ⟨q, hq, rq⟩ := h'
  refine ⟨p * q, (totalDegree_mul ..).trans (add_le_add hp hq), fun r => ?_⟩
  rw [map_mul, rp, rq]

private theorem desk (i : Fin 4) : RealPoly 2 (fun r : Row g => r.desk i) := by
  have a := fun j => arg (g := g) j (le_refl 1)
  fin_cases i
  · exact ((a 2).mul (a 1)).cong fun _ => (div_eq_mul_inv ..).symm
  · have m : RealPoly 1 (fun r : Row g => 2 * r.l + 1) :=
      ((const (d := 0) 2).mul (a 3)).add (const 1)
    refine ((m.mul (const (d := 0) g.ε)).mul (a 1)).cong fun r => ?_
    exact (r.energy_eq.trans (div_eq_mul_inv ..)).symm
  · exact arg 1 (by decide)
  · exact arg 0 (by decide)

end RealPoly

private theorem realPoly (h : Coin g d c) :
    RealPoly (2 * d) (fun r : Row g => (c r.desk).re) ∧
    RealPoly (2 * d) (fun r : Row g => (c r.desk).im) := by
  induction h with
  | const _ => exact ⟨.const _, .const _⟩
  | coord i _ =>
    simp only [KC.ofK_re, KC.ofK_im]
    exact ⟨.desk i, .const 0⟩
  | add _ _ ih ih' =>
    simp only [KC.add_re, KC.add_im]
    exact ⟨ih.1.add ih'.1, ih.2.add ih'.2⟩
  | mul _ _ ih ih' =>
    rw [mul_add]
    simp only [KC.mul_re, KC.mul_im]
    exact ⟨(ih.1.mul ih'.1).sub (ih.2.mul ih'.2),
      (ih.1.mul ih'.2).add (ih.2.mul ih'.1)⟩

theorem polynomial_re (h : Coin g d c) :
    ∃ p : MvPolynomial (Fin 4) K, p.totalDegree ≤ 2 * d ∧
      ∀ r : Row g, eval r.r.args p = (c r.desk).re :=
  h.realPoly.1

private theorem cast_poly {f : Row g → K} (h : RealPoly d f) :
    ∃ p : MvPolynomial (Fin 4) KC, p.totalDegree ≤ d ∧
      ∀ r, eval (fun i => (r.r.args i : KC)) p = (f r : KC) := by
  obtain ⟨p, hp, rp⟩ := h
  refine ⟨MvPolynomial.map (algebraMap K KC) p, ?_, fun r => ?_⟩
  · unfold totalDegree at *
    rw [support_map_of_injective _ (algebraMap K KC).injective]
    exact hp
  · rw [← rp]
    exact (map_eval (algebraMap K KC) r.r.args p).symm

theorem polynomial (h : Coin g d c) :
    ∃ p : MvPolynomial (Fin 4) KC, p.totalDegree ≤ 2 * d ∧
      ∀ r : Row g, eval (fun i => (r.r.args i : KC)) p = c r.desk := by
  obtain ⟨p, hp, rp⟩ := cast_poly h.realPoly.1
  obtain ⟨q, hq, rq⟩ := cast_poly h.realPoly.2
  refine ⟨p + q * C KC.I, (totalDegree_add ..).trans (max_le hp ?_), fun r => ?_⟩
  · exact (totalDegree_mul ..).trans (by simpa)
  · rw [map_add, map_mul, rp, rq, eval_C, KC.re_add_im]

end Coin

/-! ## Quantum-only coefficients -/

def Cash (g : Setup) (d : ℕ) (f : Row g → KC) : Prop :=
  ∃ c, Coin g d c ∧ ∀ r, c r.desk = f r

theorem Coin.cash {d : ℕ} {c} (h : Coin g d c) :
    Cash g d (fun r => c r.desk) :=
  ⟨_, h, fun _ => rfl⟩

namespace Cash

variable {d e : ℕ} {f f' : Row g → KC}

theorem cong (h : Cash g d f) (he : ∀ r, f r = f' r) : Cash g d f' :=
  funext he ▸ h

theorem mono (h : Cash g d f) (hle : d ≤ e) : Cash g e f :=
  let ⟨_, c, r⟩ := h; ⟨_, c.mono hle, r⟩

theorem pitch : Cash g 1 (fun r => r.y) := Coin.pitch.cash
theorem energy : Cash g 1 (fun r => r.energy) := Coin.energy.cash
theorem inv : Cash g 1 (fun r => (r.q⁻¹ : K)) := Coin.inv.cash
theorem charge (t : ¬g.tight) : Cash g 1 (fun r => r.q) := (Coin.charge t).cash

theorem const {b : KC} (h : g.tight → Price (g.fee d) b) : Cash g d (fun _ => b) :=
  (Coin.const h).cash

theorem const₀ {b : KC} (h : Price 0 b) : Cash g d (fun _ => b) := (Coin.const₀ h).cash

theorem const' (t : ¬g.tight) (b : KC) : Cash g d (fun _ => b) :=
  .const fun ht => False.elim (t ht)

theorem zero : Cash g d (fun _ => 0) := .const₀ .zero
theorem one : Cash g d (fun _ => 1) := .const₀ .one

theorem neg (h : Cash g d f) : Cash g d (fun r => -(f r)) := by
  obtain ⟨_, c, e⟩ := h
  exact ⟨_, c.neg, fun _ => by rw [e]⟩

theorem star (h : Cash g d f) : Cash g d (fun r => conj (f r)) := by
  obtain ⟨_, c, e⟩ := h
  exact ⟨_, c.star, fun _ => by rw [e]⟩

theorem re (h : Cash g d f) : Cash g d (fun r => ((f r).re : KC)) := by
  obtain ⟨_, c, e⟩ := h
  exact ⟨_, c.re, fun _ => by rw [e]⟩

theorem add (h : Cash g d f) (h' : Cash g d f') :
    Cash g d (fun r => f r + f' r) := by
  obtain ⟨_, c, e⟩ := h
  obtain ⟨_, c', e'⟩ := h'
  exact ⟨_, c.add c', fun _ => by rw [e, e']⟩

theorem sub (h : Cash g d f) (h' : Cash g d f') :
    Cash g d (fun r => f r - f' r) := by
  obtain ⟨_, c, e⟩ := h
  obtain ⟨_, c', e'⟩ := h'
  exact ⟨_, c.sub c', fun _ => by rw [e, e']⟩

theorem mul (h : Cash g d f) (h' : Cash g e f') :
    Cash g (d + e) (fun r => f r * f' r) := by
  obtain ⟨_, c, e⟩ := h
  obtain ⟨_, c', e'⟩ := h'
  exact ⟨_, c.mul c', fun _ => by rw [e, e']⟩

theorem sum {ι : Type*} {s : Finset ι} {f : Row g → ι → KC}
    (h : ∀ i ∈ s, Cash g d (fun r => f r i)) :
    Cash g d (fun r => ∑ i ∈ s, f r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (g := g) (d := d))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Cash

end

/-! ## Ladder weights

The quantum basis of shift m will use level l−ε m (ε the sign of
charge), with weight the product of normalized ladder factors along
the straight path from 0 to m. The weight itself need not be
polynomial. Its square is, and the ladder action on this
_normalization of the basis_ will also have polynomial coefficients.

There is no boundary correction to these rules even at low levels:
the first edge past the bottom has zero factor.
-/

open ZoomCalc
open scoped ComplexConjugate

abbrev Step (a : ℤ) := a = 1 ∨ a = -1
abbrev Outward (m a : ℤ) := (m + a).natAbs = m.natAbs + 1

variable {m a : ℤ}

theorem Step.neg (ha : Step a) : Step (-a) := by unfold Step at *; omega

theorem Step.back (ha : Step a) (he : ¬Outward m a) : Outward (m + a) (-a) := by
  unfold Step at ha
  unfold Outward at *
  omega

theorem Step.bound (ha : Step a) : (m + a).natAbs ≤ m.natAbs + 1 := by
  unfold Step at ha
  omega

theorem outward_induction {P : ℤ → Prop} (zero : P 0)
    (step : ∀ m a, Step a → Outward m a → P m → P (m + a)) (m : ℤ) : P m := by
  induction m using Int.induction_on with
  | zero => exact zero
  | succ i hi => exact step _ _ (.inl rfl) (by unfold Outward; omega) hi
  | pred i hi =>
    rw [sub_eq_add_neg]
    exact step _ _ (.inr rfl) (by unfold Outward; omega) hi

section

variable {A : Type} (z : A) (f : ℤ → ℤ → A → A)

def outwardRec (m : ℤ) : A :=
  Int.inductionOn' (motive := fun _ => A) m 0 z (fun i _ => f i 1) (fun i _ => f i (-1))

theorem outwardRec_zero : outwardRec z f 0 = z :=
  Int.inductionOn'_self

theorem outwardRec_add (ha : Step a) (he : Outward m a) :
    outwardRec z f (m + a) = f m a (outwardRec z f m) := by
  unfold outwardRec
  unfold Outward at he
  rcases ha with rfl | rfl
  · rw [Int.inductionOn'_add_one (by omega : 0 ≤ m)]
  · rw [← sub_eq_add_neg, Int.inductionOn'_sub_one (by omega : m ≤ 0)]

end

variable [Zoom]

theorem Step.sign (ha : Step a) : UnitSign (a : K) := by
  unfold UnitSign
  exact_mod_cast ha

/-- Square of the radial factor on the edge m to m+a,
when the levels are playing. -/
def radicand (m a : ℤ) (p : Knobs) : K :=
  p 1 - (2 * m + a : ℤ) * p 2

theorem radicand_back (p : Knobs) : radicand (m + a) (-a) p = radicand m a p := by
  unfold radicand
  rw [show 2 * (m + a) + -a = 2 * m + a by ring]

/-- Ladder coefficient in our normalization. -/
def along (m a : ℤ) (p : Knobs) : K :=
  if Outward m a then 1 else radicand m a p

variable [Request] [Design] [Forecast] {g : Setup}

theorem radicand_coin : Coin g 1 (fun p => (radicand m a p : KC)) := by
  unfold radicand
  simp only [KC.ofK_sub, KC.ofK_mul, KC.ofK_intCast]
  exact Coin.energy.sub ((Coin.const₀ (d := 0) (.intCast _)).mul Coin.inv)

theorem along_coin : Coin g 1 (fun p => (along m a p : KC)) := by
  unfold along
  split
  · simp only [KC.ofK_one]
    exact .one
  · exact radicand_coin

namespace Row

variable (r : Row g)

def height (m : ℤ) : K := r.l - g.ε * m

theorem height_zero : r.height 0 = r.l := by simp [height]

theorem height_int (m : ℤ) : IntK (r.height m) :=
  r.int.sub (g.sign.int.mul (.intCast _))

theorem height_add : r.height (m + a) = r.height m - g.ε * a := by
  simp only [height, Int.cast_add]; ring

theorem height_inj : Function.Injective r.height := by
  have h : g.ε ≠ 0 := by
    rcases g.sign with h | h <;> simp [h]
  intro m n e
  exact_mod_cast mul_left_cancel₀ h (sub_right_injective e)

theorem radicand_eq :
    radicand m a r.desk = (2 * r.height m + 1 - g.ε * a) / |r.q| := by
  change r.energy - _ * r.q⁻¹ = _
  rw [show r.q⁻¹ = g.ε / |r.q| by
    have h := r.ne
    field_simp
    rw [r.abs_eq, mul_comm]]
  unfold energy height
  push_cast
  ring

theorem radicand_nonneg (ha : Step a) (hh : 0 ≤ r.height m) :
    0 ≤ radicand m a r.desk := by
  rw [r.radicand_eq]
  refine div_nonneg ?_ (abs_nonneg _)
  rcases g.sign.mul ha.sign with h | h <;> rw [h] <;> linarith

def factor (m a : ℤ) : K := K.sqrt (radicand m a r.desk)

theorem factor_sq (ha : Step a) (hh : 0 ≤ r.height m) :
    r.factor m a ^ 2 = radicand m a r.desk :=
  K.sq_sqrt (r.radicand_nonneg ha hh)

def weight : ℤ → K :=
  outwardRec 1 (fun m a w => w * r.factor m a)

theorem weight_zero : r.weight 0 = 1 := outwardRec_zero ..

theorem weight_out (ha : Step a) (he : Outward m a) :
    r.weight (m + a) = r.weight m * r.factor m a :=
  outwardRec_add 1 _ ha he

theorem height_nonneg (hne : r.weight m ≠ 0) : 0 ≤ r.height m := by
  induction m using outward_induction with
  | zero => rw [r.height_zero]; exact r.nonneg
  | step m a ha he ih =>
    rw [r.weight_out ha he, mul_ne_zero_iff] at hne
    have hh := ih hne.1
    rw [r.height_add]
    rcases g.sign.mul ha.sign with h | h <;> rw [h]
    · have ht : 0 < r.height m := by
        refine lt_of_le_of_ne hh fun e => hne.2 ?_
        unfold factor
        rw [r.radicand_eq, h, ← e]
        simp
      exact sub_nonneg.mpr (by simpa using IntK.zero.add_one_le (r.height_int _) ht)
    · linarith

theorem weight_factor_sq (ha : Step a) :
    r.weight m * r.factor m a ^ 2 = r.weight m * radicand m a r.desk := by
  by_cases h : r.weight m = 0
  · simp [h]
  · rw [r.factor_sq ha (r.height_nonneg h)]

theorem weight_mul (ha : Step a) :
    r.weight m * r.factor m a = along m a r.desk * r.weight (m + a) := by
  unfold along
  split
  next he => rw [one_mul, r.weight_out ha he]
  next he =>
    have hb := ha.back he
    have hr := r.weight_out ha.neg hb
    rw [add_neg_cancel_right] at hr
    have e : r.factor m a = r.factor (m + a) (-a) := by
      unfold factor
      rw [radicand_back]
    rw [hr, e, mul_assoc, ← sq, r.weight_factor_sq ha.neg, radicand_back, mul_comm]

theorem cash_sq_weight :
    Cash g m.natAbs (fun r => (r.weight m : KC) ^ 2) := by
  induction m using outward_induction with
  | zero =>
    simp only [weight_zero, KC.ofK_one, one_pow]
    exact .one
  | step m a ha he ih =>
    rw [he]
    refine (ih.mul (radicand_coin (m := m) (a := a)).cash).cong fun r => ?_
    rw [← KC.ofK_pow, ← KC.ofK_mul, ← KC.ofK_pow]
    congr 1
    rw [r.weight_out ha he, mul_pow, sq (r.weight _),
      mul_assoc, ← r.weight_factor_sq ha, ← mul_assoc]

theorem weight_scale {r' : Row g} (h : r'.l = r.l) (m : ℤ) :
    r.weight m = K.sqrt (|r'.q| / |r.q|) ^ m.natAbs * r'.weight m := by
  induction m using outward_induction with
  | zero => simp [weight_zero]
  | step m a ha he ih =>
    have e' : radicand m a r.desk = |r'.q| / |r.q| * radicand m a r'.desk := by
      rw [r.radicand_eq, r'.radicand_eq]
      simp only [height, h]
      have := r.ne
      have := r'.ne
      field_simp
    have e : r.factor m a = K.sqrt (|r'.q| / |r.q|) * r'.factor m a := by
      unfold factor
      rw [e', K.sqrt_mul (by positivity)]
    rw [he, pow_succ, r.weight_out ha he, r'.weight_out ha he, ih, e]
    ring

end Row

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
