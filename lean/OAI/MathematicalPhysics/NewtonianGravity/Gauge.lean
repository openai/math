module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.SetLike.Basic

/-!
# Gauges

We use convex subrings of ordered fields to keep track of scales. Our motivating examples
are in non-standard analysis: in an ultrapower of ℝ, we always have the gauge of standard
boundedness (`⊥`). We can also coarsen this; for instance, for comparisons up to factors
F^o(1) for a given infinite F.

* `x ≼⟦g⟧ y`: `|x|` bounded above by `|y|` up to factors in gauge `g`
* `x ≺⟦g⟧ y`: strict (reverse comparison fails)
* `x ≍⟦g⟧ y`: comparable in both directions

Use `open scoped OAI.MathematicalPhysics.NewtonianGravity.Gauge` for notation.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A convex subring of an ordered field, specified via closure
under multiplication and solidity. -/
structure Gauge (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  carrier : Set K
  two_mem' : 2 ∈ carrier
  solid' : ∀ ⦃x y : K⦄, |x| ≤ |y| → y ∈ carrier → x ∈ carrier
  mul_mem' : ∀ ⦃x y : K⦄, x ∈ carrier → y ∈ carrier → x * y ∈ carrier

namespace Gauge

instance : SetLike (Gauge K) K where
  coe := carrier
  coe_injective a b h := by cases a; cases b; cases h; rfl

instance : PartialOrder (Gauge K) := .ofSetLike (Gauge K) K

variable {g g' : Gauge K} {x y z w : K}


theorem two_mem (g : Gauge K) : (2 : K) ∈ g := g.two_mem'

theorem solid (g : Gauge K) (hxy : |x| ≤ |y|) (hy : y ∈ g) : x ∈ g := g.solid' hxy hy

theorem mul_mem (g : Gauge K) (hx : x ∈ g) (hy : y ∈ g) : x * y ∈ g := g.mul_mem' hx hy

theorem abs_mem (g : Gauge K) (hx : x ∈ g) : |x| ∈ g := g.solid (abs_abs x).le hx

theorem zero_mem (g : Gauge K) : (0 : K) ∈ g :=
  g.solid (abs_zero.trans_le (abs_nonneg _)) g.two_mem

theorem one_mem (g : Gauge K) : (1 : K) ∈ g :=
  g.solid (abs_one.trans_le (one_le_two.trans (le_abs_self _))) g.two_mem

theorem add_mem (g : Gauge K) (hx : x ∈ g) (hy : y ∈ g) : x + y ∈ g := by
  have hm : max |x| |y| ∈ g :=
    (max_choice _ _).elim (fun h => h.symm ▸ g.abs_mem hx) (fun h => h.symm ▸ g.abs_mem hy)
  apply g.solid _ (g.mul_mem g.two_mem hm)
  rw [two_mul]
  exact (abs_add_le ..).trans ((add_le_add (le_max_left ..) (le_max_right ..)).trans
    (le_abs_self _))

theorem natCast_mem (g : Gauge K) (n : ℕ) : (n : K) ∈ g := by
  induction n <;> simp [g.zero_mem, g.add_mem, g.one_mem, *]


theorem compare (g g' : Gauge K) : g ≤ g' ∨ g' ≤ g := by
  by_cases h : ∃ x ∈ g, x ∉ g'
  · obtain ⟨x,hx,hx'⟩ := h
    exact Or.inr fun y hy => g.solid (le_of_not_ge fun h => hx' (g'.solid h hy)) hx
  exact Or.inl fun x hx => by_contradiction fun hx' => h ⟨x,hx,hx'⟩

instance : OrderBot (Gauge K) where
  bot := {
    carrier := {x | ∃ n : ℕ, |x| ≤ n}
    two_mem' := ⟨2, by rw [abs_of_pos zero_lt_two, Nat.cast_ofNat]⟩
    solid' := fun _ _ h ⟨n,h'⟩ => ⟨n,h.trans h'⟩
    mul_mem' := fun x y ⟨m,hx⟩ ⟨n,hy⟩ => ⟨m*n, by
      rw [Nat.cast_mul, abs_mul]
      exact mul_le_mul hx hy (abs_nonneg _) (Nat.cast_nonneg _)⟩
  }
  bot_le g := fun _ ⟨n,h⟩ => g.solid (h.trans (le_abs_self _)) (g.natCast_mem n)

theorem mem_bot : x ∈ (⊥ : Gauge K) ↔ ∃ n : ℕ, |x| ≤ n := Iff.rfl

/-- Comparison up to factors from a gauge. -/
def LE (g : Gauge K) (x y : K) : Prop := ∃ c ∈ g, |x| ≤ c * |y|

scoped notation:50 x " ≼⟦" g "⟧ " y:50 => Gauge.LE g x y

/-- Strict comparison. -/
def LT (g : Gauge K) (x y : K) : Prop := ¬ y ≼⟦g⟧ x

scoped notation:50 x " ≺⟦" g "⟧ " y:50 => Gauge.LT g x y

/-- Same order of magnitude. -/
def Eqv (g : Gauge K) (x y : K) : Prop := x ≼⟦g⟧ y ∧ y ≼⟦g⟧ x

scoped notation:50 x " ≍⟦" g "⟧ " y:50 => Gauge.Eqv g x y

theorem LE.bound (h : x ≼⟦g⟧ y) : ∃ c ∈ g, 0 ≤ c ∧ |x| ≤ c * |y| :=
  let ⟨c,hc,h⟩ := h
  ⟨|c|, g.abs_mem hc, abs_nonneg _,
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _))⟩

theorem of_abs_le (g : Gauge K) (h : |x| ≤ |y|) : x ≼⟦g⟧ y :=
  ⟨1, g.one_mem, h.trans_eq (one_mul _).symm⟩

theorem of_le (g : Gauge K) (hx : 0 ≤ x) (h : x ≤ y) : x ≼⟦g⟧ y :=
  g.of_abs_le ((abs_of_nonneg hx).trans_le (h.trans (le_abs_self _)))

theorem bot_le_iff : x ≼⟦⊥⟧ y ↔ ∃ n : ℕ, |x| ≤ n * |y| := by
  constructor
  · rintro ⟨c, ⟨n,hc⟩, h⟩
    exact ⟨n,h.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc) (abs_nonneg _))⟩
  · exact fun ⟨n,h⟩ => ⟨n, natCast_mem _ _, h⟩

theorem LT.abs_lt (h : x ≺⟦g⟧ y) : |x| < |y| :=
  lt_of_not_ge fun h' => h (g.of_abs_le h')

theorem LT.le (h : x ≺⟦g⟧ y) : x ≼⟦g⟧ y := g.of_abs_le h.abs_lt.le

theorem LT.not_ge (h : x ≺⟦g⟧ y) : ¬ y ≼⟦g⟧ x := h

theorem not_lt : ¬ y ≺⟦g⟧ x ↔ x ≼⟦g⟧ y := not_not

theorem not_le : ¬ y ≼⟦g⟧ x ↔ x ≺⟦g⟧ y := Iff.rfl

@[refl] theorem LE.refl (g : Gauge K) (x : K) : x ≼⟦g⟧ x := g.of_abs_le le_rfl

@[refl] theorem Eqv.refl (g : Gauge K) (x : K) : x ≍⟦g⟧ x := ⟨.refl .., .refl ..⟩

theorem Eqv.symm (h : x ≍⟦g⟧ y) : y ≍⟦g⟧ x := ⟨h.2, h.1⟩

theorem LE.mono (h : x ≼⟦g⟧ y) (hg : g ≤ g') : x ≼⟦g'⟧ y :=
  let ⟨c,hc,h⟩ := h
  ⟨c, hg hc, h⟩

theorem Eqv.mono (h : x ≍⟦g⟧ y) (hg : g ≤ g') : x ≍⟦g'⟧ y :=
  ⟨h.1.mono hg, h.2.mono hg⟩

theorem LT.mono (h : x ≺⟦g⟧ y) (hg : g' ≤ g) : x ≺⟦g'⟧ y :=
  fun hc => h (hc.mono hg)

theorem LE.trans (h : x ≼⟦g⟧ y) (h' : y ≼⟦g⟧ z) : x ≼⟦g⟧ z := by
  obtain ⟨a,ha,ha',ha''⟩ := h.bound
  obtain ⟨b,hb,hb''⟩ := h'
  refine ⟨a*b, g.mul_mem ha hb, ha''.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb'' ha'

theorem Eqv.trans (h : x ≍⟦g⟧ y) (h' : y ≍⟦g⟧ z) : x ≍⟦g⟧ z :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem LT.trans_le (h : x ≺⟦g⟧ y) (h' : y ≼⟦g⟧ z) : x ≺⟦g⟧ z :=
  fun hc => h (h'.trans hc)

theorem LE.trans_lt (h : x ≼⟦g⟧ y) (h' : y ≺⟦g⟧ z) : x ≺⟦g⟧ z :=
  fun hc => h' (hc.trans h)

theorem LT.trans (h : x ≺⟦g⟧ y) (h' : y ≺⟦g⟧ z) : x ≺⟦g⟧ z := h.trans_le h'.le

theorem le_or_gt (g : Gauge K) (x y : K) : x ≼⟦g⟧ y ∨ y ≺⟦g⟧ x := em _

theorem trichotomy (g : Gauge K) (x y : K) :
    x ≺⟦g⟧ y ∨ x ≍⟦g⟧ y ∨ y ≺⟦g⟧ x :=
  (g.le_or_gt y x).symm.imp_right fun h => (g.le_or_gt x y).imp_left (⟨·,h⟩)

theorem zero_le (g : Gauge K) (x : K) : 0 ≼⟦g⟧ x :=
  g.of_abs_le (abs_zero.trans_le (abs_nonneg _))

theorem le_zero : x ≼⟦g⟧ 0 ↔ x = 0 := by
  constructor
  · rintro ⟨_, _, h⟩
    rwa [abs_zero, mul_zero, abs_nonpos_iff] at h
  · rintro rfl; exact g.zero_le _

theorem LE.ne_zero (h : x ≼⟦g⟧ y) (hx : x ≠ 0) : y ≠ 0 := by
  rintro rfl
  exact hx (le_zero.mp h)

theorem LT.ne_zero (h : x ≺⟦g⟧ y) : y ≠ 0 := by
  rintro rfl
  exact h (g.zero_le _)

theorem LE.mul (h : x ≼⟦g⟧ y) (h' : z ≼⟦g⟧ w) : x*z ≼⟦g⟧ y*w := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,h'⟩ := h'
  refine ⟨a*b, g.mul_mem ha hb, ?_⟩
  rw [abs_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

theorem le_one : x ≼⟦g⟧ 1 ↔ x ∈ g := by
  simp only [LE, abs_one, mul_one]
  exact ⟨fun ⟨_, hc, h⟩ => g.solid (h.trans (le_abs_self _)) hc,
    fun h => ⟨_,g.abs_mem h,le_rfl⟩⟩

theorem LE.add (h : x ≼⟦g⟧ z) (h' : y ≼⟦g⟧ z) : x+y ≼⟦g⟧ z :=
  let ⟨a,ha,h⟩ := h
  let ⟨b,hb,h'⟩ := h'
  ⟨a+b, g.add_mem ha hb, (abs_add_le ..).trans ((add_le_add h h').trans_eq (add_mul ..).symm)⟩

theorem add_le_max (g : Gauge K) (x y : K) : x+y ≼⟦g⟧ x ∨ x+y ≼⟦g⟧ y := by
  rcases g.le_or_gt y x with h|h
  · exact Or.inl ((LE.refl g x).add h)
  · exact Or.inr (h.le.add (LE.refl g y))

theorem LT.add (h : x ≺⟦g⟧ z) (h' : y ≺⟦g⟧ z) : x+y ≺⟦g⟧ z :=
  (g.add_le_max x y).elim (·.trans_lt h) (·.trans_lt h')

theorem mul_le_mul_iff_left (hz : z ≠ 0) : x*z ≼⟦g⟧ y*z ↔ x ≼⟦g⟧ y := by
  constructor
  · rintro ⟨c,hc,h⟩
    rw [abs_mul, abs_mul, ← mul_assoc] at h
    exact ⟨c,hc,le_of_mul_le_mul_right h (abs_pos.mpr hz)⟩
  · exact fun h => h.mul (.refl ..)

theorem le_iff_div_mem (hy : y ≠ 0) : x ≼⟦g⟧ y ↔ x/y ∈ g := by
  rw [← le_one, ← mul_le_mul_iff_left (x := x/y) hy, div_mul_cancel₀ _ hy, one_mul]

theorem LT.mul_le (h : x ≺⟦g⟧ y) (h' : z ≼⟦g⟧ w) (hw : w ≠ 0) :
    x*z ≺⟦g⟧ y*w := by
  apply ((LE.refl g x).mul h').trans_lt
  exact fun hc => h ((mul_le_mul_iff_left hw).mp hc)

theorem LE.mul_lt (h : x ≼⟦g⟧ y) (h' : z ≺⟦g⟧ w) (hy : y ≠ 0) :
    x*z ≺⟦g⟧ y*w := by
  rw [mul_comm, mul_comm y]
  exact h'.mul_le h hy

theorem LT.mul (h : x ≺⟦g⟧ y) (h' : z ≺⟦g⟧ w) : x*z ≺⟦g⟧ y*w :=
  h.mul_le h'.le h'.ne_zero

instance : Trans g.LE g.LE g.LE := ⟨LE.trans⟩
instance : Trans g.Eqv g.Eqv g.Eqv := ⟨Eqv.trans⟩
instance : Trans g.LT g.LT g.LT := ⟨LT.trans⟩
instance : Trans g.LT g.LE g.LT := ⟨LT.trans_le⟩
instance : Trans g.LE g.LT g.LT := ⟨LE.trans_lt⟩

/-- An exponential scale; allows writing rational powers. -/
structure Scale (K : Type*) [Field K] [LinearOrder K] where
  toFun : ℚ → K
  pos : ∀ q, 0 < toFun q
  zero : toFun 0 = 1
  add : ∀ q r, toFun (q+r) = toFun q * toFun r

instance : CoeFun (Scale K) (fun _ => ℚ → K) := ⟨Scale.toFun⟩

end Gauge
end OAI.MathematicalPhysics.NewtonianGravity
