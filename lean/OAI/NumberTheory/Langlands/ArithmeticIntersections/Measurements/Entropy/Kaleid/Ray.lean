module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Sharp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Rack

/-!
# Measuring displacement

At a fixed pixel (positive total mark v), we pair a ring element
against the tilted ray of slope u. Imagine we are in the product
of binned inputs. Its actual distinct axial fractions are f,
versus nominal values b. A bin at X contributes
`(X-u)*f` (up to bin error μ) to the horizontal offset
(horizontal coordinate minus u times axial, divided by v).

We focus on the last argument with slots s still separate.
It has a *nominal* offset (total nominal data minus the nominal
contribution of the slots). `Lift` says it exhibits a lower bound
for deviation of its offset from nominal, in direction σ.
`focus` is the slope where its nominal offset is zero.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

lemma turn_law_raw (σ : Bool) (x : ℝ) : sg σ * x ≤ |x| := by
  simpa using le_abs_self (sg σ*x)

def turn (σ : Bool) (x : ℝ) : Bool := decide (0 ≤ sg σ * x)

@[simp] lemma sg_pos : sg true = 1 := rfl
@[simp] lemma sg_neg : sg false = -1 := rfl

lemma turn_law (σ : Bool) (x : ℝ) : sg σ * x = |x| * sg (turn σ x) := by
  unfold turn
  by_cases h : 0 ≤ sg σ*x
  · simpa [h] using ((abs_of_nonneg h).symm)
  · have := (abs_of_neg (not_le.mp h)).symm
    rw [abs_mul,abs_sg,one_mul] at this
    simp [h]
    exact neg_eq_iff_eq_neg.mp this

lemma turn_same (σ : Bool) {x y : ℝ} (h : |x-y| < |x|) :
    turn σ x = turn σ y := by
  have k : |sg σ*x-sg σ*y| < |sg σ*x| := by rw [← mul_sub]; simpa
  have : (0 ≤ sg σ*x) ↔ (0 ≤ sg σ*y) := by
    rcases lt_abs.mp k with l|l
    · obtain ⟨a,b⟩ := abs_lt.mp l; constructor <;> intro <;> linarith
    · obtain ⟨a,b⟩ := abs_lt.mp l; constructor <;> intro <;> linarith
  simp [turn,this]

/-! ## Ray bounds -/

variable {c : Pixel}

/-- Lower bound for signed horizontal offset from slope u. -/
def Shift (c : Pixel) (i σ u a) (x : Air c.D) :=
  Bound i (ray c.D u σ) (-(a*c.v)) x

namespace Shift

variable {i : Chart} {σ : Bool} {u a b : ℝ} {x y : Air c.D}

lemma mono (h : Shift c i σ u a x) (l : b ≤ a) : Shift c i σ u b x :=
  Bound.mono h (neg_le_neg (by gcongr; exact c.pos.le))

lemma mul (h : Shift c i σ u a x) (k : Shift c i σ u b y) : Shift c i σ u (a+b) (x*y) := by
  unfold Shift
  rw [add_mul,neg_add]
  exact Bound.mul h k

lemma vanish (h : Shift c i σ u a x) (k : Shift c i (!σ) u b x) (l : 0 < a+b) :
    x = 0 := by
  rw [Shift,ray_not] at k
  exact Bound.eq_zero h k (by linarith [mul_pos l c.pos])

lemma rotate (h : Shift c i σ u a x) (hx : Pure (b*c.v) x) (t) :
    Shift c i σ t (a + sg σ*(u-t)*b) x := by
  unfold Shift
  rw [show ray c.D t σ = ray c.D u σ + (sg σ*(t-u)) • c.D.v by
    unfold ray Plot.tilt; module]
  exact (Bound.sum h (hx.axis _ _)).mono (by apply le_of_eq; ring)

lemma zero (h : Bound i (ray c.D u σ) 0 x) : Shift c i σ u 0 x := by
  simpa [Shift]

lemma loose {μ r} (h : Bound i (ray c.D r σ) 0 x) (near : |r-u| ≤ μ)
    (hx : Pure (b*c.v) x) (nn : 0 ≤ b) (one : b ≤ 1) :
    Shift c i σ u (-μ) x := by
  refine ((zero h).rotate hx u).mono ?_
  have : |sg σ * (r-u) * b| ≤ μ := by
    rw [abs_mul,abs_mul,abs_sg,one_mul,abs_of_nonneg nn]
    exact (mul_le_of_le_one_right (abs_nonneg _) one).trans near
  rw [zero_add]; exact (abs_le.mp this).1

lemma bin {μ : ℝ} (nn : 0 ≤ μ) {l j} (h : Bin μ c.D i l j x)
    (hx : Pure (b*c.v) x) (hb : 0 ≤ b) (one : b ≤ 1) (σ) :
    Shift c i σ (rung μ l j) (-μ) x := by
  by_cases e : σ=l
  · subst σ; exact (zero h.lower.2.bound).mono (by simpa)
  rw [show σ = !l by cases l <;> simpa using e]
  refine loose h.upper.2.bound ?_ hx hb one
  cases l <;> simp [rung,add_mul,abs_of_nonneg nn]

end Shift

structure Jaw where
  μ : ℝ
  ρ : ℝ
  θ : ℝ
  μ_pos : 0 < μ
  ρ_pos : 0 < ρ
  θ_pos : 0 < θ
  scale : μ ≤ θ*ρ
  aisle : Chart
  j : ℕ → ℕ
  b : ℕ → ℝ
  q : ℝ

namespace Jaw

variable (J : Jaw)

def X (i : ℕ) := rung J.μ true (J.j i)
def H (s : Finset ℕ) := J.q - ∑ i ∈ s, J.b i * J.X i
def m (s : Finset ℕ) := 1 - ∑ i ∈ s, J.b i
def focus (s) := J.H s / J.m s
def nom (s) (u) := J.H s - u*J.m s

def pivot (s : Finset ℕ) (σ : Bool) : Signs := fun i => turn σ (J.X i - J.focus s)

structure Fine (s : Finset ℕ) : Prop where
  m : 0 < J.m s
  b : ∀ i ∈ s, 0 ≤ J.b i
  sep : ∀ i ∈ s, J.ρ ≤ |J.X i - J.focus s|

def Lift (s : Finset ℕ) (c : Pixel) (σ : Bool) (u L : ℝ) (z : Air c.D) :=
  Shift c J.aisle σ u (L + sg σ * J.nom s u) z

variable {s : Finset ℕ}

lemma m_erase {i} (hi : i ∈ s) : J.m (s.erase i) = J.m s + J.b i := by
  unfold m; rw [← Finset.sum_erase_add _ _ hi]; ring

lemma nom_erase {i} (hi : i ∈ s) (u) :
    J.nom (s.erase i) u = J.nom s u + (J.X i - u)*J.b i := by
  unfold nom H; rw [m_erase J hi, ← Finset.sum_erase_add _ _ hi]; ring

lemma nom_m {u} (hm : 0 < J.m s) :
    J.nom s u = (J.focus s - u) * J.m s := by
  rw [focus,sub_mul,div_mul_cancel₀ _ hm.ne']
  rfl

def Rack (i : ℕ) : ∀ D, Air D → Prop :=
  fun D => Bin J.μ D J.aisle true (J.j i)

def Slots (s : Finset ℕ) {D : Tube} (x : ℕ → Air D) :=
  ∀ i ∈ s, J.Rack i D (x i)

variable {J} {σ : Bool} {u L : ℝ} {z : Air c.D}

lemma Fine.at_focus (h : J.Fine s) :
    J.Lift s c σ (J.focus s) L z ↔ Shift c J.aisle σ (J.focus s) L z := by
  simp [Lift,J.nom_m h.m]

lemma Fine.close (h : J.Fine s) {i} (hi : i ∈ s) {r}
    (l : |J.focus s - u| ≤ r) (k : |J.X i-u| ≤ r) :
    |J.focus (s.erase i) - u| ≤ r := by
  have hp : 0 < J.m (s.erase i) := J.m_erase hi ▸ add_pos_of_pos_of_nonneg h.m (h.b i hi)
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
  rw [← J.nom_m hp,J.nom_erase hi,J.nom_m h.m,J.m_erase hi,mul_add]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos h.m,abs_of_nonneg (h.b i hi)]
  exact add_le_add (mul_le_mul_of_nonneg_right l h.m.le) (mul_le_mul_of_nonneg_right k (h.b i hi))

variable {f : ℕ → ℝ} {e : ℝ} {x : ℕ → Air c.D}

lemma Slots.erase (h : J.Slots s x) (i) : J.Slots (s.erase i) x :=
  fun _ hj => h _ (Finset.mem_of_mem_erase hj)

lemma Lift.mono (h : J.Lift s c σ u L z) {K} (l : K ≤ L) :
    J.Lift s c σ u K z :=
  Shift.mono h (by gcongr)

lemma Lift.turn (h : J.Lift s c σ u L z) (hz : Pure (e*c.v) z) (t) :
    J.Lift s c σ t (L + sg σ * (u-t)*(e - J.m s)) z := by
  refine (Shift.rotate h hz t).mono ?_
  unfold nom
  apply le_of_eq; ring

/-- Putting one more slot in the last argument changes displacement
by signed deviation times relative slope, up to μ. -/
lemma Lift.next (h : J.Lift s c σ u L z)
    (row : Row c.v s f e x z) (bins : J.Slots s x)
    {i} (hi : i ∈ s) :
    J.Lift (s.erase i) c σ u (L + sg σ * (J.X i-u)*(f i - J.b i) - J.μ) (x i*z) := by
  have px := row.left i hi
  have hx : Shift c J.aisle σ (J.X i) (-J.μ) (x i) :=
    Shift.bin J.μ_pos.le (bins i hi) px (row.nn i hi) (row.bound hi) σ
  refine ((hx.rotate px u).mul h).mono ?_
  rw [J.nom_erase hi]
  apply le_of_eq; ring

end Jaw

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
