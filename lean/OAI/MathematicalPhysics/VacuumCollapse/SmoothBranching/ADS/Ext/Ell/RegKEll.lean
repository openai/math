module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec

/-!
# Elliptic valuation bound

Over the zoom field. Assume the function is liftable and locally analytic, with
*some* width, in a disc of width-price `p`. If both the function and (scaled)
Laplacian are of price `q`, then the whole scaled second jet is of price `q`.
Note there is **no dependence** on how bad the local analytic width is. Nor do
we need an extra assumption like Hölder estimates on the forcing. Analyticity
itself gives those, and we have a family of underlying real Schauder estimates
for arbitrarily small Hölder exponent.

See also the gain version, useful when the equation isn't quite a Laplace
equation but has that principal symbol to leading order.

API `[KEllTheory]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

namespace Reg

variable [Zoom] {n : ℕ}

/-- Scalar elliptic principal symbol of price zero. -/
structure KSPD (A : KMat n n) : Prop where
  symm : A.IsSymm
  price : Price 0 A
  lower : ∃ c : K, 0 < c ∧ Price 0 c⁻¹ ∧
    ∀ v : KV n, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]

def kLap (A : KMat n n) (f : KV n → E) (x : KV n) : E :=
  ∑ i, ∑ j, A i j • Cal.D i (Cal.D j f) x

/-- Valuation bound `q` on the second jet at scale of price `p`. -/
structure JetPrice (p q : ℝ) (f : KV n → E) (x : KV n) : Prop where
  val : Price q (f x)
  d (i : Fin n) : Price (q-p) (Cal.D i f x)
  dd (i j : Fin n) : Price (q-2*p) (Cal.D i (Cal.D j f) x)

theorem JetPrice.mono {f : KV n → E} {x : KV n} {p q r : ℝ}
    (h : JetPrice p q f x) (le : r ≤ q) : JetPrice p r f x where
  val := h.val.mono le
  d i := (h.d i).mono (by linarith)
  dd i j := (h.dd i j).mono (by linarith)

theorem kLap_one (f : KV n → E) (x : KV n) :
    kLap 1 f x = ∑ i, Cal.D i (Cal.D i f) x := by
  simp [kLap, Matrix.one_apply, ite_smul]

theorem KSPD.one : KSPD (1 : KMat n n) where
  symm := Matrix.isSymm_one
  price := .one
  lower := ⟨1, zero_lt_one, by rw [inv_one]; exact .one, by simp⟩

end Reg
open Reg

/-- Elliptic valuation estimates. -/
class KEllTheory : Prop where
  /-- Elliptic gain principle. On each smaller disc of width-price
  `r`, the scaled Laplacian must gain some price relative to the
  whole second jet, up to a cap `q`. -/
  jetPrice_gain [Zoom] {n : ℕ} {E R : Type}
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
    {f : KV n → E} {x : KV n} {A : KMat n n} {p q : ℝ} :
    KSPD A → LiftsOn f (disc p x) → (∃ w, ∀ y ∈ disc p x, Hol f (disc w y)) →
    (∀ y ∈ disc p x, Price q (f y)) →
    (∀ r : ℝ, p < r → ∃ e : ℝ, 0 < e ∧ ∀ y ∈ disc r x,
      ∀ s : ℝ, s < q → JetPrice r s f y → Price (min q (s + e) - 2*r) (kLap A f y)) →
    JetPrice p q f x
  /-- Compactly supported estimate: here the value price needn't be assumed. -/
  jetPrice_compact [Zoom] {n : ℕ} {E R : Type}
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
    {f : KV n → E} {A : KMat n n} {q : ℝ} :
    0 < n → KSPD A → LiftsOn f {x | Price 0 x} →
    (∃ w, ∀ x, Price 0 x → Hol f (disc w x)) →
    (∃ C : K, Price 0 C ∧ ∀ x, Price 0 x → f x ≠ 0 → ∀ i, |x i| ≤ C) →
    (∀ x, Price 0 x → Price q (kLap A f x)) →
    ∀ x, Price 0 x → JetPrice 0 q f x

namespace Reg
export KEllTheory (jetPrice_gain jetPrice_compact)

variable [KEllTheory] [Zoom] {n : ℕ} {E R : Type}
  [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
  {f : KV n → E} {x : KV n} {A : KMat n n} {p q : ℝ}

/-- Interior elliptic valuation estimate. -/
theorem jetPrice_kLap (hA : KSPD A) (hl : LiftsOn f (disc p x))
    (hw : ∃ w, ∀ y ∈ disc p x, Hol f (disc w y))
    (hv : ∀ y ∈ disc p x, Price q (f y))
    (hk : ∀ y ∈ disc p x, Price (q - 2*p) (kLap A f y)) :
    JetPrice p q f x :=
  jetPrice_gain hA hl hw hv fun r hr => ⟨1, zero_lt_one, fun y hy _ _ _ =>
    (hk y (disc_anti hr.le hy)).mono (sub_le_sub (min_le_left ..) (by linarith))⟩

end Reg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
