module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharZero.Defs

/-!
# Unbundled product rule

Some common derivation calculations. We often work unbundled, with the
operator first presented by a formula or packaged e.g. as a CLM.
-/

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section

namespace HarmonicTransfer

variable {A : Type*} [CommRing A]

def Leibniz (d : A → A) : Prop :=
  ∀ f g, d (f * g) = d f * g + f * d g

namespace Leibniz

variable {d e : A → A}

theorem add (hd : Leibniz d) (he : Leibniz e) : Leibniz (fun f => d f + e f) := by
  intro f g
  dsimp only
  rw [hd, he, add_add_add_comm, add_mul, mul_add]

theorem mul (hd : Leibniz d) (x : A) : Leibniz (fun f => x * d f) := by
  intro f g
  dsimp only
  rw [hd, mul_add, mul_assoc, mul_left_comm x f]

theorem axpy (hd : Leibniz d) (he : Leibniz e) (x : A) :
    Leibniz (fun f => d f + x * e f) :=
  hd.add (he.mul x)

theorem one (hd : Leibniz d) : d 1 = 0 := by simpa using hd 1 1

theorem pow (hd : Leibniz d) (f : A) (n : ℕ) :
    d (f ^ n) = n * f ^ (n - 1) * d f := by
  induction n with
  | zero => simp [hd.one]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ, hd, ih, mul_right_comm _ (d f), Nat.cast_succ (m + 1),
        Nat.succ_sub_one, Nat.succ_sub_one, mul_assoc _ (f ^ m), ← pow_succ,
        add_mul, add_mul, one_mul]

section

variable {K : Type*} [Field K] [Algebra K A] [TopologicalSpace A]

theorem alg (D : A →L[K] A) (hD : Leibniz D) (x : K) :
    D (algebraMap K A x) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hD.one, smul_zero]

/-- Differentiate a term of the primitive (power integral / Taylor expansion). -/
theorem intTerm [CharZero K] (D : A →L[K] A) (hD : Leibniz D) (h f : A) (n : ℕ) :
    D ((n + 1 : K)⁻¹ • (h ^ (n + 1) * f)) =
      D h * (h ^ n * f) + h ^ (n + 1) * ((n + 1 : K)⁻¹ • D f) := by
  rw [← Nat.cast_add_one, map_smul, hD, hD.pow, smul_add, mul_smul_comm,
    Nat.succ_sub_one, mul_assoc _ (h ^ n), mul_comm _ (D h), mul_assoc, mul_assoc,
    ← map_natCast (algebraMap K A) (n + 1), ← Algebra.smul_def,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]

end

/-! ## Radial acceleration

In a particle's frame write `2*Y = r²`, `v` angular velocity, `d` material
derivative. With `H := dY`, radial velocity divided by radius is then
`W := H/(2*Y)`. The radial acceleration / radius is

`dW + W² - v² = (dH)/(2*Y) - W² - v²`.

This is useful in several different calculations (e.g., deriving a Kelvin
identity, or passing to actual velocity components), in different symbol
algebras. Even a relaxed condition on `H` suffices — needed when a factor
has slightly different formulas on/off support.
-/

theorem radial (hd : Leibniz d) (Y H v : A)
    (hadd : d (Y + Y) = d Y + d Y) (u : IsUnit (2 * Y)) (h : d Y * H = H * H) :
    let i := Ring.inverse (2 * Y)
    let W := H * i
    d H * i - W ^ 2 - v ^ 2 = d W + W ^ 2 - v ^ 2 := by
  intro i W
  have hi : 2 * Y * i = 1 := Ring.mul_inverse_cancel _ u
  have hm : d Y * W = H * W := by
    unfold W; rw [← mul_assoc, ← mul_assoc H, h]
  have h₁ : d H = d (2 * Y * W) := by
    unfold W; rw [mul_left_comm, hi, mul_one]
  have h₂ : d (2 * Y) = d Y + d Y := by rw [two_mul, hadd]
  rw [h₁, hd, h₂, add_mul, add_mul, hm, add_mul,
    mul_right_comm (2 * Y), hi, one_mul, mul_right_comm H]
  change W * W + W * W + d W - W ^ 2 - _ = _
  rw [sq, add_comm _ (d W), ← add_assoc, add_sub_cancel_right]

/-- `radial` in inverse-on-left convention. -/
theorem radial_left (hd : Leibniz d) (Y H v : A)
    (hadd : d (Y + Y) = d Y + d Y) (u : IsUnit (2 * Y)) (h : d Y * H = H * H) :
    let i := Ring.inverse (2 * Y)
    let W := i * H
    i * d H - W ^ 2 - v ^ 2 = d W + W ^ 2 - v ^ 2 := by
  intro i
  rw [mul_comm i H, mul_comm i]
  exact hd.radial _ _ _ hadd u h

end Leibniz

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
