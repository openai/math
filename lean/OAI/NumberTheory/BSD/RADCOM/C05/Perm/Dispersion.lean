module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SignAction

/-!
# Uniform control via parity dispersion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PermObj
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open Sheet PermCharge
open scoped BigOperators

private theorem sq_le_four_mean {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (pos : ∀ x, 0 ≤ f x) (add : ∀ x y, f (x + y) ≤ f x + f y) (x : G) :
    f x ^ 2 ≤ 4 * 𝔼 y, f y ^ 2 := by
  have h (y) : f x ^ 2 ≤ 2 * f (x - y) ^ 2 + 2 * f y ^ 2 :=
    calc
      _ ≤ (f (x - y) + f y) ^ 2 :=
        pow_le_pow_left₀ (pos x) (by simpa using add (x - y) y) _
      _ ≤ _ := by nlinarith [sq_nonneg (f (x - y) - f y)]
  have k : (𝔼 y, f (x - y) ^ 2) = 𝔼 y, f y ^ 2 :=
    Fintype.expect_equiv (Equiv.subLeft x) _ _ fun _ => rfl
  have e := Finset.expect_le_expect (s := Finset.univ) (fun y _ => h y)
  rw [Finset.expect_const Finset.univ_nonempty, Finset.expect_add_distrib,
    ← Finset.mul_expect, ← Finset.mul_expect, k] at e
  linarith

variable {C : Sheet} [C.Length] [C.Complete]
variable {ι I : Type*} [Finite ι] [Fintype I]

theorem _root_.OAI.NumberTheory.BSD.RADCOM.PermCharge.parity_add_left (π : Equiv.Perm I) (u v w : I → ZMod 2) :
    parity π (u + v, w) = parity π (u, w) + parity π (v, w) := by
  simp [parity, add_mul, Finset.sum_add_distrib]

theorem _root_.OAI.NumberTheory.BSD.RADCOM.PermCharge.parity_add_right (π : Equiv.Perm I) (u v w : I → ZMod 2) :
    parity π (u, v + w) = parity π (u, v) + parity π (u, w) := by
  simp [parity, mul_add, Finset.sum_add_distrib]

variable [DecidableEq I] (P : PermObj C ι I)

theorem dispersion_nonneg : 0 ≤ P.dispersion :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

/-- Every sign from a pair of bit tests has squared displacement controlled
by dispersion. Polarization in both bits. -/
theorem parity_sq_le (z : Signs I) :
    (P.X.dispSign P.F (fun s => parity (P.π s) z)) ^ 2 ≤ 16 * P.dispersion := by
  let f (u v) := P.X.dispSign P.F (fun s => parity (P.π s) (u, v))
  have ha (v u₁ u₂) : f (u₁ + u₂) v ≤ f u₁ v + f u₂ v := by
    simp only [f, parity_add_left]
    exact P.X.dispSign_add_le ..
  have hb (u v₁ v₂) : f u (v₁ + v₂) ≤ f u v₁ + f u v₂ := by
    simp only [f, parity_add_right]
    exact P.X.dispSign_add_le ..
  have hn (u v) : 0 ≤ f u v := P.X.dispSign_nonneg ..
  calc
    _ ≤ 4 * 𝔼 u, f u z.2 ^ 2 :=
      sq_le_four_mean (fun u => f u z.2) (fun u => hn u z.2) (ha z.2) z.1
    _ ≤ 4 * (𝔼 u, 4 * 𝔼 v, f u v ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun u _ =>
        sq_le_four_mean (f u) (hn u) (hb u) z.2) (by norm_num)
    _ = 16 * P.dispersion := by
      rw [← Finset.mul_expect, ← Finset.expect_product', Finset.univ_product_univ,
        ← mul_assoc, show (4 : ℝ) * 4 = 16 by norm_num]
      rfl

theorem parity_le (z : Signs I) :
    P.X.dispSign P.F (fun s => parity (P.π s) z) ≤ 4 * Real.sqrt P.dispersion :=
  le_of_sq_le_sq (by
    rw [mul_pow, Real.sq_sqrt P.dispersion_nonneg, show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact P.parity_sq_le z) (by positivity)

end OAI.NumberTheory.BSD.RADCOM.PermObj
