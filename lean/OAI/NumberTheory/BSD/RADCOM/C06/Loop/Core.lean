module

public import OAI.NumberTheory.BSD.RADCOM.QuaternionMk
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Tactic.LinearCombination

namespace OAI.NumberTheory.BSD.RADCOM.Loop.Core

open scoped Quaternion

noncomputable section

variable {M : Type*} [Monoid M] [StarMul M]

@[expose] public section

structure Hyp (t : M → ℝ) (i b : M) (d : ℝ) : Prop where
  one : t 1 = 2
  cyc (x y) : t (x * y) = t (y * x)
  skein (x y) : t (x * y) + t (x * star y) = t x * t y
  i_re : t i = 0
  i_back : t (star i * i) = 2
  b_back : t (star b * b) = 2
  sq : d ^ 2 = 2 - t (star b * (i * b * star i))
  ne : d ≠ 0

def q (t : M → ℝ) (i b : M) (d : ℝ) (x : M) : ℍ[ℝ] :=
  let c := i * b * star i
  qmk (t x / 2) (-t (x * i) / 2)
    (-(t (x * b) - t (x * c)) / d / 2)
    (-(t (x * (i * b)) - t (x * (i * c))) / d / 2)

structure Laws (q : M → ℍ[ℝ]) (i b : M) (d : ℝ) : Prop where
  one : q 1 = 1
  mul (x y) : q (x * y) = q x * q y
  rev (x) : q (star x) = star (q x)
  q_i : q i = qi
  q_diff : q b - q (i * b * star i) = d • qj

end

variable {t : M → ℝ} {i b : M} {d : ℝ}

-- A subspace containing the cyclic space of the trace function.
private def cyclic (t : M → ℝ) : Submodule ℝ (M → ℝ) where
  carrier := { f | ∀ x y z, f (x * y * z) + f (x * star y * z) = t y * f (x * z) }
  zero_mem' := by intro x y z; simp
  add_mem' := by
    intro f g hf hg x y z
    simp only [Pi.add_apply]
    rw [add_add_add_comm, hf, hg, mul_add]
  smul_mem' := by
    intro a f hf x y z
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, hf, mul_left_comm]

private theorem nontrivial_cyclic (h : Hyp t i b d) : Nontrivial (cyclic t) := by
  have ht : t ∈ cyclic t := by
    intro x y z
    rw [h.cyc, h.cyc (_ * star y), ← mul_assoc, ← mul_assoc, h.skein, mul_comm _ (t y), h.cyc x]
  refine ⟨⟨⟨t, ht⟩, 0, fun he => ?_⟩⟩
  have : t 1 = 0 := congrArg (fun x : cyclic t => x.val 1) he
  exact (two_ne_zero : (2:ℝ) ≠ 0) (h.one.symm.trans this)

private def rho (t : M → ℝ) : M →* Module.End ℝ (cyclic t) where
  toFun x := {
    toFun := fun f => ⟨fun y => f.val (y*x), by
      intro a b c
      simp only [mul_assoc _ c x]
      exact f.property a b (c*x)⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by
    ext f y
    change f.val (y * 1) = f.val y
    rw [mul_one]
  map_mul' := by
    intro x z
    ext f y
    change f.val (y * (x * z)) = f.val (y * x * z)
    rw [mul_assoc]

private theorem rho_tr (t : M → ℝ) (x : M) :
    rho t x + rho t (star x) = t x • 1 := by
  ext f y
  change f.val (y*x) + f.val (y * star x) = t x * f.val y
  simpa only [mul_one] using f.property y x 1

section Algebra

variable {A : Type*} [Ring A] [Algebra ℝ A]

private abbrev Basis (A : Type*) [Ring A] [Algebra ℝ A] :=
  QuaternionAlgebra.Basis A (-1 : ℝ) 0 (-1)

/-- Type ascribed using `Quaternion` for smoother API. -/
private def lift (s : Basis A) : ℍ[ℝ] →ₐ[ℝ] A := s.liftHom

private theorem lift_mk (s : Basis A) (a b c d : ℝ) :
    lift s (qmk a b c d) = a • (1:A) + b • s.i + c • s.j + d • s.k := by
  change algebraMap ℝ A a + b • s.i + c • s.j + d • s.k = _
  rw [Algebra.algebraMap_eq_smul_one]

private theorem reconstruct (s : Basis A) {x y : A} {a b c d : ℝ}
    (ha : x + y = a • 1)
    (hb : x * s.i - s.i * y = b • 1)
    (hc : x * s.j - s.j * y = c • 1)
    (hd : x * s.k - s.k * y = d • 1) :
    x = lift s (qmk (a/2) (-(b/2)) (-(c/2)) (-(d/2))) := by
  -- Expand x*k = x*i*j = i*y*j + b*j = i*j*x − c*i + b*j
  have hc' : y * s.j = s.j * x - c • 1 := by
    rw [← hc, sub_sub_eq_add_sub, ← mul_add, ha, mul_smul_comm, mul_one]
    rw [eq_sub_iff_add_eq, ← add_mul, add_comm y, ha, smul_mul_assoc, one_mul]
  have hx : x * s.k = b • s.j + (s.k * x - c • s.i) := by
    rw [← s.i_mul_j, ← mul_assoc, sub_eq_iff_eq_add.mp hb, add_mul, smul_mul_assoc,
      one_mul, mul_assoc, hc', mul_sub, ← mul_assoc, mul_smul_comm, mul_one]
  -- But also x*k = k*y + d. Adding gives x*k explicitly.
  have hky := congrArg (fun z => s.k * z) ha
  rw [mul_add, mul_smul_comm, mul_one] at hky
  apply_fun (· * s.k)
  · rw [lift_mk]
    simp only [add_mul, smul_mul_assoc, one_mul, s.i_mul_k, s.j_mul_k, s.k_mul_k]
    linear_combination (norm := module)
      (1/2:ℝ) • hx + (1/2:ℝ) • hd + (1/2:ℝ) • hky
  · intro u v huv
    have e := congrArg (· * s.k) huv
    simpa [mul_assoc] using e

private theorem algebra [Nontrivial A] (h : Hyp t i b d) (r : M →* A)
    (tr : ∀ x, r x + r (star x) = t x • 1) : Laws (q t i b d) i b d := by
  have back (x : M) (hx : t (star x * x) = 2) : r (star x) * r x = 1 := by
    apply smul_right_injective A (two_ne_zero' ℝ)
    have e := tr (star x * x)
    rw [star_mul, star_star, map_mul, hx] at e
    simpa only [two_smul] using e
  have hi := back i h.i_back
  have hb := back b h.b_back
  have di : r (star i) = -r i := by
    have e := tr i
    rw [h.i_re, zero_smul] at e
    rwa [eq_neg_iff_add_eq_zero, add_comm]
  have i2 : r i * r i = -1 := by
    rw [← neg_eq_iff_eq_neg, ← neg_mul, ← di, hi]
  have ih : r i * r (star i) = 1 := by rw [di, mul_neg, i2, neg_neg]
  let c := i * b * star i
  have c_eq : r c = r i * (r b * r (star i)) := by rw [map_mul, map_mul, mul_assoc]
  have sc_eq : r (star c) = r i * (r (star b) * r (star i)) := by simp [c]
  have hc : r (star c) * r c = 1 := by
    rw [sc_eq, c_eq, mul_assoc, mul_assoc, ← mul_assoc (r (star i)), hi,
      one_mul, ← mul_assoc (r (star b)), hb, one_mul, ih]
  have dj : r (star b) - r (star c) = -(r b - r c) := by
    have e : r c + r (star c) = t b • 1 := by
      rw [sc_eq, c_eq, ← mul_add, ← add_mul, tr, smul_mul_assoc, one_mul,
        mul_smul_comm, ih]
    linear_combination (norm := abel) (tr b) - e
  have ji : (r b - r c) * r i = -(r i * (r b - r c)) := by
    rw [mul_sub, sub_mul, c_eq, mul_assoc, mul_assoc, hi, mul_one, ← mul_assoc (r i) (r i),
      i2, neg_one_mul, di, mul_neg, neg_neg, neg_sub]
  have dk : r (star (i * b)) - r (star (i * c)) = -(r (i * b) - r (i * c)) := by
    rw [star_mul, star_mul, map_mul, map_mul, map_mul, map_mul, ← mul_sub,
      ← sub_mul, dj, di, neg_mul_neg, ji]
  let j := d⁻¹ • (r b - r c)
  have j2 : j * j = -1 := by
    have jsq : -(r b - r c) * (r b - r c) = d ^ 2 • 1 := by
      have e := tr (star b * c)
      rw [star_mul, star_star, map_mul, map_mul r (star c)] at e
      rw [← dj, sub_mul, mul_sub, mul_sub, hb, hc, h.sq, sub_smul, two_smul,
        ← e]
      abel
    have jsq' : (r b - r c) * (r b - r c) = -(d ^ 2 • 1) := by
      rw [← neg_eq_iff_eq_neg, ← neg_mul, jsq]
    unfold j
    rw [smul_mul_assoc, mul_smul_comm, jsq', smul_smul, smul_neg, ← pow_two, inv_pow,
      inv_smul_smul₀ (pow_ne_zero 2 h.ne)]
  let s : Basis A :=
    { i := r i, j := j, k := r i * j
      i_mul_i := by simp [i2]
      j_mul_j := by simp [j2]
      i_mul_j := rfl
      j_mul_i := by
        unfold j
        rw [smul_mul_assoc, mul_smul_comm, ji, smul_neg, zero_smul, zero_sub] }
  have sk : s.k = d⁻¹ • (r (i*b) - r (i*c)) := by
    rw [map_mul, map_mul, ← mul_sub, ← mul_smul_comm]
  have flip (x y) : r x * r y + r (star y) * r (star x) = t (x*y) • 1 := by
    simpa only [star_mul, map_mul] using tr (x*y)
  have blend (x u v : M) (hs : r (star u) - r (star v) = -(r u - r v)) :
      r x * (d⁻¹ • (r u - r v)) - (d⁻¹ • (r u - r v)) * r (star x) =
        ((t (x*u) - t (x*v)) / d) • 1 := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, div_eq_inv_mul, ← smul_smul,
      sub_smul, ← flip, ← flip, mul_sub, add_sub_add_comm, ← sub_mul (r (star u)), hs,
      neg_mul, sub_eq_add_neg (_ - _) (_ * _)]
  have eq (x) : r x = lift s (q t i b d x) := by
    simp only [q, neg_div]
    apply reconstruct s (y := r (star x))
    · exact tr _
    · have e := flip x i
      rwa [di, neg_mul, ← sub_eq_add_neg] at e
    · exact blend x b c dj
    · rw [sk]; exact blend x _ _ dk
  have inj : Function.Injective (lift s) := (lift s).injective
  constructor
  · apply inj; rw [← eq, map_one, map_one]
  · intro x y; apply inj; rw [map_mul, ← eq, ← eq, ← eq, map_mul]
  · intro x
    have e : q t i b d x + star (q t i b d x) = t x • 1 := by
      ext <;> simp [q]
    apply inj
    rw [← eq]
    apply add_left_cancel (a := r x)
    rw [tr, eq, ← map_add, e, map_smul, map_one]
  · apply inj
    rw [← eq, ← qmk_i, lift_mk]
    simp [s]
  · apply inj
    rw [map_sub, ← eq, ← eq, map_smul, ← qmk_j, lift_mk]
    simp only [zero_smul, one_smul, zero_add, add_zero]
    exact (smul_inv_smul₀ h.ne _).symm

end Algebra

public theorem result (h : Hyp t i b d) : Laws (q t i b d) i b d := by
  have := nontrivial_cyclic h
  exact algebra (A := Module.End ℝ (cyclic t)) h (rho t) (rho_tr t)

end

end OAI.NumberTheory.BSD.RADCOM.Loop.Core
