module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ResidueBracket
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Filtration

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# LaurentComplex conditions for duality

We formulate the one analytic input, strictness, as a property
of filtered coboundaries. The others are elementary coefficient checks.
-/
open LaurentPolynomial Matrix
variable {K : Type} [Field K] [Algebra ℚ K]
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

namespace LaurentComplex
variable (U : LaurentComplex K d n)

structure Sound : Prop extends U.Reg, U.Patch where
  Q_plus (i j) : Lo (U.Q.val i j) 0
  Qi_plus (i j) : Lo ((U.Q⁻¹).val i j) 0
  Q_up (i j) : Up (U.Q.val i j) (-(d+2) - U.δ i - U.δ j)
  Qi_up (i j) : Up ((U.Q⁻¹).val i j) (d+2 + U.δ i + U.δ j)
  D_step {p x} : x ∈ U.step p → U.D x ∈ U.step (p-1)
  step_exact {p q x} : p+q = U.w+1 →
    (x ∈ U.step p ↔ ∀ y ∈ U.step q, U.ribbon x y = 0)
  chord_swap (x y) : U.chord y x = (-1:K)^U.w * U.chord x y
  by_parts (x y) : U.chord (U.D x) y = -U.chord x (U.D y)
  strict : U.Strict

namespace Sound
variable {U} (s : U.Sound) {x y : Col n K}
include s

lemma chord_step {p q} (h : p+q = U.w+1)
    (hx : x ∈ U.step p) (hy : y ∈ U.step q) :
    U.chord x y = 0 := by
  rw [chord_eq, (s.step_exact h).mp hx y hy, map_zero, neg_zero]

lemma step_of {p q} (h : p+q = U.w+1)
    (hz : ∀ y ∈ U.step q, U.chord x y = 0) :
    x ∈ U.step p :=
  (s.step_exact h).mpr fun y hy => cf_ext fun k => by
    have he := hz _ ((U.step q).smul_mem (T (-1-k)) hy)
    rw [chord_eq, neg_eq_zero, map_smul, smul_eq_mul, cf_T_mul, sub_sub_cancel] at he
    rw [he, map_zero]

lemma chord_plus (hx : Plus x) (hy : Plus y) :
    U.chord x y = 0 := by
  have h : Lo (U.ribbon x y) 0 := by
    rw [ribbon_eq]
    exact Bound.sum fun i _ => (hx i).mul (hy.mulVec_plus s.Q_plus i)
  rw [chord_eq, h _ (by omega), neg_zero]

lemma chord_minus {k l : ℤ} (hl : k+l ≤ d)
    (hx : Wt U.δ x k) (hy : Wt U.δ y l) :
    U.chord x y = 0 := by
  have h : Up (U.ribbon x y) (-2) := by
    rw [ribbon, Matrix.toBilin'_apply]
    exact Bound.sum fun i _ => Bound.sum fun j _ =>
      (((hx i).mul (s.Q_up i j)).mul (hy j)).mono (by dsimp only; omega)
  rw [chord_eq, h _ (by omega), neg_zero]

omit s [Algebra ℚ K] in
lemma cf_probe {i k} (h : U.chord x ((U.Q⁻¹).val *ᵥ peg (-1-k) i) = 0) :
    cf k (x i) = 0 := by
  rwa [chord_eq, neg_eq_zero, ribbon_eq, mulVec_mulVec, Units.mul_inv, one_mulVec,
    peg, dotProduct_single, cf_mul_T, sub_sub_cancel] at h

lemma plus_of (h : ∀ y, Plus y → U.chord x y = 0) : Plus x := by
  intro i k hk
  change k < 0 at hk
  exact cf_probe (h _ ((Caps.peg (by change 0 ≤ -1-k; omega)).mulVec_plus s.Qi_plus))

lemma minus_of (h : ∀ y, Wt U.δ y d → U.chord x y = 0) : Wt U.δ x 0 := by
  intro i k hk; change 0 + U.δ i < k at hk
  apply cf_probe (U := U); apply h
  intro j
  rw [peg, mulVec_single]
  exact ((s.Qi_up j i).mul (Bound.T _)).mono (by dsimp only; omega)

lemma at_minus {p} {a f} (h : U.At p a f) :
    a - U.D f ∈ U.step (p-1) :=
  Submodule.sub_mem _ h.ha (s.D_step h.hf)
