module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.ENNReal.Operations
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Entropy Betti numbers and Euler characteristic
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped ENNReal

variable {E : Point}

section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module E.R A] [Module E.R B] [Module E.R C]

theorem SES.length {u : A →ₗ[E.R] B} {v : B →ₗ[E.R] C} (s : SES u v) :
    E.length B = E.length A + E.length C :=
  E.length_exact u v s.inj s.ex.linearMap_ker_eq.symm s.surj

theorem length_of_exact {u : A →ₗ[E.R] B} {v : B →ₗ[E.R] C} (h : Exact u v) :
    E.length B = E.length (LinearMap.range u) + E.length (LinearMap.range v) := by
  rw [← h.linearMap_ker_eq, add_comm]
  exact (E.length_range_add_length_ker v).symm

theorem length_le_of_exact {u : A →ₗ[E.R] B} {v : B →ₗ[E.R] C} (h : Exact u v) :
    E.length B ≤ E.length A + E.length C := by
  rw [length_of_exact h]
  exact add_le_add (le_self_add.trans (E.length_range_add_length_ker u).le)
    (E.length_submodule_le _)

end

namespace DC

/-- Alternating sum of finite-support sequences with finite entries;
formula totalized outside that case. -/
def altSum (x : ℤ → ℝ≥0∞) : ℝ :=
  ∑ᶠ i, (alt i : ℝ) * (x i).toReal

theorem altSum_congr {x y : ℤ → ℝ≥0∞} (h : ∀ i, x i = y i) :
    altSum x = altSum y :=
  congrArg _ (funext h)

theorem altSum_shift (x : ℤ → ℝ≥0∞) (n : ℤ) :
    altSum (fun i ↦ x (i+n)) = (alt n : ℝ) * altSum x := by
  unfold altSum
  rw [mul_finsum, ← finsum_comp_equiv (Equiv.addRight n)
    (f := fun i ↦ (alt n : ℝ) * ((alt i : ℝ) * (x i).toReal))]
  exact finsum_congr fun i ↦ by
    rw [Equiv.coe_addRight, ← mul_assoc, ← Int.cast_mul, alt_add, mul_left_comm,
      alt_mul_self, mul_one]

theorem altSum_sum (x : ℤ → ℝ≥0∞) (s : Finset ℤ) (h : ∀ i, i ∉ s → x i = 0) :
    altSum x = ∑ i ∈ s, (alt i : ℝ) * (x i).toReal :=
  finsum_eq_sum_of_support_subset _ (support_subset_iff.mpr fun i hi ↦ by
    by_contra e
    exact hi (by simp [h i e]))

/-- Entropy Betti numbers. -/
def betti (X : DC E.R) (i : ℤ) : ℝ≥0∞ := E.length (X.H i)

/-- Bounded cohomology of finite entropy length. -/
structure EulerFinite (X : DC E.R) : Prop where
  finite (i : ℤ) : X.betti i ≠ ∞
  bounded : {i | ¬X.Van i}.Finite

/-- Entropy Euler characteristic. Meaningful under Euler finiteness. -/
def euler (X : DC E.R) : ℝ := altSum X.betti

variable {X Y Z : DC E.R}

theorem betti_zero {i} (h : X.Van i) : X.betti i = 0 :=
  E.length_subsingleton _

theorem euler_sum (X : DC E.R) (s : Finset ℤ) (h : ∀ i, i ∉ s → X.Van i) :
    X.euler = ∑ i ∈ s, (alt i : ℝ) * (X.betti i).toReal :=
  altSum_sum _ s (fun i hi ↦ betti_zero (h i hi))

theorem EulerFinite.split (h : X.EulerFinite) (y z : ℤ → ℝ≥0∞)
    (e : ∀ i, X.betti i = y i + z i) :
    X.euler = altSum y + altSum z := by
  let s := h.bounded.toFinset
  have v (i) (hi : i ∉ s) : X.Van i := by simpa [s] using hi
  have yz (i) (hi : i ∉ s) : y i = 0 ∧ z i = 0 := by
    have t := betti_zero (v i hi)
    simpa [e] using t
  rw [X.euler_sum s v, altSum_sum y s (fun i hi ↦ (yz i hi).1),
    altSum_sum z s (fun i hi ↦ (yz i hi).2), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have t := h.finite i
    rw [e, ENNReal.add_ne_top] at t
    rw [e, ENNReal.toReal_add t.1 t.2, mul_add]

theorem euler_zero (h : ∀ i, X.Van i) : X.euler = 0 := by
  rw [X.euler_sum ∅ (fun i _ ↦ h i), Finset.sum_empty]

theorem EulerFinite.of_van (h : ∀ i, X.Van i) : X.EulerFinite :=
  ⟨fun i ↦ by simp [betti_zero (h i)], by simp [h]⟩

theorem EulerFinite.of_single (i) (hf : X.betti i ≠ ∞)
    (h : ∀ j ≠ i, X.Van j) : X.EulerFinite := by
  constructor
  · intro j
    by_cases e : j = i
    · exact e ▸ hf
    · simp [betti_zero (h j e)]
  · exact (Set.finite_singleton i).subset fun j hj ↦ by
      by_contra e
      exact hj (h j e)

theorem euler_of_single (i) (h : ∀ j ≠ i, X.Van j) :
    X.euler = (alt i : ℝ) * (X.betti i).toReal := by
  rw [X.euler_sum {i} (by simpa), Finset.sum_singleton]

theorem betti_single (i) (A : Ob E.R) : (single i A).betti i = E.length A :=
  (E.length_equiv (singleEquiv i A)).symm

theorem eulerFinite_single (i) (A : Ob E.R) :
    (single i A).EulerFinite ↔ E.length A ≠ ∞ := by
  rw [← betti_single i]
  exact ⟨fun h ↦ h.finite i, fun h ↦ .of_single i h (single_van i A)⟩

theorem euler_single (i) (A : Ob E.R) :
    (single i A).euler = (alt i : ℝ) * (E.length A).toReal := by
  rw [euler_of_single i (single_van i A), betti_single]

theorem Hom.Quasi.betti {f : X ⟶d Y} (h : f.Quasi) (i) :
    X.betti i = Y.betti i :=
  E.length_equiv (h.equiv i)

theorem Hom.Quasi.euler {f : X ⟶d Y} (h : f.Quasi) : X.euler = Y.euler :=
  altSum_congr h.betti

theorem Hom.Quasi.eulerFinite {f : X ⟶d Y} (h : f.Quasi) :
    X.EulerFinite ↔ Y.EulerFinite := by
  constructor
  · intro k
    exact ⟨fun i ↦ h.betti i ▸ k.finite i, k.bounded.subset fun i ↦ mt (h.van i).mp⟩
  · intro k
    exact ⟨fun i ↦ h.betti i ▸ k.finite i, k.bounded.subset fun i ↦ mt (h.van i).mpr⟩

theorem betti_shift (X : DC E.R) (n i) : (X.shift n).betti i = X.betti (i+n) :=
  E.length_equiv (X.shiftH n i _ rfl)

theorem euler_shift (X : DC E.R) (n) : (X.shift n).euler = (alt n : ℝ) * X.euler :=
  (altSum_congr (X.betti_shift n)).trans (altSum_shift ..)

theorem eulerFinite_shift (X : DC E.R) (n) :
    (X.shift n).EulerFinite ↔ X.EulerFinite := by
  constructor
  · intro k
    constructor
    · intro i
      simpa [betti_shift] using k.finite (i-n)
    · exact (k.bounded.image (· + n)).subset fun i hi ↦
        ⟨i-n, by simpa [shift_van] using hi, sub_add_cancel ..⟩
  · intro k
    constructor
    · intro i
      rw [betti_shift]; exact k.finite _
    · simp only [shift_van]
      exact k.bounded.preimage (Equiv.addRight n).injective.injOn

theorem EulerFinite.shift (h : X.EulerFinite) (n) : (X.shift n).EulerFinite :=
  (eulerFinite_shift ..).mpr h

theorem EulerFinite.extension (hx : X.EulerFinite) (hz : Z.EulerFinite)
    (hb : ∀ i, Y.betti i ≤ X.betti i + Z.betti i)
    (hv : ∀ i, X.Van i → Z.Van i → Y.Van i) : Y.EulerFinite := by
  constructor
  · exact fun i ↦ ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx.finite i, hz.finite i⟩) (hb i)
  · apply (hx.bounded.union hz.bounded).subset
    intro i h
    change ¬X.Van i ∨ ¬Z.Van i
    by_cases k : X.Van i
    · exact Or.inr (fun t ↦ h (hv i k t))
    · exact Or.inl k

namespace Short

variable {f : X ⟶d Y} {g : Y ⟶d Z} (s : Short f g)
include s

theorem betti_mid (i) : Y.betti i ≤ X.betti i + Z.betti i :=
  length_le_of_exact (s.exact_H i)

theorem betti_left (i) : X.betti i ≤ Z.betti (i-1) + Y.betti i :=
  length_le_of_exact (s.exact_δ_H (i-1) i (by omega))

theorem betti_right (i) : Z.betti i ≤ Y.betti i + X.betti (i+1) :=
  length_le_of_exact (s.exact_H_δ i _ rfl)

theorem eulerFinite_mid (hx : X.EulerFinite) (hz : Z.EulerFinite) : Y.EulerFinite :=
  hx.extension hz s.betti_mid s.van_mid

theorem eulerFinite_left (hy : Y.EulerFinite) (hz : Z.EulerFinite) : X.EulerFinite :=
  (hz.shift (-1)).extension hy (fun i ↦ by rw [betti_shift]; exact s.betti_left i)
    (fun i ↦ by rw [shift_van]; exact s.van_left i)

theorem eulerFinite_right (hx : X.EulerFinite) (hy : Y.EulerFinite) : Z.EulerFinite :=
  hy.extension (hx.shift 1) (fun i ↦ by rw [betti_shift]; exact s.betti_right i)
    (fun i ↦ by rw [shift_van]; exact s.van_right i)

def δrank (i : ℤ) : ℝ≥0∞ := E.length (LinearMap.range (s.δ i _ rfl))

theorem δrank_eq (i j) (h : i+1 = j) :
    s.δrank i = E.length (LinearMap.range (s.δ i j h)) := by subst j; rfl

/-- The two δ correction terms to exact Betti additivity. -/
theorem betti_eq (i) :
    X.betti i + Z.betti i = Y.betti i + (s.δrank (i-1) + s.δrank i) := by
  unfold DC.betti
  rw [length_of_exact (s.exact_H i), length_of_exact (s.exact_H_δ i _ rfl),
    length_of_exact (s.exact_δ_H (i-1) i (by omega)),
    s.δrank_eq (i-1) i (by omega), s.δrank_eq i _ rfl, add_comm _ (E.length (f.H i).range),
    add_add_add_comm]

theorem euler (hx : X.EulerFinite) (hz : Z.EulerFinite) :
    Y.euler = X.euler + Z.euler := by
  let a i := E.length (LinearMap.range (f.H i))
  let b i := E.length (LinearMap.range (g.H i))
  have hy := s.eulerFinite_mid hx hz
  rw [hy.split a b (fun i ↦ length_of_exact (s.exact_H i)),
    hz.split b s.δrank (fun i ↦ length_of_exact (s.exact_H_δ i _ rfl)),
    hx.split (fun i ↦ s.δrank (i + -1)) a (fun i ↦ by
      rw [s.δrank_eq _ i (by omega)]
      exact length_of_exact (s.exact_δ_H _ _ _)),
    altSum_shift, alt_neg, alt_one, Int.cast_neg, Int.cast_one, neg_one_mul,
    add_comm (-_) _, add_add_add_comm, neg_add_cancel, add_zero]

end Short

namespace Hom

theorem betti_cone (f : X ⟶d Y) (i) : f.cone.betti i ≤ Y.betti i + X.betti (i+1) :=
  length_le_of_exact (f.exact_coneBd i _ rfl)

theorem eulerFinite_cone (f : X ⟶d Y) (hx : X.EulerFinite) (hy : Y.EulerFinite) :
    f.cone.EulerFinite :=
  f.cone_short.eulerFinite_mid hy (hx.shift _)

theorem euler_cone (f : X ⟶d Y) (hx : X.EulerFinite) (hy : Y.EulerFinite) :
    f.cone.euler = Y.euler - X.euler := by
  rw [f.cone_short.euler hy (hx.shift _), euler_shift]
  simp [sub_eq_add_neg]

end Hom

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP
