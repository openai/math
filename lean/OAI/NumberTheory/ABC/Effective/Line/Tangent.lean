module

public import OAI.NumberTheory.ABC.Zero.Tangent
import OAI.NumberTheory.ABC.Witt.TranslateBounds

public section

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt ABC.Zero MvPolynomial

variable {σ R : Type*} [CommRing R] {s : ℕ}

lemma eq_constant_of_degree {w : σ → ℝ} (hw : ∀ i, 0 < w i)
    {f : MvPolynomial σ R} (hf : Deg w 0 f) :
    f = C (constantCoeff f) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · subst m
    rw [constantCoeff_eq]
  apply hf.coeff_eq_zero
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (by ext; simp [h])
  exact (hw i).trans_le (Finsupp.le_weight_of_ne_zero (fun j => (hw j).le) hi)

variable (p : ℕ) [Fact p.Prime]

lemma D_degree {d : ℝ} {f : WP σ s R} (hf : Deg (wt p) d f) (i : σ) (j : Fin s) :
    Deg (wt p) (d - (p : ℝ) ^ j.val) (D p i j f) := by
  simpa only [D_apply, Finsupp.weight_single, one_smul, wt] using
    hf.invDeriv (Finsupp.single (i, j) 1)

lemma D_X [DecidableEq σ] (i i' : σ) (j j' : Fin s) (hle : j' ≤ j) :
    D (R := R) p i j (X (i', j')) = if (i', j') = (i, j) then 1 else 0 := by
  have h : Deg (wt p) ((p : ℝ) ^ j.val) (X (R := R) (i', j')) := by
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
    exact Deg.X (pow_le_pow_right₀ hp (show j'.val ≤ j.val from hle))
  have hd := D_degree p h i j
  rw [sub_self] at hd
  rw [eq_constant_of_degree (wt_pos p) hd, D_apply, constantCoeff_invDeriv]
  simp [coeff_X, eq_comm, Finsupp.single_eq_single_iff]

lemma D_X_self (i : σ) (j : Fin s) :
    D (R := R) p i j (X (i, j)) = 1 := by
  classical
  rw [D_X p _ _ _ _ le_rfl, ite_eq_left rfl]

lemma D_X_zero (i i' : σ) (j j' : Fin s) (hle : j' ≤ j) (hne : (i', j') ≠ (i, j)) :
    D (R := R) p i j (X (i', j')) = 0 := by
  classical
  rw [D_X p _ _ _ _ hle, ite_eq_right hne]

/-- Iterated Leibniz rule with one linear factor. -/
lemma iterate_mul_linear {A : Type*} [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (f g : A) (hg : δ (δ g) = 0) (n : ℕ) :
    δ^[n + 1] (f * g) = δ^[n + 1] f * g + (n + 1) * (δ^[n] f * δ g) := by
  induction n with
  | zero =>
    simp [δ.leibniz, add_comm, mul_comm]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' _ (n + 1) f,
      ← Nat.cast_add_one, ← nsmul_eq_mul, map_add, map_nsmul, nsmul_eq_mul]
    rw [δ.leibniz, δ.leibniz, hg, ← Function.iterate_succ_apply' δ n f]
    simp only [smul_eq_mul]
    ring

lemma iterate_D_mul_X (i : σ) (j : Fin s) (f : WP σ s R) (n : ℕ) :
    (D p i j)^[n + 1] (f * X (i, j)) =
      (D p i j)^[n + 1] f * X (i, j) + (n + 1 : WP σ s R) * (D p i j)^[n] f := by
  rw [iterate_mul_linear (hg := by simp [D_X_self]), D_X_self, mul_one]

/-- Endpoint counterpart of `ABC.Zero.iterate_D`. -/
lemma iterate_D_last [CharP R p] (i : σ) (j : Fin s) (hj : j.val + 1 = s)
    (f : WP σ s R) :
    (D p i j)^[p] f = 0 := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out (p := p.Prime)).ne_zero
  change p = n + 1 at hn
  suffices (D p i j)^[n + 1] f = 0 by rwa [← hn] at this
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h : D p i j (C a) = 0 := (D p i j).map_algebraMap a
    rw [Function.iterate_succ_apply, h, iterate_map_zero]
  | add f g hf hg => rw [iterate_map_add, hf, hg, add_zero]
  | mul_X f k hf =>
    obtain ⟨i', j'⟩ := k
    have he : D (R := R) p i j (D p i j (X (i', j'))) = 0 := by
      rw [D_X p i i' j j' (by omega)]
      split <;> simp
    rw [iterate_mul_linear _ _ _ he, hf, ← Nat.cast_add_one, ← hn,
      CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]

end OAI.NumberTheory.ABC.Effective.Line
