module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.StencilTools

/-!
# Step translations
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler

namespace Laws

variable {ι R : Type*} [CommRing R]
  {shift : R → Box ι → Prop} (h : Laws shift)

include h

public lemma prod {J : Type*} (s : Finset J) (x : J → R) (b : J → Box ι)
    (hx : ∀ j ∈ s, shift (x j) (b j)) :
    shift (∏ j ∈ s, x j) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact h.mul (hx j (Finset.mem_insert_self ..))
      (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

public lemma pow {x : R} {b : Box ι} (hx : shift x b) (n : ℕ) :
    shift (x^n) (n • b) := by
  induction n with
  | zero => simpa using h.one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact h.mul ih hx

lemma zpow (x : Rˣ) (b : Box ι) (hx : shift (x : R) b)
    (hy : shift ((x⁻¹ : Rˣ) : R) (-b)) (n : ℤ) :
    shift ((x ^ n : Rˣ) : R) (n • b) := by
  cases n with
  | ofNat n =>
    simpa using h.pow hx n
  | negSucc n =>
    change shift ((x ^ (-(n+1 : ℕ) : ℤ) : Rˣ) : R)
      ((-(n+1 : ℕ) : ℤ) • b)
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
      neg_zsmul, natCast_zsmul, ← neg_nsmul]
    exact h.pow hy _

variable [Fintype ι] [DecidableEq ι]

omit h in
lemma sum_post (N : ℕ) (z : ι → ℤ) :
    (∑ i, z i • post N (Pi.single i 1)) = post N z := by
  let f : (ι → ℤ) →+ Box ι := ⟨⟨post N, post_zero N⟩, post_add N⟩
  change (∑ i, z i • f (Pi.single i 1)) = f z
  simp_rw [← map_zsmul]
  rw [← map_sum]
  apply congrArg f
  ext i
  rw [Finset.sum_apply]
  simp_rw [Pi.smul_apply]
  simp [Pi.single_apply]

public theorem motion (N : ℕ)
    (seed : ∀ i : ι,
      ∃ x y : R, x * y = 1 ∧
        shift x (post N (Pi.single i 1)) ∧ shift y (-(post N (Pi.single i 1)))) :
    ∃ move : (ι → ℤ) → R,
      move 0 = 1 ∧ (∀ z z', move (z + z') = move z * move z') ∧
      ∀ z, shift (move z) (post N z) := by
  choose x y hxy hx hy using seed
  let u (i : ι) : Rˣ := ⟨x i, y i, hxy i, (mul_comm ..).trans (hxy i)⟩
  refine ⟨fun z => ∏ i, ((u i ^ z i : Rˣ) : R), by simp, ?_, ?_⟩
  · intro z z'
    simp only [Pi.add_apply, zpow_add, Units.val_mul, Finset.prod_mul_distrib]
  · intro z
    rw [← sum_post]
    exact h.prod _ _ _ (fun i _ => h.zpow _ _ (hx i) (hy i) _)

end Laws

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
