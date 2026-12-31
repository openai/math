module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Paint

/-!
Operations with bidegrees on blades.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade
variable {n : ℕ} {P Q : ℕ → ℕ → Prop} {a b : Blade n}

lemma band_mono (h : ∀ ⦃p q⦄, P p q → Q p q) :
    band n P ≤ band n Q :=
  fun _ ha w hw => ha w (mt (@h _ _) hw)

lemma band_univ (a : Blade n) : a ∈ band n (fun _ _ => True) :=
  fun _ h => (h trivial).elim

lemma word_mem_band (u : Word n) (hu : P u.p u.q) : word u ∈ band n P := by
  intro w hw
  rw [coeff_word, ite_eq_right]
  rintro rfl
  exact hw hu

lemma one_mem_band (h : P 0 0) : 1 ∈ band n P := by
  rw [mem_band']
  intro f hf
  rw [paint_one, hf h, zero_smul]

lemma dz_mem_band (h : P 1 0) (i : Fin n) : dz i ∈ band n P := by
  rw [mem_band']
  intro f hf
  rw [← mul_one (dz i), paint_dz_mul, paint_one, hf h, zero_smul, mul_zero]

lemma db_mem_band (h : P 0 1) (i : Fin n) : db i ∈ band n P := by
  rw [mem_band']
  intro f hf
  rw [← mul_one (db i), paint_db_mul, paint_one, hf h, zero_smul, mul_zero]

lemma cov_mem_band (hp : P 1 0) (hq : P 0 1) (u : Cot n) : cov u ∈ band n P := by
  obtain ⟨p,rfl⟩ := Cot.iso.surjective u
  rw [cov_iso]
  exact Submodule.add_mem _
    (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (dz_mem_band hp _))
    (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (db_mem_band hq _))

lemma pull_mem_band (ha : a ∈ band n P) {m} (L : V m →L[ℂ] V n) :
    pull (L.restrictScalars ℝ) a ∈ band m P := by
  rw [mem_band']
  intro f hf
  rw [paint_pull, mem_band'.mp ha f hf, map_zero]

lemma paint_mem_band {f : ℕ → ℕ → ℂ} (ha : a ∈ band n P)
    (h : ∀ ⦃p q⦄, P p q → f p q ≠ 0 → Q p q) :
    paint f a ∈ band n Q := by
  intro w hw
  rw [coeff_paint]
  by_cases hp : P w.p w.q
  · rw [not_not.mp (mt (h hp) hw), zero_mul]
  · rw [ha w hp, mul_zero]

lemma paint_congr {f g : ℕ → ℕ → ℂ} (ha : a ∈ band n P)
    (h : ∀ ⦃p q⦄, P p q → f p q = g p q) :
    paint f a = paint g a :=
  ext fun w => by
    rw [coeff_paint, coeff_paint]
    by_cases hw : P w.p w.q
    · rw [h hw]
    · rw [ha w hw, mul_zero, mul_zero]

lemma paint_mul {f g r : ℕ → ℕ → ℂ} (ha : a ∈ band n P) (hb : b ∈ band n Q)
    (h : ∀ ⦃p q p' q'⦄, P p q → Q p' q' → r (p+p') (q+q') = f p q * g p' q') :
    paint r (a*b) = paint f a * paint g b := by
  rw [← sum_word b, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : Q w.p w.q
  · have he : paint (fun p q => r (w.p+p) (w.q+q)) a =
        g w.p w.q • paint f a := by
      rw [← paint_const, paint_paint]
      refine paint_congr ha fun _ _ hp => ?_
      rw [Nat.add_comm w.p, Nat.add_comm w.q, h hp hw, mul_comm]
    rw [mul_smul_comm, map_smul, paint_mul_word, he, smul_mul_assoc,
      map_smul, paint_word, mul_smul_comm, mul_smul_comm]
  · rw [hb w hw, zero_smul, mul_zero, map_zero, map_zero, mul_zero]

/-- Self-parity gives commutation against arbitrary blades. -/
lemma comm_of_even (ha : flip a = a) (b : Blade n) :
    a*b = b*a := by
  rw [mul_twisted b a 1 (by rwa [one_smul])]
  simp [paint_const]

lemma comm_of_odd (ha : flip a = -a) (b : Blade n) :
    a*b = flip b * a := by
  rw [mul_twisted (flip b) a (-1) (by simpa), ← flip_eq, flip_flip]

lemma Word.p_le (w : Word n) : w.p ≤ n := by
  calc
    w.p ≤ ∑ _ : Fin n, 1 :=
      Finset.sum_le_sum fun i _ => show (w i).p ≤ _ by cases w i <;> decide
    _ = n := by simp

lemma Word.q_le (w : Word n) : w.q ≤ n := by
  rw [← Word.p_cc]; exact w.cc.p_le

lemma band_dim (a : Blade n) : a ∈ band n (fun p q => p ≤ n ∧ q ≤ n) :=
  fun w hw => (hw ⟨w.p_le, w.q_le⟩).elim

lemma paint_total_cov (f : ℕ → ℂ) (u : Cot n) (a : Blade n) :
    paint (fun p q => f (p+q)) (cov u * a) =
      cov u * paint (fun p q => f (p+q+1)) a := by
  have hu : cov u ∈ band n (fun p q => p+q=1) := cov_mem_band rfl rfl _
  rw [paint_mul (f := fun _ _ => 1) (g := fun p q => f (p+q+1)) hu (band_univ a),
    paint_const, one_smul]
  intro p q p' q' h _
  rw [add_add_add_comm, h, Nat.add_comm, one_mul]

lemma paint_total_along (f : ℕ → ℂ) {m} (L : Cot n →ₗ[ℂ] Cot m) (a : Blade n) :
    paint (fun p q => f (p+q)) (along L a) =
      along L (paint (fun p q => f (p+q)) a) := by
  induction a using induction generalizing f with
  | one => simp [paint_one]
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp only [map_smul, h]
  | cov _ _ h =>
    rw [paint_total_cov, map_mul, map_mul (along L), along_cov,
      paint_total_cov, h (fun k => f (k+1))]

lemma paint_total_pull (f : ℕ → ℂ) {m} (L : V m →L[ℝ] V n) (a : Blade n) :
    paint (fun p q => f (p+q)) (pull L a) =
      pull L (paint (fun p q => f (p+q)) a) :=
  paint_total_along ..

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
