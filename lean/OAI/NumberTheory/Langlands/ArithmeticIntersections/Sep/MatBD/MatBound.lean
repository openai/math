module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Growth

/-!
# Matrix bounds calculus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace MatBD

variable {F : Type} [Field F] {r : GrowthRate} {i j i' j' a b : ℕ+ → Type}
  {M : ∀ K, Matrix (i K) (j K) F} {N : ∀ K, Matrix (i' K) (j' K) F}
  {P : ∀ K, Matrix (a K) (b K) F}

lemma fast (hM : MatBD r M) : MatBD .fast M :=
  ⟨hM.denom, hM.arch.imp fun _ h => ⟨h.1.fast, h.2⟩⟩

lemma of_slow (hM : MatBD .slow M) : MatBD r M := by
  cases r
  · exact hM.fast
  · exact hM

lemma mono (hM : MatBD r M)
    (h : ∀ K a b, N K a b = 0 ∨ ∃ i j, N K a b = M K i j) :
    MatBD r N where
  denom := hM.denom.imp fun d hd K a b => by
    rcases h K a b with e | ⟨i, j, e⟩
    · rw [e, mul_zero]
      exact isIntegral_zero
    · rw [e]; exact hd K i j
  arch := hM.arch.imp fun _ hh => ⟨hh.1, fun K σ a b => by
    rcases h K a b with e | ⟨i, j, e⟩
    · rw [e, map_zero, norm_zero]
      exact Real.exp_nonneg _
    · rw [e]; exact hh.2 K σ i j⟩

lemma submatrix (hM : MatBD r M) (f : ∀ K, i' K → i K) (g : ∀ K, j' K → j K) :
    MatBD r (fun K => (M K).submatrix (f K) (g K)) :=
  hM.mono fun _ _ _ => .inr ⟨_, _, rfl⟩

lemma reindex (hM : MatBD r M) (f : ∀ K, i K ≃ i' K) (g : ∀ K, j K ≃ j' K) :
    MatBD r (fun K => Matrix.reindex (f K) (g K) (M K)) :=
  hM.submatrix (fun K => (f K).symm) (fun K => (g K).symm)

lemma transpose (hM : MatBD r M) :
    MatBD r (fun K => (M K).transpose) :=
  hM.mono fun _ _ _ => .inr ⟨_, _, rfl⟩

lemma joint_denom (hM : MatBD r M) (hN : MatBD r N) :
    ∃ d : ℕ+,
      (∀ K x y, IsIntegral ℤ ((d.val : F) * M K x y)) ∧
      (∀ K x y, IsIntegral ℤ ((d.val : F) * N K x y)) := by
  obtain ⟨d, hd⟩ := hM.denom
  obtain ⟨e, he⟩ := hN.denom
  refine ⟨d * e, fun K x y => ?_, fun K x y => ?_⟩
  · rw [mul_comm d e, PNat.mul_coe, Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul (hd K x y)
  · rw [PNat.mul_coe, Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul (he K x y)

lemma joint_arch (hM : MatBD r M) (hN : MatBD r N) :
    ∃ h, LogBD r h ∧
      (∀ K (σ : F →+* ℂ) x y, ‖σ (M K x y)‖ ≤ Real.exp (h K)) ∧
      (∀ K (σ : F →+* ℂ) x y, ‖σ (N K x y)‖ ≤ Real.exp (h K)) := by
  obtain ⟨h, fh, hh⟩ := hM.arch
  obtain ⟨g, fg, hg⟩ := hN.arch
  refine ⟨_, fh.add fg, fun K σ x y => (hh ..).trans ?_, fun K σ x y => (hg ..).trans ?_⟩
  · exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (fg.nonneg K))
  · exact Real.exp_le_exp.mpr (le_add_of_nonneg_left (fh.nonneg K))

lemma either (hM : MatBD r M) (hN : MatBD r N)
    (h : ∀ K a b, P K a b = 0 ∨
      (∃ i j, P K a b = M K i j) ∨ (∃ i j, P K a b = N K i j)) :
    MatBD r P where
  denom := (hM.joint_denom hN).imp fun d hd K a b => by
    rcases h K a b with e | ⟨i, j, e⟩ | ⟨i, j, e⟩ <;> rw [e]
    · rw [mul_zero]
      exact isIntegral_zero
    · exact hd.1 ..
    · exact hd.2 ..
  arch := (hM.joint_arch hN).imp fun _ hh => ⟨hh.1, fun K σ a b => by
    rcases h K a b with e | ⟨i, j, e⟩ | ⟨i, j, e⟩ <;> rw [e]
    · rw [map_zero, norm_zero]
      exact Real.exp_nonneg _
    · exact hh.2.1 ..
    · exact hh.2.2 ..⟩

lemma zero_one (h : ∀ K i j, M K i j = 0 ∨ M K i j = 1) :
    MatBD r M where
  denom := ⟨1, fun K i j => by
    rcases h K i j with e | e <;> simp only [e, PNat.one_coe, Nat.cast_one, one_mul]
    · exact isIntegral_zero
    · exact isIntegral_one⟩
  arch := ⟨_, LogBD.zero, fun K σ i j => by rcases h K i j with e | e <;> simp [e]⟩

lemma zero : MatBD r (fun K => (0 : Matrix (i K) (j K) F)) :=
  zero_one fun _ _ _ => .inl rfl

lemma one [∀ K, DecidableEq (i K)] :
    MatBD r (fun K => (1 : Matrix (i K) (i K) F)) :=
  zero_one fun _ _ _ => by rw [Matrix.one_apply]; split <;> simp

lemma neg (hM : MatBD r M) : MatBD r (fun K => -M K) where
  denom := hM.denom.imp fun _ h K i j => by
    rw [Matrix.neg_apply, mul_neg]
    exact (h K i j).neg
  arch := hM.arch.imp fun _ h => ⟨h.1, fun K σ i j => by simpa using h.2 K σ i j⟩

lemma add {N : ∀ K, Matrix (i K) (j K) F} (hM : MatBD r M) (hN : MatBD r N) :
    MatBD r (fun K => M K + N K) where
  denom := (hM.joint_denom hN).imp fun _ h K i j => by
    rw [Matrix.add_apply, mul_add]
    exact (h.1 ..).add (h.2 ..)
  arch := by
    obtain ⟨h, fh, hm, hn⟩ := hM.joint_arch hN
    have e : LogBD r (fun _ => Real.log 2) := LogBD.const (Real.log_nonneg (by norm_num))
    refine ⟨_, e.add fh, fun K σ i j => ?_⟩
    rw [Matrix.add_apply, map_add, Real.exp_add, Real.exp_log (by norm_num), two_mul]
    exact (norm_add_le ..).trans (add_le_add (hm ..) (hn ..))

lemma entrywise_mul (hM : MatBD r M) (hN : MatBD r N)
    (h : ∀ K a b, P K a b = 0 ∨
      ∃ i j d e, P K a b = M K i j * N K d e) :
    MatBD r P where
  denom := by
    obtain ⟨d, hd⟩ := hM.denom
    obtain ⟨e, he⟩ := hN.denom
    refine ⟨d * e, fun K a b => ?_⟩
    rcases h K a b with hh | ⟨i,j,i',j',hh⟩
    · rw [hh, mul_zero]
      exact isIntegral_zero
    · rw [PNat.mul_coe, Nat.cast_mul, hh, mul_mul_mul_comm]
      exact (hd ..).mul (he ..)
  arch := by
    obtain ⟨f, ff, hf⟩ := hM.arch
    obtain ⟨g, fg, hg⟩ := hN.arch
    refine ⟨_, ff.add fg, fun K σ a b => ?_⟩
    rcases h K a b with hh | ⟨i,j,i',j',hh⟩
    · rw [hh, map_zero, norm_zero]
      exact Real.exp_nonneg _
    · rw [hh, map_mul, norm_mul, Real.exp_add]
      exact mul_le_mul (hf ..) (hg ..) (norm_nonneg _) (Real.exp_nonneg _)

lemma sum_entries (hM : MatBD r M) {ι : ℕ+ → Type} [∀ K, Fintype (ι K)]
    (hi : SizeBD ι)
    (f : ∀ K, a K → b K → ι K → i K)
    (g : ∀ K, a K → b K → ι K → j K)
    (h : ∀ K x y, P K x y = ∑ k : ι K, M K (f K x y k) (g K x y k)) :
    MatBD r P where
  denom := hM.denom.imp fun _ hd K x y => by
    rw [h, Finset.mul_sum]
    exact IsIntegral.sum _ (fun _ _ => hd ..)
  arch := by
    obtain ⟨c, fc, hc⟩ := hi.logBound
    obtain ⟨m, fm, hm⟩ := hM.arch
    refine ⟨_, fc.of_slow.add fm, fun K σ x y => ?_⟩
    rw [h, map_sum, Real.exp_add]
    calc
      _ ≤ ∑ _ : ι K, Real.exp (m K) := norm_sum_le_of_le _ (fun _ _ => hm ..)
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right (hc K) (Real.exp_nonneg (m K))

lemma kronecker (hM : MatBD r M) (hN : MatBD r N) :
    MatBD r (fun K => (M K).kronecker (N K)) :=
  hM.entrywise_mul hN fun _ _ _ => .inr ⟨_, _, _, _, rfl⟩

lemma mul {N : ∀ K, Matrix (j K) (a K) F} [∀ K, Fintype (j K)]
    (hM : MatBD r M) (hN : MatBD r N) (hj : SizeBD j) :
    MatBD r (fun K => M K * N K) :=
  (hM.kronecker hN).sum_entries hj
    (fun _ x _ k => (x, k)) (fun _ _ y k => (k, y)) (fun _ _ _ => Matrix.mul_apply ..)

variable [NumberField F]

lemma of_finite {s : Set F} (hs : s.Finite) (h : ∀ K i j, M K i j ∈ s) :
    MatBD r M where
  denom := by
    obtain ⟨y, hy, hh⟩ := exists_integral_multiples ℤ ℚ hs.toFinset
    have hpos : 0 < y * y := mul_self_pos.mpr hy
    refine ⟨⟨(y * y).toNat, by omega⟩, fun K i j => ?_⟩
    change IsIntegral ℤ ((↑(y * y).toNat : F) * _)
    have e : (↑(y * y).toNat : F) = ↑y * ↑y := by
      exact_mod_cast Int.toNat_of_nonneg hpos.le
    rw [e, mul_assoc, ← zsmul_eq_mul (M K i j)]
    exact (isIntegral_intCast _).mul (hh _ (hs.mem_toFinset.mpr (h ..)))
  arch := by
    let f : (F →ₐ[ℚ] ℂ) × F → ℝ := fun p => ‖p.1 p.2‖
    obtain ⟨c, hc⟩ := ((Set.finite_univ.prod hs).image f).bddAbove
    refine ⟨_, LogBD.const (abs_nonneg c), fun K σ i j => ?_⟩
    let τ : F →ₐ[ℚ] ℂ := { σ with commutes' := fun q => by simp }
    calc
      _ ≤ c := hc ⟨(τ, M K i j), ⟨trivial, h ..⟩, rfl⟩
      _ ≤ |c| := le_abs_self _
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

lemma const {x y : Type} [Finite x] [Finite y] (m : Matrix x y F) : MatBD r (fun _ => m) :=
  of_finite (Set.finite_range (fun p : x × y => m p.1 p.2)) (fun _ i j => ⟨(i,j),rfl⟩)

end MatBD
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
