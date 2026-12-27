module

public import OAI.NumberTheory.BirchSwinnertonDyer.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting

/-!
# Pulling and pushing short exact sequences

Block computation of existence, in the sense of short exact sequences
and morphisms filling in the change-of-kernel and change-of-quotient
diagrams. No appeal to ambient exact-category theory; no categorical
universal property needed. The action column transforms as a cocycle;
we keep the real-place conjugation integrally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix

variable {A B C A' C' : Coeff}
variable {i : A ⟶ B} {p : B ⟶ C}

namespace Upper

variable (e : Splitting i.matrix p.matrix) (ℓ : Nat.Primes)

def D (g : GalAbs ℚ) : Matrix A.ι C.ι ℤ_[ℓ] :=
  e.r.castInt _ * B.act ℓ g * e.s.castInt _

theorem act_s (g : GalAbs ℚ) :
    B.act ℓ g * e.s.castInt _ =
      i.matrix.castInt _ * D e ℓ g + e.s.castInt _ * C.act ℓ g := by
  conv => lhs; rw [← Matrix.one_mul (B.act ℓ g), ← castInt_one, ← e.id]
  unfold D
  rw [castInt_add, castInt_mul, castInt_mul, Matrix.add_mul, Matrix.add_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (p.matrix.castInt _), ← p.act, Matrix.mul_assoc,
      ← castInt_mul, e.ps, castInt_one, Matrix.mul_one]

theorem r_act (g : GalAbs ℚ) :
    e.r.castInt _ * B.act ℓ g =
      A.act ℓ g * e.r.castInt _ + D e ℓ g * p.matrix.castInt _ := by
  conv => lhs; rw [← Matrix.mul_one (B.act ℓ g), ← castInt_one, ← e.id]
  unfold D
  rw [castInt_add, castInt_mul, castInt_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ _ (i.matrix.castInt _), i.act, ← Matrix.mul_assoc,
    ← castInt_mul, e.ri, castInt_one, Matrix.one_mul]

theorem D_one : D e ℓ 1 = 0 := by
  rw [D, map_one, Matrix.mul_one, ← castInt_mul, e.rs, castInt_zero]

theorem D_mul (g h : GalAbs ℚ) :
    D e ℓ (g * h) = A.act ℓ g * D e ℓ h + D e ℓ g * C.act ℓ h := by
  rw [D, map_mul, ← Matrix.mul_assoc, Matrix.mul_assoc, act_s, Matrix.mul_add,
    ← Matrix.mul_assoc _ (i.matrix.castInt _), Matrix.mul_assoc _ _ (i.matrix.castInt _),
    i.act, ← Matrix.mul_assoc, ← castInt_mul, e.ri, castInt_one, Matrix.one_mul, ← Matrix.mul_assoc]
  rfl

variable (a : A ⟶ A') (c : C' ⟶ C)

/-- Middle term after changing both ends. -/
@[instance_reducible] def mid : Coeff where
  ι := A'.ι.sum C'.ι
  conj := fromBlocks A'.conj (a.matrix * (e.r * B.conj * e.s) * c.matrix) 0 C'.conj
  act ℓ :=
    { toFun := fun g => fromBlocks (A'.act ℓ g)
        (a.matrix.castInt _ * D e ℓ g * c.matrix.castInt _) 0 (C'.act ℓ g)
      map_one' := by simp [D_one, fromBlocks_one]
      map_mul' := by
        intro g h
        rw [fromBlocks_multiply, D_mul, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_assoc]
        rw [c.act, ← Matrix.mul_assoc _ (A.act ℓ g), ← a.act, Matrix.mul_assoc]
        simp }
  continuous_act ℓ := (A'.continuous_act ℓ).matrix_fromBlocks
    ((continuous_const.matrix_mul
      ((continuous_const.matrix_mul (B.continuous_act ℓ)).matrix_mul
        continuous_const)).matrix_mul continuous_const)
    continuous_const (C'.continuous_act ℓ)
  act_conj ℓ := by
    change fromBlocks _ _ _ _ = _
    rw [castInt_fromBlocks]
    simp [D]

theorem mid_act (g : GalAbs ℚ) :
    (mid e a c).act ℓ g = fromBlocks (A'.act ℓ g)
      (a.matrix.castInt _ * D e ℓ g * c.matrix.castInt _) 0 (C'.act ℓ g) := rfl

@[simps] def inj : A' ⟶ mid e a c :=
  ⟨fromRows 1 0, fun ℓ g => by
    rw [mid_act, castInt_fromRows, fromBlocks_mul_fromRows, fromRows_mul]
    simp⟩

@[simps] def proj : mid e a c ⟶ C' :=
  ⟨fromCols 0 1, fun ℓ g => by
    rw [mid_act, castInt_fromCols, fromCols_mul_fromBlocks, mul_fromCols]
    simp⟩

def splitting : Splitting (inj e a c).matrix (proj e a c).matrix :=
  .standard ..

@[simps] def pull : mid e (𝟙 A) c ⟶ B :=
  ⟨fromCols i.matrix (e.s * c.matrix), fun ℓ g => by
    rw [mid_act, castInt_fromCols, castInt_mul, fromCols_mul_fromBlocks, mul_fromCols,
      i.act, ← Matrix.mul_assoc (B.act ℓ g), act_s, Matrix.add_mul]
    simp [Matrix.mul_assoc, c.act]⟩

@[simps] def push : B ⟶ mid e a (𝟙 C) :=
  ⟨fromRows (a.matrix * e.r) p.matrix, fun ℓ g => by
    rw [mid_act, castInt_fromRows, castInt_mul, fromBlocks_mul_fromRows, fromRows_mul,
      p.act, Matrix.mul_assoc _ _ (B.act ℓ g), r_act, Matrix.mul_add]
    simp [← Matrix.mul_assoc, a.act]⟩

end Upper

open Upper

/-- Pull back the short exact sequence. -/
theorem exists_pull_ses (h : Nonempty (Splitting i.matrix p.matrix))
    (c : C' ⟶ C) :
    ∃ (B' : Coeff) (i' : A ⟶ B') (p' : B' ⟶ C') (b : B' ⟶ B),
      Nonempty (Splitting i'.matrix p'.matrix) ∧
      i' ≫ b = i ∧ b ≫ p = p' ≫ c := by
  obtain ⟨e⟩ := h
  refine ⟨_, _, _, pull e c, ⟨splitting ..⟩, hom_ext ?_, hom_ext ?_⟩
  · rw [comp_matrix, pull_matrix, inj_matrix, fromCols_mul_fromRows]
    simp
  · rw [comp_matrix, comp_matrix, pull_matrix, proj_matrix,
      mul_fromCols, mul_fromCols, ← Matrix.mul_assoc, e.ps, e.zero]
    simp

/-- Push out the short exact sequence. -/
theorem exists_push_ses (h : Nonempty (Splitting i.matrix p.matrix))
    (a : A ⟶ A') :
    ∃ (B' : Coeff) (i' : A' ⟶ B') (p' : B' ⟶ C) (b : B ⟶ B'),
      Nonempty (Splitting i'.matrix p'.matrix) ∧
      i ≫ b = a ≫ i' ∧ b ≫ p' = p := by
  obtain ⟨e⟩ := h
  refine ⟨_, _, _, push e a, ⟨splitting ..⟩, hom_ext ?_, hom_ext ?_⟩
  · rw [comp_matrix, comp_matrix, push_matrix, inj_matrix,
      fromRows_mul, fromRows_mul, Matrix.mul_assoc, e.ri, e.zero]
    simp
  · rw [comp_matrix, push_matrix, proj_matrix, fromCols_mul_fromRows]
    simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
