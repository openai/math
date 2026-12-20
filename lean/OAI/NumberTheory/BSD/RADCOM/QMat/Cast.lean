module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Algebra
public import OAI.NumberTheory.BSD.RADCOM.ST.QField

/-!
# Integer, rational, real and complex matrices as QMat

For finite axes. Integer, rational and real conjugate transpose simplified
to transpose in the lemmas about `adj`.
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ γ δ : Type}

open scoped Matrix

section Map

variable {R : Type*} [Ring R] (φ : R →+* ℍ) [Finite ι]

/-- Matrix induced by a ring homomorphism. -/
def ofMap [Finite κ] (A : Matrix ι κ R) : QMat ι κ :=
  ofMatrix (A.map φ)

@[simp] theorem ofMap_apply [Finite κ] (A : Matrix ι κ R) (i j) :
    ofMap φ A i j = φ (A i j) := rfl

@[simp] theorem ofMap_one [DecidableEq ι] :
    ofMap φ (1 : Matrix ι ι R) = 1 := by
  refine ext fun i j => ?_
  rw [ofMap_apply, Matrix.one_apply, one_apply]
  split <;> simp

theorem ofMap_mul [Fintype κ] [Finite γ] (A : Matrix ι κ R) (B : Matrix κ γ R) :
    ofMap φ (A * B) = ofMap φ A * ofMap φ B :=
  ext fun _ _ => by
    simp only [ofMap_apply, Matrix.mul_apply, map_sum, map_mul, mul_apply_fintype]

variable [Finite κ]

@[simp] theorem ofMap_zero :
    ofMap φ (0 : Matrix ι κ R) = 0 :=
  ext fun _ _ => map_zero φ

@[simp] theorem ofMap_add (A B : Matrix ι κ R) :
    ofMap φ (A+B) = ofMap φ A + ofMap φ B :=
  ext fun i j => map_add φ (A i j) (B i j)

@[simp] theorem ofMap_neg (A : Matrix ι κ R) :
    ofMap φ (-A) = -ofMap φ A :=
  ext fun i j => map_neg φ (A i j)

@[simp] theorem ofMap_sub (A B : Matrix ι κ R) :
    ofMap φ (A-B) = ofMap φ A - ofMap φ B := by
  simp only [sub_eq_add_neg, ofMap_add, ofMap_neg]

theorem ofMap_injective (h : Function.Injective φ) :
    Function.Injective (ofMap φ : Matrix ι κ R → QMat ι κ) :=
  fun _ _ e => Matrix.ext fun i j => h (congrArg (fun M => M i j) e)

theorem exists_ofMap_iff (A : QMat ι κ) :
    (∃ M, ofMap φ M = A) ↔ ∀ i j, ∃ x, φ x = A i j := by
  constructor
  · rintro ⟨M,rfl⟩ i j
    exact ⟨_, rfl⟩
  · intro h
    choose m hm using h
    exact ⟨Matrix.of m, ext hm⟩

end Map

section

variable [Finite ι]

/-- Canonical image of a matrix with coefficients in ℤ. -/
def ofInt [Finite κ] (A : Matrix ι κ ℤ) : QMat ι κ :=
  ofMap (Int.castRingHom ℍ) A

@[simp] theorem ofInt_one [DecidableEq ι] :
    ofInt (1 : Matrix ι ι ℤ) = 1 :=
  ofMap_one _

theorem ofInt_mul [Fintype κ] [Finite γ] (A : Matrix ι κ ℤ) (B : Matrix κ γ ℤ) :
    ofInt (A * B) = ofInt A * ofInt B :=
  ofMap_mul _ _ _

variable [Finite κ]

@[simp] theorem ofInt_apply (A : Matrix ι κ ℤ) (i j) :
    ofInt A i j = (A i j : ℍ) := rfl

@[simp] theorem ofInt_zero : ofInt (0 : Matrix ι κ ℤ) = 0 :=
  ofMap_zero _

@[simp] theorem ofInt_add (A B : Matrix ι κ ℤ) : ofInt (A+B) = ofInt A + ofInt B :=
  ofMap_add _ _ _

@[simp] theorem ofInt_neg (A : Matrix ι κ ℤ) : ofInt (-A) = -ofInt A :=
  ofMap_neg _ _

@[simp] theorem ofInt_sub (A B : Matrix ι κ ℤ) : ofInt (A-B) = ofInt A - ofInt B :=
  ofMap_sub _ _ _

@[simp] theorem adj_ofInt (A : Matrix ι κ ℤ) : (ofInt A).adj = ofInt Aᵀ :=
  ext fun i j => star_intCast (A j i)

theorem ofInt_injective : Function.Injective (ofInt : Matrix ι κ ℤ → QMat ι κ) :=
  ofMap_injective _ Int.cast_injective

@[simp] theorem ofInt_inj {A B : Matrix ι κ ℤ} : ofInt A = ofInt B ↔ A = B :=
  ofInt_injective.eq_iff

@[simp] theorem ofInt_eq_zero {A : Matrix ι κ ℤ} : ofInt A = 0 ↔ A = 0 := by
  rw [← ofInt_zero, ofInt_inj]

theorem exists_ofInt_iff (A : QMat ι κ) :
    (∃ M, ofInt M = A) ↔ ∀ i j, ∃ x : ℤ, (x : ℍ) = A i j :=
  exists_ofMap_iff (Int.castRingHom ℍ) A

end

section

variable [Finite ι]

/-- Canonical image of a matrix with coefficients in ℚ. -/
def ofRat [Finite κ] (A : Matrix ι κ ℚ) : QMat ι κ :=
  ofMap (Rat.castHom ℍ) A

@[simp] theorem ofRat_one [DecidableEq ι] :
    ofRat (1 : Matrix ι ι ℚ) = 1 :=
  ofMap_one _

theorem ofRat_mul [Fintype κ] [Finite γ] (A : Matrix ι κ ℚ) (B : Matrix κ γ ℚ) :
    ofRat (A * B) = ofRat A * ofRat B :=
  ofMap_mul _ _ _

variable [Finite κ]

@[simp] theorem ofRat_apply (A : Matrix ι κ ℚ) (i j) :
    ofRat A i j = (A i j : ℍ) := rfl

@[simp] theorem ofRat_zero : ofRat (0 : Matrix ι κ ℚ) = 0 :=
  ofMap_zero _

@[simp] theorem ofRat_add (A B : Matrix ι κ ℚ) : ofRat (A+B) = ofRat A + ofRat B :=
  ofMap_add _ _ _

@[simp] theorem ofRat_neg (A : Matrix ι κ ℚ) : ofRat (-A) = -ofRat A :=
  ofMap_neg _ _

@[simp] theorem ofRat_sub (A B : Matrix ι κ ℚ) : ofRat (A-B) = ofRat A - ofRat B :=
  ofMap_sub _ _ _

@[simp] theorem adj_ofRat (A : Matrix ι κ ℚ) : (ofRat A).adj = ofRat Aᵀ :=
  ext fun i j => star_ratCast (A j i)

theorem ofRat_injective : Function.Injective (ofRat : Matrix ι κ ℚ → QMat ι κ) :=
  ofMap_injective _ (Rat.castHom ℍ).injective

@[simp] theorem ofRat_inj {A B : Matrix ι κ ℚ} : ofRat A = ofRat B ↔ A = B :=
  ofRat_injective.eq_iff

@[simp] theorem ofRat_eq_zero {A : Matrix ι κ ℚ} : ofRat A = 0 ↔ A = 0 := by
  rw [← ofRat_zero, ofRat_inj]

theorem exists_ofRat_iff (A : QMat ι κ) :
    (∃ M, ofRat M = A) ↔ A.EntriesIn qRat :=
  exists_ofMap_iff (Rat.castHom ℍ) A

@[simp] theorem entriesIn_ofRat (M : Matrix ι κ ℚ) : (ofRat M).EntriesIn qRat :=
  (exists_ofRat_iff _).mp ⟨M,rfl⟩

end

section

variable [Finite ι]

/-- Canonical image of a matrix with coefficients in ℝ. -/
def ofReal [Finite κ] (A : Matrix ι κ ℝ) : QMat ι κ :=
  ofMap (algebraMap ℝ ℍ) A

@[simp] theorem ofReal_one [DecidableEq ι] :
    ofReal (1 : Matrix ι ι ℝ) = 1 :=
  ofMap_one _

theorem ofReal_mul [Fintype κ] [Finite γ] (A : Matrix ι κ ℝ) (B : Matrix κ γ ℝ) :
    ofReal (A * B) = ofReal A * ofReal B :=
  ofMap_mul _ _ _

variable [Finite κ]

@[simp] theorem ofReal_apply (A : Matrix ι κ ℝ) (i j) :
    ofReal A i j = (A i j : ℍ) := rfl

@[simp] theorem ofReal_zero : ofReal (0 : Matrix ι κ ℝ) = 0 :=
  ofMap_zero _

@[simp] theorem ofReal_add (A B : Matrix ι κ ℝ) : ofReal (A+B) = ofReal A + ofReal B :=
  ofMap_add _ _ _

@[simp] theorem ofReal_neg (A : Matrix ι κ ℝ) : ofReal (-A) = -ofReal A :=
  ofMap_neg _ _

@[simp] theorem ofReal_sub (A B : Matrix ι κ ℝ) : ofReal (A-B) = ofReal A - ofReal B :=
  ofMap_sub _ _ _

@[simp] theorem adj_ofReal (A : Matrix ι κ ℝ) : (ofReal A).adj = ofReal Aᵀ :=
  ext fun i j => Quaternion.star_coe (A j i)

theorem ofReal_injective : Function.Injective (ofReal : Matrix ι κ ℝ → QMat ι κ) :=
  ofMap_injective _ (algebraMap ℝ ℍ).injective

@[simp] theorem ofReal_inj {A B : Matrix ι κ ℝ} : ofReal A = ofReal B ↔ A = B :=
  ofReal_injective.eq_iff

@[simp] theorem ofReal_eq_zero {A : Matrix ι κ ℝ} : ofReal A = 0 ↔ A = 0 := by
  rw [← ofReal_zero, ofReal_inj]

theorem exists_ofReal_iff (A : QMat ι κ) :
    (∃ M, ofReal M = A) ↔ A.EntriesIn qReal :=
  exists_ofMap_iff (algebraMap ℝ ℍ) A

@[simp] theorem entriesIn_ofReal (M : Matrix ι κ ℝ) : (ofReal M).EntriesIn qReal :=
  (exists_ofReal_iff _).mp ⟨M,rfl⟩

end

section

variable [Finite ι]

/-- Canonical image of a matrix with coefficients in ℂ. -/
def ofComplex [Finite κ] (A : Matrix ι κ ℂ) : QMat ι κ :=
  ofMap Quaternion.ofComplex.toRingHom A

@[simp] theorem ofComplex_one [DecidableEq ι] :
    ofComplex (1 : Matrix ι ι ℂ) = 1 :=
  ofMap_one _

theorem ofComplex_mul [Fintype κ] [Finite γ] (A : Matrix ι κ ℂ) (B : Matrix κ γ ℂ) :
    ofComplex (A * B) = ofComplex A * ofComplex B :=
  ofMap_mul _ _ _

variable [Finite κ]

@[simp] theorem ofComplex_apply (A : Matrix ι κ ℂ) (i j) :
    ofComplex A i j = (A i j : ℍ) := rfl

@[simp] theorem ofComplex_zero : ofComplex (0 : Matrix ι κ ℂ) = 0 :=
  ofMap_zero _

@[simp] theorem ofComplex_add (A B : Matrix ι κ ℂ) : ofComplex (A+B) = ofComplex A + ofComplex B :=
  ofMap_add _ _ _

@[simp] theorem ofComplex_neg (A : Matrix ι κ ℂ) : ofComplex (-A) = -ofComplex A :=
  ofMap_neg _ _

@[simp] theorem ofComplex_sub (A B : Matrix ι κ ℂ) : ofComplex (A-B) = ofComplex A - ofComplex B :=
  ofMap_sub _ _ _

@[simp] theorem adj_ofComplex (A : Matrix ι κ ℂ) : (ofComplex A).adj = ofComplex Aᴴ :=
  ext fun i j => (coeComplex_star (A j i)).symm

theorem ofComplex_injective : Function.Injective (ofComplex : Matrix ι κ ℂ → QMat ι κ) :=
  ofMap_injective _ Quaternion.ofComplex.toRingHom.injective

@[simp] theorem ofComplex_inj {A B : Matrix ι κ ℂ} : ofComplex A = ofComplex B ↔ A = B :=
  ofComplex_injective.eq_iff

@[simp] theorem ofComplex_eq_zero {A : Matrix ι κ ℂ} : ofComplex A = 0 ↔ A = 0 := by
  rw [← ofComplex_zero, ofComplex_inj]

theorem exists_ofComplex_iff (A : QMat ι κ) :
    (∃ M, ofComplex M = A) ↔ A.EntriesIn qComplex :=
  exists_ofMap_iff Quaternion.ofComplex.toRingHom A

@[simp] theorem entriesIn_ofComplex (M : Matrix ι κ ℂ) : (ofComplex M).EntriesIn qComplex :=
  (exists_ofComplex_iff _).mp ⟨M,rfl⟩

end

section

variable [Finite ι] [Finite κ]

theorem ofComplex_map_real (A : Matrix ι κ ℝ) :
    ofComplex (A.map (↑)) = ofReal A :=
  ext fun _ _ => rfl

theorem ofReal_map_rat (A : Matrix ι κ ℚ) :
    ofReal (A.map (↑)) = ofRat A :=
  ext fun i j => qcoe_ratCast (A i j)

theorem ofReal_map_int (A : Matrix ι κ ℤ) :
    ofReal (A.map (↑)) = ofInt A :=
  ext fun i j => map_intCast (algebraMap ℝ ℍ) (A i j)

theorem ofRat_map_int (A : Matrix ι κ ℤ) :
    ofRat (A.map (↑)) = ofInt A :=
  ext fun i j => map_intCast (Rat.castHom ℍ) (A i j)

@[simp] theorem ofReal_smul (r : ℝ) (A : Matrix ι κ ℝ) :
    ofReal (r • A) = r • ofReal A :=
  ext fun i j => map_smul (Algebra.linearMap ℝ ℍ) r (A i j)

@[simp] theorem ofComplex_smul (r : ℝ) (A : Matrix ι κ ℂ) :
    ofComplex (r • A) = r • ofComplex A :=
  ext fun i j => map_smul Quaternion.ofComplex.toLinearMap r (A i j)

end

end OAI.NumberTheory.BSD.RADCOM.QMat
