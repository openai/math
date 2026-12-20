module

public import OAI.NumberTheory.BSD.C11.D.Display.Lines

/-!
# External powers of lines for section tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.D.Lines

open AuxGeom AG
open scoped AuxFast Matrix

variable {P I S : Type}

open Classical in
/-- Matrix projecting to one row of a block power. -/
def strip (P : Type) (i : I) : Matrix P (I × P) ℤ :=
  Matrix.of fun p j => if (i, p) = j then 1 else 0

/-- Projection of powers. -/
def proj (P : Type) (i : I) : Map (pow (I × P)) (pow P) :=
  Map.pi fun p => Map.proj (i, p)

variable [Fintype P] [Fintype I]

lemma strip_mul {J : Type} (i : I) (x : Matrix (I × P) J ℤ) :
    strip P i * x = x.submatrix (Prod.mk i) id := by
  classical
  ext p j
  simp [Matrix.mul_apply, strip]

lemma strip_mulVec (i : I) (x : I × P → ℤ) :
    strip P i *ᵥ x = x ∘ Prod.mk i := by
  classical
  ext p
  simp [Matrix.mulVec, dotProduct, strip]

variable (L : Lines P S)

/-- External power of lines. -/
def power (I : Type) [Fintype I] : Lines (I × P) (I → S) where
  line s := ∑ i, (L.line (s i)).pull (proj P i).hom
  slope s := ∑ i, (strip P i)ᵀ * L.slope (s i) * strip P i

lemma power_slope (s : I → S) :
    (L.power I).slope s = ∑ i, (strip P i)ᵀ * L.slope (s i) * strip P i :=
  rfl

lemma power_slope_pull {J : Type} (s : I → S) (x : Matrix (I × P) J ℤ) :
    xᵀ * (L.power I).slope s * x =
      ∑ i, (x.submatrix (Prod.mk i) id)ᵀ * L.slope (s i) * x.submatrix (Prod.mk i) id := by
  rw [power_slope, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← strip_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

lemma power_q (s : I → S) (x : I × P → ℤ) :
    (L.power I).q s x = ∑ i, L.q (s i) (x ∘ Prod.mk i) := by
  rw [q, power_slope, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Matrix.mulVec_mulVec, strip_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, strip_mulVec]
    rfl

lemma power_path (x : I × P → ℤ) (p : Site (I × P) (I → S)) :
    (L.power I).path x p =
      ∑ i, L.path (x ∘ Prod.mk i) (p.1 i, p.2 ∘ Prod.mk i) :=
  map_sum (Line.pullHom (pathMap x p.2).hom) _ _

class PowerAPI : Prop where
  good {P S : Type} [Fintype P] {L : Lines P S} (h : L.Good)
      (I : Type) [Fintype I] : (L.power I).Good

lemma Good.power [PowerAPI] {L : Lines P S} (h : L.Good)
    (I : Type) [Fintype I] : (L.power I).Good :=
  PowerAPI.good h I

end OAI.NumberTheory.BSD.C11.D.Lines
