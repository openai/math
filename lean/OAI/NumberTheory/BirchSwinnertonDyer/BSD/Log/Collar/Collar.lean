module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor

/-!

# Kronecker column padding and clipping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Collar
open CategoryTheory

variable {R S : Type*} [Ring R] [Ring S]
variable {a b d e : Shape}

def pad (x : Matrix a b R) : Matrix a (1*b : Shape) R :=
  Matrix.of fun i l => x i l.2

def cutRow (x : Matrix (1*a : Shape) b R) : Matrix a b R :=
  Matrix.of fun i l => x ((),i) l

def cutCol (x : Matrix a (1*b : Shape) R) : Matrix a b R :=
  Matrix.of fun i l => x i ((),l)

lemma cutRow_mul (x : Matrix (1*a : Shape) b R) (y : Matrix b d R) :
    cutRow x * y = cutRow (x * y) := rfl

lemma cutRow_kron (x : Matrix a b R) :
    cutRow (mkron (1 : Matrix (1 : Shape) (1 : Shape) R) x) = pad x := by
  ext l ⟨_,_⟩
  simp [cutRow,pad]
  exact one_mul _

lemma cutCol_pad (x : Matrix a (1*b : Shape) R) (y : Matrix b d R) :
    cutCol x * pad y = x * mkron (1 : Matrix (1 : Shape) (1 : Shape) R) y := by
  ext l ⟨_,l'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.punitProd b).symm _ _ fun i => ?_
  simp [cutCol,pad]
  exact congrArg (x l ((),i) * ·) (one_mul _).symm

lemma map_mkron (φ : R →+* S) (x : Matrix a b R) (y : Matrix d e R) :
    (mkron x y).map φ = mkron (x.map φ) (y.map φ) :=
  Matrix.ext fun _ _ => map_mul φ _ _

lemma cutRow_map (φ : R →+* S) (x : Matrix (1*a : Shape) b R) :
    (cutRow x).map φ = cutRow (x.map φ) := rfl

lemma cutCol_map (φ : R →+* S) (x : Matrix a (1*b : Shape) R) :
    (cutCol x).map φ = cutCol (x.map φ) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Collar
