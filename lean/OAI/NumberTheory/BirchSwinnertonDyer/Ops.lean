module

public import OAI.NumberTheory.BirchSwinnertonDyer.CoeffBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LocalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj

/-!
# Operations on based coefficient systems

`matRep`, `atPrime` and `localRep` expose the global and local
representations of a coefficient system. They commute definitionally
(at default transparency) with tensor, dual, direct sum and trivial.

`twist` is the positive Tate twist, on the same shape rather than
the tensor with shape `one`. This gives a strictly involutive Cartier dual
`cartier`, simplifying the organization of coefficients.

Tip: if `simp only` doesn't rewrite a Matrix lemma due to a `Shape` carrier
definitional equality, try `simp -index only` (discrimination keys) or `rw`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped _root_.Matrix Kronecker

namespace Matrix
open _root_.Matrix
variable {m n k l : Type*} (R : Type*) [Ring R]

@[simp] theorem castInt_fromBlocks (a : Matrix m n ℤ) (b : Matrix m k ℤ)
    (c : Matrix l n ℤ) (d : Matrix l k ℤ) :
    (fromBlocks a b c d).castInt R =
      fromBlocks (a.castInt R) (b.castInt R) (c.castInt R) (d.castInt R) :=
  fromBlocks_map ..

@[simp] theorem castInt_kronecker (a : Matrix m n ℤ) (b : Matrix k l ℤ) :
    (a ⊗ₖ b).castInt R = (a.castInt R) ⊗ₖ (b.castInt R) := by
  ext; simp

end Matrix

namespace BSD.P4.Coeff

open BSD.Common
variable (A B : Coeff)

/-- `ℓ`-adic representation in coordinates. -/
def matRep (ℓ : Nat.Primes) : MatRep ℤ_[ℓ] (GalAbs ℚ) A.ι :=
  ⟨A.act ℓ, A.continuous_act ℓ⟩

theorem matRep_act (ℓ : Nat.Primes) : (A.matRep ℓ).act = A.act ℓ := rfl

/-- Restriction of `matRep ℓ` to the local group at `p`. -/
def atPrime (p ℓ : Nat.Primes) : MatRep ℤ_[ℓ] (GalAbs ℚ_[p]) A.ι :=
  (A.matRep ℓ).res (ratPlace p).loc

theorem atPrime_act (p ℓ : Nat.Primes) (g : GalAbs ℚ_[p]) :
    (A.atPrime p ℓ).act g = A.act ℓ ((ratPlace p).loc g) := rfl

/-- Local representation at the coefficient prime. -/
abbrev localRep (p : Nat.Primes) : LocalRep p A.ι :=
  A.atPrime p p

variable {A B} in
theorem IsEquivariant.matRep {f : Matrix B.ι A.ι ℤ}
    (hf : A.IsEquivariant B f) (ℓ : Nat.Primes) :
    (A.matRep ℓ).IsEquivariant (B.matRep ℓ) (f.castInt _) :=
  hf ℓ

variable {A B} in
theorem IsEquivariant.atPrime {f : Matrix B.ι A.ι ℤ}
    (hf : A.IsEquivariant B f) (p ℓ : Nat.Primes) :
    (A.atPrime p ℓ).IsEquivariant (B.atPrime p ℓ) (f.castInt _) :=
  fun _ => hf ℓ _

theorem inv_act (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    (A.act ℓ g)⁻¹ = A.act ℓ g⁻¹ :=
  (A.matRep ℓ).inv_act g

/-- Constructor by matrix representations. -/
@[instance_reducible]
def ofRep (ι : Shape) (conj : Matrix ι ι ℤ)
    (ρ : ∀ ℓ : Nat.Primes, MatRep ℤ_[ℓ] (GalAbs ℚ) ι)
    (h : ∀ ℓ : Nat.Primes, (ρ ℓ).act qbarConj = conj.castInt ℤ_[ℓ]) : Coeff where
  ι := ι
  conj := conj
  act ℓ := (ρ ℓ).act
  continuous_act ℓ := (ρ ℓ).continuous_act
  act_conj := h

section Trivial
variable (ι κ : Shape)

/-- Trivial system. -/
@[instance_reducible] def triv : Coeff :=
  ofRep ι 1 (fun _ => .triv ..) fun _ => (Matrix.castInt_one _).symm

@[simp] theorem triv_conj : (triv ι).conj = (1 : Matrix ι ι ℤ) := rfl
@[simp] theorem triv_act (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    (triv ι).act ℓ g = (1 : Matrix ι ι ℤ_[ℓ]) := rfl

theorem matRep_triv (ℓ : Nat.Primes) :
    (triv ι).matRep ℓ = MatRep.triv .. := rfl
theorem atPrime_triv (p ℓ : Nat.Primes) :
    (triv ι).atPrime p ℓ = MatRep.triv .. := rfl

theorem isEquivariant_triv (f : Matrix κ ι ℤ) :
    (triv ι).IsEquivariant (triv κ) f := by
  simp [IsEquivariant]

/-- The tensor unit. -/
abbrev unit := triv .one

end Trivial

section Sum

/-- Direct sum. -/
@[instance_reducible] def sum : Coeff :=
  ofRep (A.ι.sum B.ι) (.fromBlocks A.conj 0 0 B.conj)
    (fun ℓ => (A.matRep ℓ).sum (B.matRep ℓ)) fun ℓ => by
      erw [MatRep.sum_act, matRep_act, matRep_act, act_conj, act_conj, Matrix.castInt_fromBlocks,
        Matrix.castInt_zero, Matrix.castInt_zero]

@[simp] theorem sum_conj :
    (A.sum B).conj = Matrix.fromBlocks A.conj 0 0 B.conj := rfl
@[simp] theorem sum_act (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    (A.sum B).act ℓ g = Matrix.fromBlocks (A.act ℓ g) 0 0 (B.act ℓ g) := rfl

theorem matRep_sum (ℓ : Nat.Primes) :
    (A.sum B).matRep ℓ = (A.matRep ℓ).sum (B.matRep ℓ) := rfl
theorem atPrime_sum (p ℓ : Nat.Primes) :
    (A.sum B).atPrime p ℓ = (A.atPrime p ℓ).sum (B.atPrime p ℓ) := rfl

variable {A B} {A' B' : Coeff}

theorem IsEquivariant.sum {f : Matrix A'.ι A.ι ℤ} {g : Matrix B'.ι B.ι ℤ}
    (hf : A.IsEquivariant A' f) (hg : B.IsEquivariant B' g) :
    (A.sum B).IsEquivariant (A'.sum B') (.fromBlocks f 0 0 g) := by
  intro ℓ σ
  rw [Matrix.castInt_fromBlocks, Matrix.castInt_zero, Matrix.castInt_zero]
  exact (hf.matRep ℓ).sum (hg.matRep ℓ) σ

/-- Direct sum of maps. -/
@[simps] def Hom.sum (f : A ⟶ A') (g : B ⟶ B') : A.sum B ⟶ A'.sum B' :=
  ⟨_, f.isEquivariant.sum g.isEquivariant⟩

end Sum

section Tensor

/-- Tensor product (column coordinates in product order). -/
@[instance_reducible] def tensor : Coeff :=
  ofRep (A.ι.prod B.ι) (A.conj ⊗ₖ B.conj)
    (fun ℓ => (A.matRep ℓ).tensor (B.matRep ℓ)) fun ℓ => by
      erw [MatRep.tensor_act, matRep_act, matRep_act, act_conj, act_conj, Matrix.castInt_kronecker]

@[simp] theorem tensor_conj :
    (A.tensor B).conj = A.conj ⊗ₖ B.conj := rfl
@[simp] theorem tensor_act (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    (A.tensor B).act ℓ g = A.act ℓ g ⊗ₖ B.act ℓ g := rfl

theorem matRep_tensor (ℓ : Nat.Primes) :
    (A.tensor B).matRep ℓ = (A.matRep ℓ).tensor (B.matRep ℓ) := rfl
theorem atPrime_tensor (p ℓ : Nat.Primes) :
    (A.tensor B).atPrime p ℓ = (A.atPrime p ℓ).tensor (B.atPrime p ℓ) := rfl

variable {A B} {A' B' : Coeff}

theorem IsEquivariant.tensor {f : Matrix A'.ι A.ι ℤ} {g : Matrix B'.ι B.ι ℤ}
    (hf : A.IsEquivariant A' f) (hg : B.IsEquivariant B' g) :
    (A.tensor B).IsEquivariant (A'.tensor B') (f ⊗ₖ g) := by
  intro ℓ σ
  rw [Matrix.castInt_kronecker]
  exact (hf.matRep ℓ).tensor (hg.matRep ℓ) σ

/-- Tensor product of maps. -/
@[simps] def Hom.tensor (f : A ⟶ A') (g : B ⟶ B') : A.tensor B ⟶ A'.tensor B' :=
  ⟨_, f.isEquivariant.tensor g.isEquivariant⟩

end Tensor

section Dual

/-- Dual system, on the same coordinate shape. -/
@[instance_reducible] def dual : Coeff :=
  ofRep A.ι A.conjᵀ
    (fun ℓ => (A.matRep ℓ).dual) fun ℓ => by
      simp [MatRep.dual_act, matRep_act]

@[simp] theorem dual_conj : A.dual.conj = A.conjᵀ := rfl
@[simp] theorem dual_act (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    A.dual.act ℓ g = (A.act ℓ g⁻¹)ᵀ :=
  (A.matRep ℓ).dual_act g

theorem matRep_dual (ℓ : Nat.Primes) :
    A.dual.matRep ℓ = (A.matRep ℓ).dual := rfl
theorem atPrime_dual (p ℓ : Nat.Primes) :
    A.dual.atPrime p ℓ = (A.atPrime p ℓ).dual := rfl

theorem dual_dual : A.dual.dual = A := by
  refine ext rfl ?_
  exact heq_of_eq (funext fun ℓ => MonoidHom.ext fun _ => by
    rw [dual_act, dual_act, Matrix.transpose_transpose, inv_inv]
    rfl)

variable {A B}

theorem IsEquivariant.dual {f : Matrix B.ι A.ι ℤ} (hf : A.IsEquivariant B f) :
    B.dual.IsEquivariant A.dual fᵀ :=
  fun ℓ => (hf.matRep ℓ).dual

/-- Dual of a map. -/
@[simps] def Hom.dual (f : A ⟶ B) : B.dual ⟶ A.dual :=
  ⟨_, f.isEquivariant.dual⟩

end Dual

section Twist

/-- Odd family of characters. -/
structure OddChar where
  val (ℓ : Nat.Primes) : GalAbs ℚ →ₜ* ℤ_[ℓ]
  odd (ℓ : Nat.Primes) : val ℓ qbarConj = -1

/-- Scalar twist on the same shape by any odd family. -/
@[instance_reducible] def twistBy (χ : OddChar) : Coeff where
  ι := A.ι
  conj := -A.conj
  act ℓ :=
    { toFun := fun g => χ.val ℓ g • A.act ℓ g
      map_one' := by simp
      map_mul' := by
        intro g h
        rw [map_mul, map_mul, mul_smul, Matrix.smul_mul, Matrix.mul_smul] }
  continuous_act ℓ := (χ.val ℓ).continuous.smul (A.continuous_act ℓ)
  act_conj ℓ := by
    change χ.val ℓ _ • A.act ℓ _ = _
    rw [χ.odd, act_conj, neg_one_smul, Matrix.castInt_neg]

theorem twistBy_act (χ : OddChar) (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    (A.twistBy χ).act ℓ g = χ.val ℓ g • A.act ℓ g := rfl

variable {A B} in
theorem IsEquivariant.twistBy {f : Matrix B.ι A.ι ℤ}
    (hf : A.IsEquivariant B f) (χ : OddChar) :
    (A.twistBy χ).IsEquivariant (B.twistBy χ) f := by
  intro ℓ σ
  rw [twistBy_act, twistBy_act, Matrix.smul_mul, Matrix.mul_smul, hf ℓ σ]

def cycChar : OddChar where
  val ℓ := ⟨(Units.coeHom _).comp (cyc ℚ ℓ), Units.continuous_val.comp (cyc_continuous ℚ ℓ)⟩
  odd ℓ := congrArg Units.val (cyc_qbarConj ℓ)

/-- Positive Tate twist on the same shape. -/
@[instance_reducible] def twist : Coeff := A.twistBy cycChar

@[simp] theorem twist_conj : A.twist.conj = -A.conj := rfl
@[simp] theorem twist_act (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    A.twist.act ℓ g = (cyc ℚ ℓ g).val • A.act ℓ g := rfl

variable {A B} in
theorem IsEquivariant.twist {f : Matrix B.ι A.ι ℤ} (hf : A.IsEquivariant B f) :
    A.twist.IsEquivariant B.twist f :=
  hf.twistBy cycChar

variable {A B} in
/-- Positive Tate twist of a map. -/
@[simps] def Hom.twist (f : A ⟶ B) : A.twist ⟶ B.twist :=
  ⟨_, f.isEquivariant.twist⟩

/-- Tate. -/
@[instance_reducible] def tate : Coeff := unit.twist

@[simp] theorem tate_conj : tate.conj = (-1 : Matrix Unit Unit ℤ) := rfl
@[simp] theorem tate_act (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    tate.act ℓ g = (cyc ℚ ℓ g).val • (1 : Matrix Unit Unit ℤ_[ℓ]) := rfl

theorem tate_act_apply (ℓ : Nat.Primes) (g : GalAbs ℚ) (i j : tate.ι) :
    tate.act ℓ g i j = (cyc ℚ ℓ g).val := by
  cases i; cases j
  simp

end Twist

section Cartier

/-- Cartier dual (twisted dual). -/
@[instance_reducible] def cartier : Coeff := A.dual.twist

@[simp] theorem cartier_conj : A.cartier.conj = -A.conjᵀ := rfl
@[simp] theorem cartier_act (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    A.cartier.act ℓ g = (cyc ℚ ℓ g).val • (A.act ℓ g⁻¹)ᵀ := by
  unfold cartier
  rw [twist_act, dual_act]

theorem cartier_cartier_act (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    A.cartier.cartier.act ℓ g = A.act ℓ g := by
  rw [cartier_act, cartier_act, Matrix.transpose_smul, Matrix.transpose_transpose, inv_inv,
    smul_smul, map_inv, Units.mul_inv, one_smul]

theorem cartier_cartier : A.cartier.cartier = A := by
  refine ext rfl ?_
  exact heq_of_eq (funext fun ℓ => MonoidHom.ext (A.cartier_cartier_act ℓ))

variable {A B}

theorem IsEquivariant.cartier {f : Matrix B.ι A.ι ℤ} (hf : A.IsEquivariant B f) :
    B.cartier.IsEquivariant A.cartier fᵀ :=
  hf.dual.twist

/-- Cartier dual of a map. -/
@[simps] def Hom.cartier (f : A ⟶ B) : B.cartier ⟶ A.cartier :=
  ⟨_, f.isEquivariant.cartier⟩

end Cartier

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
