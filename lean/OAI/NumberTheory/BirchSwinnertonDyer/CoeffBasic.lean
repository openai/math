module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCatShape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
public import Mathlib.CategoryTheory.Preadditive.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

instance {m n R : Type*} [Finite m] [Finite n] [Countable R] : Countable (Matrix m n R) :=
  inferInstanceAs (Countable (m → n → R))

namespace Matrix
open _root_.Matrix
variable {m n k : Type*} (R : Type*) [Ring R]

/-- Cast the entries of an integral matrix. -/
def castInt (M : Matrix m n ℤ) : Matrix m n R :=
  M.map (Int.castRingHom R)

variable (M N : Matrix m n ℤ)

@[simp] theorem castInt_apply (i : m) (j : n) : M.castInt R i j = M i j := rfl

@[simp] theorem castInt_zero : (0 : Matrix m n ℤ).castInt R = 0 := by ext; simp

@[simp] theorem castInt_add : (M + N).castInt R = M.castInt R + N.castInt R := by ext; simp

@[simp] theorem castInt_neg : (-M).castInt R = -M.castInt R := by ext; simp

@[simp] theorem castInt_sub : (M - N).castInt R = M.castInt R - N.castInt R := by ext; simp

@[simp] theorem castInt_nsmul (x : ℕ) : (x • M).castInt R = x • M.castInt R := by ext; simp

@[simp] theorem castInt_zsmul (x : ℤ) : (x • M).castInt R = x • M.castInt R := by ext; simp

@[simp] theorem castInt_one [DecidableEq n] : (1 : Matrix n n ℤ).castInt R = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

@[simp] theorem castInt_mul [Fintype n] (L : Matrix n k ℤ) :
    (M * L).castInt R = M.castInt R * L.castInt R :=
  Matrix.map_mul

@[simp] theorem castInt_transpose : M.transpose.castInt R = (M.castInt R).transpose := rfl

theorem castInt_injective [CharZero R] : Function.Injective (castInt R : Matrix m n ℤ → _) :=
  Matrix.map_injective Int.cast_injective

end Matrix

namespace BSD.P4

/-- Finite free integral Betti lattice with a basis, conjugation, and continuous
action of `GalAbs ℚ` on its profinite completion extending the conjugation. -/
structure Coeff where
  ι : Shape
  conj : Matrix ι ι ℤ
  act (p : Nat.Primes) : GalAbs ℚ →* Matrix ι ι ℤ_[p]
  continuous_act (p : Nat.Primes) : Continuous (act p)
  act_conj (p : Nat.Primes) : act p qbarConj = conj.castInt ℤ_[p]

namespace Coeff

attribute [simp] act_conj

@[simp] theorem conj_mul_conj (A : Coeff) : A.conj * A.conj = 1 := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply Matrix.castInt_injective ℤ_[p]
  rw [Matrix.castInt_mul, Matrix.castInt_one, ← act_conj, ← map_mul, qbarConj_mul_qbarConj,
    map_one]

theorem deter_conj {s : Shape}
    {a b : Matrix s s ℤ}
    {act : ∀ p : Nat.Primes, GalAbs ℚ →* Matrix s s ℤ_[p]}
    (ha : ∀ p, act p qbarConj = a.castInt ℤ_[p]) (hb : ∀ p, act p qbarConj = b.castInt ℤ_[p]) :
    a = b :=
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  Matrix.castInt_injective ℤ_[p] ((ha p).symm.trans (hb p))

/-- Extensionality by actions. -/
theorem ext {A B : Coeff} (h : A.ι = B.ι) (ha : HEq A.act B.act) : A = B := by
  cases A; cases B; cases h; cases ha
  congr
  exact deter_conj ‹_› ‹_›

/-- Commutes with all actions. -/
def IsEquivariant (A B : Coeff) (f : Matrix B.ι A.ι ℤ) : Prop :=
  ∀ p : Nat.Primes, ∀ g, B.act p g * f.castInt ℤ_[p] = f.castInt ℤ_[p] * A.act p g

variable {A B C : Coeff}
namespace IsEquivariant
variable {f f' : Matrix B.ι A.ι ℤ}

theorem zero (A B : Coeff) : IsEquivariant A B 0 := by simp [IsEquivariant]

theorem add (h : IsEquivariant A B f) (h' : IsEquivariant A B f') :
    IsEquivariant A B (f + f') := by
  intro p g
  rw [Matrix.castInt_add, Matrix.add_mul, Matrix.mul_add, h p g, h' p g]

theorem neg (h : IsEquivariant A B f) : IsEquivariant A B (-f) := by
  intro p g
  rw [Matrix.castInt_neg, Matrix.neg_mul, Matrix.mul_neg, h p g]

theorem sub (h : IsEquivariant A B f) (h' : IsEquivariant A B f') :
    IsEquivariant A B (f - f') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem nsmul (h : IsEquivariant A B f) (n : ℕ) : IsEquivariant A B (n • f) := by
  intro p g
  rw [Matrix.castInt_nsmul, Matrix.smul_mul, Matrix.mul_smul, h p g]

theorem zsmul (h : IsEquivariant A B f) (n : ℤ) : IsEquivariant A B (n • f) := by
  intro p g
  rw [Matrix.castInt_zsmul, Matrix.smul_mul, Matrix.mul_smul, h p g]

theorem one (A : Coeff) : IsEquivariant A A 1 := by simp [IsEquivariant]

theorem mul {k : Matrix C.ι B.ι ℤ} (hk : IsEquivariant B C k) (hf : IsEquivariant A B f) :
    IsEquivariant A C (k * f) := by
  intro p g
  rw [Matrix.castInt_mul, ← Matrix.mul_assoc, hk p g, Matrix.mul_assoc, hf p g,
    ← Matrix.mul_assoc]

theorem inv (hf : IsEquivariant A B f) {g : Matrix A.ι B.ι ℤ}
    (hg : g * f = 1) (hg' : f * g = 1) : IsEquivariant B A g := by
  intro p σ
  calc
    _ = (g * f).castInt _ * (A.act p σ * g.castInt _) := by rw [hg]; simp
    _ = _ := by
      rw [Matrix.castInt_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (A.act p σ),
        ← hf p σ, Matrix.mul_assoc (B.act p σ), ← Matrix.castInt_mul, hg']
      simp

theorem conj (hf : IsEquivariant A B f) : B.conj * f = f * A.conj := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply Matrix.castInt_injective ℤ_[p]
  simpa only [Matrix.castInt_mul, act_conj] using hf p qbarConj

end IsEquivariant

/-- A morphism of coefficient systems. -/
structure Hom (A B : Coeff) where
  matrix : Matrix B.ι A.ι ℤ
  isEquivariant : IsEquivariant A B matrix

theorem hom_ext_aux {f g : Hom A B} (h : f.matrix = g.matrix) : f = g := by
  cases f; cases g; cases h; rfl

instance : SmallCategory Coeff where
  Hom := Hom
  id A := ⟨1, .one A⟩
  comp f g := ⟨_, g.isEquivariant.mul f.isEquivariant⟩
  id_comp _ := hom_ext_aux (Matrix.mul_one _)
  comp_id _ := hom_ext_aux (Matrix.one_mul _)
  assoc _ _ _ := hom_ext_aux (Matrix.mul_assoc ..).symm

@[ext]
theorem hom_ext {f g : A ⟶ B} (h : f.matrix = g.matrix) : f = g :=
  hom_ext_aux h

@[simp] theorem id_matrix (A : Coeff) : (𝟙 A : A ⟶ A).matrix = 1 := rfl

@[simp] theorem comp_matrix (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).matrix = g.matrix * f.matrix := rfl

theorem Hom.act (f : A ⟶ B) (p : Nat.Primes) (g : GalAbs ℚ) :
    B.act p g * f.matrix.castInt _ = f.matrix.castInt _ * A.act p g :=
  f.isEquivariant _ _

theorem Hom.conj (f : A ⟶ B) : B.conj * f.matrix = f.matrix * A.conj :=
  f.isEquivariant.conj

instance : Preadditive Coeff where
  homGroup A B :=
    letI : Zero (A ⟶ B) := ⟨⟨_, .zero A B⟩⟩
    letI : Add (A ⟶ B) := ⟨fun f g => ⟨_, f.isEquivariant.add g.isEquivariant⟩⟩
    letI : Neg (A ⟶ B) := ⟨fun f => ⟨_, f.isEquivariant.neg⟩⟩
    letI : Sub (A ⟶ B) := ⟨fun f g => ⟨_, f.isEquivariant.sub g.isEquivariant⟩⟩
    letI : SMul ℕ (A ⟶ B) := ⟨fun n f => ⟨_, f.isEquivariant.nsmul n⟩⟩
    letI : SMul ℤ (A ⟶ B) := ⟨fun n f => ⟨_, f.isEquivariant.zsmul n⟩⟩
    Function.Injective.addCommGroup (fun f : A ⟶ B => f.matrix) (fun _ _ => hom_ext) rfl
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ _ _ _ := hom_ext (Matrix.mul_add ..)
  comp_add _ _ _ _ _ _ := hom_ext (Matrix.add_mul ..)

@[simp] theorem zero_matrix : (0 : A ⟶ B).matrix = 0 := rfl

variable (f g : A ⟶ B)

@[simp] theorem add_matrix : (f + g).matrix = f.matrix + g.matrix := rfl

@[simp] theorem neg_matrix : (-f).matrix = -f.matrix := rfl

@[simp] theorem sub_matrix : (f - g).matrix = f.matrix - g.matrix := rfl

@[simp] theorem nsmul_matrix (n : ℕ) : (n • f).matrix = n • f.matrix := rfl

@[simp] theorem zsmul_matrix (n : ℤ) : (n • f).matrix = n • f.matrix := rfl

@[simp] theorem sum_matrix {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) :
    (∑ i ∈ s, f i).matrix = ∑ i ∈ s, (f i).matrix :=
  map_sum (⟨⟨Hom.matrix, rfl⟩, fun _ _ => rfl⟩ : (A ⟶ B) →+ Matrix B.ι A.ι ℤ) f s

instance : Countable (A ⟶ B) :=
  Function.Injective.countable (f := Hom.matrix) (fun _ _ => hom_ext)

/-- A morphism with invertible integral underlying matrix gives an isomorphism. -/
@[simps hom inv_matrix]
def Hom.iso (f : A ⟶ B) (g : Matrix A.ι B.ι ℤ)
    (gf : g * f.matrix = 1) (fg : f.matrix * g = 1) : A ≅ B where
  hom := f
  inv := ⟨g, f.isEquivariant.inv gf fg⟩
  hom_inv_id := hom_ext gf
  inv_hom_id := hom_ext fg

@[simp] theorem iso_inv_mul_hom (e : A ≅ B) : e.inv.matrix * e.hom.matrix = 1 :=
  congrArg Hom.matrix e.hom_inv_id

@[simp] theorem iso_hom_mul_inv (e : A ≅ B) : e.hom.matrix * e.inv.matrix = 1 :=
  congrArg Hom.matrix e.inv_hom_id

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
