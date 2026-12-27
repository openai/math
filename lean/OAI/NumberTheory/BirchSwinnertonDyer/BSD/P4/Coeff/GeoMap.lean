module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.KIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian

/-!
# Twisted-equivariant matrices

`GeoMap` packages an integral matrix all of whose Galois conjugates are
integral matrices compatible across primes, varying locally constantly.
These support unary operations. They include
matrices equivariant over the Gaussian field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped _root_.Matrix Kronecker

namespace BSD.P4.Coeff
open Common

structure GeoMap (A B : Coeff) where
  matrix : Matrix B.ι A.ι ℤ
  conj : GalAbs ℚ → Matrix B.ι A.ι ℤ
  spec (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    B.act ℓ g * matrix.castInt _ = (conj g).castInt _ * A.act ℓ g
  isLocallyConstant : IsLocallyConstant conj

variable {A B C A' B' : Coeff}

namespace GeoMap

variable (f : GeoMap A B)

theorem castInt_conj (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    (f.conj g).castInt ℤ_[ℓ] = B.act ℓ g * f.matrix.castInt _ * A.act ℓ g⁻¹ := by
  rw [f.spec, Matrix.mul_assoc, ← map_mul]
  simp

@[simp] theorem conj_one : f.conj 1 = f.matrix := by
  apply Matrix.castInt_injective ℤ_[2]
  simpa using! f.castInt_conj ⟨2, Nat.prime_two⟩ 1

theorem conj_qbarConj : f.conj qbarConj = B.conj * f.matrix * A.conj := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply Matrix.castInt_injective ℤ_[ℓ]
  simp [castInt_conj]

@[ext] theorem ext {f f' : GeoMap A B} (h : f.matrix = f'.matrix) : f = f' := by
  have hc : f.conj = f'.conj := by
    let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
    funext g
    apply Matrix.castInt_injective ℤ_[ℓ]
    rw [castInt_conj, castInt_conj, h]
  cases f; cases f'; cases h; cases hc; rfl

theorem matrix_injective : Function.Injective (matrix : GeoMap A B → _) :=
  fun _ _ => ext

instance : Countable (GeoMap A B) := matrix_injective.countable

theorem spec_mul (ℓ : Nat.Primes) (g h : GalAbs ℚ) :
    B.act ℓ g * (f.conj h).castInt _ = (f.conj (g * h)).castInt _ * A.act ℓ g := by
  rw [f.castInt_conj ℓ h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, f.spec,
    Matrix.mul_assoc, ← map_mul, mul_inv_cancel_right]

/-- Translate the packet by a Galois element. -/
@[simps] def shift (g : GalAbs ℚ) : GeoMap A B where
  matrix := f.conj g
  conj h := f.conj (h * g)
  spec ℓ h := f.spec_mul ℓ h g
  isLocallyConstant :=
    f.isLocallyConstant.comp_continuous (continuous_id.mul continuous_const)

@[simp] theorem shift_one : f.shift 1 = f := ext f.conj_one

theorem shift_mul (g h : GalAbs ℚ) : f.shift (g * h) = (f.shift h).shift g := ext rfl

theorem shift_isLocallyConstant : IsLocallyConstant f.shift := by
  refine IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun g => ?_
  have := IsLocallyConstant.iff_isOpen_fiber_apply.mp f.isLocallyConstant g
  convert this using 1
  ext h
  exact matrix_injective.eq_iff.symm

end GeoMap

/-- A globally equivariant map is a constant packet. -/
@[simps]
def Hom.geo (f : A ⟶ B) : GeoMap A B where
  matrix := f.matrix
  conj _ := f.matrix
  spec := f.act
  isLocallyConstant := .const _

namespace GeoMap
variable (f f' : GeoMap A B)

def id (A : Coeff) : GeoMap A A := Hom.geo (𝟙 A)

@[simp] theorem id_matrix (A : Coeff) : (id A).matrix = 1 := rfl

@[simp] theorem id_conj (A : Coeff) (g : GalAbs ℚ) : (id A).conj g = 1 := rfl

@[simps]
def comp (k : GeoMap B C) (f : GeoMap A B) : GeoMap A C where
  matrix := k.matrix * f.matrix
  conj g := k.conj g * f.conj g
  spec ℓ g := by
    rw [Matrix.castInt_mul, Matrix.castInt_mul, ← Matrix.mul_assoc, k.spec,
      Matrix.mul_assoc, f.spec, Matrix.mul_assoc]
  isLocallyConstant :=
    (k.isLocallyConstant.prodMk f.isLocallyConstant).comp (fun p => p.1 * p.2)

instance : Zero (GeoMap A B) := ⟨Hom.geo 0⟩

instance : Add (GeoMap A B) := ⟨fun f k =>
  ⟨f.matrix + k.matrix, fun g => f.conj g + k.conj g,
    fun ℓ g => by simp [Matrix.mul_add, Matrix.add_mul, spec],
    f.isLocallyConstant.add k.isLocallyConstant⟩⟩

instance : Neg (GeoMap A B) := ⟨fun f =>
  ⟨-f.matrix, fun g => -f.conj g,
    fun ℓ g => by simp [spec],
    f.isLocallyConstant.comp (-·)⟩⟩

instance : Sub (GeoMap A B) := ⟨fun f k =>
  ⟨f.matrix - k.matrix, fun g => f.conj g - k.conj g,
    fun ℓ g => by simp [Matrix.mul_sub, Matrix.sub_mul, spec],
    f.isLocallyConstant.sub k.isLocallyConstant⟩⟩

instance : SMul ℕ (GeoMap A B) := ⟨fun n f =>
  ⟨n • f.matrix, fun g => n • f.conj g,
    fun ℓ g => by
      rw [Matrix.castInt_nsmul, Matrix.castInt_nsmul, Matrix.mul_smul,
        Matrix.smul_mul, spec],
    f.isLocallyConstant.comp (n • ·)⟩⟩

instance : SMul ℤ (GeoMap A B) := ⟨fun n f =>
  ⟨n • f.matrix, fun g => n • f.conj g,
    fun ℓ g => by
      rw [Matrix.castInt_zsmul, Matrix.castInt_zsmul, Matrix.mul_smul,
        Matrix.smul_mul, spec],
    f.isLocallyConstant.comp (n • ·)⟩⟩

instance : AddCommGroup (GeoMap A B) :=
  matrix_injective.addCommGroup matrix rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

section
variable (g : GalAbs ℚ)

@[simp] theorem zero_matrix :
    (0 : GeoMap A B).matrix = 0 := rfl

@[simp] theorem zero_conj :
    (0 : GeoMap A B).conj g = 0 := rfl

@[simp] theorem add_matrix :
    (f + f').matrix = f.matrix + f'.matrix := rfl

@[simp] theorem add_conj :
    (f + f').conj g = f.conj g + f'.conj g := rfl

@[simp] theorem neg_matrix :
    (-f).matrix = -f.matrix := rfl

@[simp] theorem neg_conj :
    (-f).conj g = -f.conj g := rfl

@[simp] theorem sub_matrix :
    (f - f').matrix = f.matrix - f'.matrix := rfl

@[simp] theorem sub_conj :
    (f - f').conj g = f.conj g - f'.conj g := rfl

@[simp] theorem nsmul_matrix (n : ℕ) :
    (n • f).matrix = n • f.matrix := rfl

@[simp] theorem nsmul_conj (n : ℕ) :
    (n • f).conj g = n • f.conj g := rfl

@[simp] theorem zsmul_matrix (n : ℤ) :
    (n • f).matrix = n • f.matrix := rfl

@[simp] theorem zsmul_conj (n : ℤ) :
    (n • f).conj g = n • f.conj g := rfl

@[simp] theorem sum_matrix {ι : Type*} (s : Finset ι) (f : ι → GeoMap A B) :
    (∑ i ∈ s, f i).matrix = ∑ i ∈ s, (f i).matrix :=
  map_sum (⟨⟨matrix, rfl⟩, fun _ _ => rfl⟩ : GeoMap A B →+ Matrix B.ι A.ι ℤ) f s

@[simp] theorem sum_conj {ι : Type*} (s : Finset ι) (f : ι → GeoMap A B) :
    (∑ i ∈ s, f i).conj g = ∑ i ∈ s, (f i).conj g :=
  map_sum (⟨⟨fun x => x.conj g, rfl⟩, fun _ _ => rfl⟩ :
    GeoMap A B →+ Matrix B.ι A.ι ℤ) f s

end

@[simps]
def tensor (f : GeoMap A B) (k : GeoMap A' B') :
    GeoMap (A.tensor A') (B.tensor B') where
  matrix := f.matrix ⊗ₖ k.matrix
  conj g := f.conj g ⊗ₖ k.conj g
  spec ℓ g := by
    rw [Matrix.castInt_kronecker, Matrix.castInt_kronecker, tensor_act, tensor_act,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, spec, spec]
  isLocallyConstant :=
    (f.isLocallyConstant.prodMk k.isLocallyConstant).comp (fun p => p.1 ⊗ₖ p.2)

@[simps]
def dual : GeoMap B.dual A.dual where
  matrix := f.matrixᵀ
  conj g := (f.conj g)ᵀ
  spec ℓ g := by
    rw [Matrix.castInt_transpose, Matrix.castInt_transpose, dual_act, dual_act,
      ← Matrix.transpose_mul, ← Matrix.transpose_mul, spec_mul, inv_mul_cancel, conj_one]
  isLocallyConstant := f.isLocallyConstant.comp Matrix.transpose

@[simps]
def twist : GeoMap A.twist B.twist where
  matrix := f.matrix
  conj := f.conj
  spec ℓ g := by rw [twist_act, twist_act, Matrix.smul_mul, Matrix.mul_smul, spec]
  isLocallyConstant := f.isLocallyConstant

theorem isEquivariant_of_const (h : ∀ g, f.conj g = f.matrix) :
    A.IsEquivariant B f.matrix :=
  fun ℓ g => by rw [spec, h]

theorem isEquivariant_iff :
    A.IsEquivariant B f.matrix ↔ ∀ g, f.conj g = f.matrix := by
  refine ⟨fun h => ?_, f.isEquivariant_of_const⟩
  have : f = Hom.geo ⟨_, h⟩ := ext rfl
  rw [this]; exact fun _ => rfl

end GeoMap

namespace IsKEquivariant
variable {f : Matrix B.ι A.ι ℤ}

/-- A map equivariant over ℚ(i) has common integral conjugates. -/
def geo (h : A.IsKEquivariant B f) : GeoMap A B where
  matrix := f
  conj g := if gaussChar g = 1 then f else B.conj * f * A.conj
  spec ℓ g := by
    split_ifs with h'
    · exact h ℓ g ((gaussChar_eq_one g).mp h')
    · have hs := (gaussSub_cases g).resolve_left (mt (gaussChar_eq_one g).mpr h')
      rw [Matrix.castInt_mul, Matrix.castInt_mul, ← act_conj, ← act_conj,
        Matrix.mul_assoc, ← map_mul, Matrix.mul_assoc, ← h ℓ _ hs, ← Matrix.mul_assoc,
        ← map_mul, ← mul_assoc, qbarConj_mul_qbarConj, one_mul]
  isLocallyConstant :=
    gaussChar_isLocallyConstant.comp (fun c => if c = 1 then f else B.conj * f * A.conj)

variable (h : A.IsKEquivariant B f) {g : GalAbs ℚ}

@[simp] theorem geo_matrix : h.geo.matrix = f := rfl

theorem geo_conj_mem (hg : g ∈ gaussSub) : h.geo.conj g = f :=
  _root_.ite_eq_left ((gaussChar_eq_one g).mpr hg)

theorem geo_conj_notMem (hg : g ∉ gaussSub) : h.geo.conj g = B.conj * f * A.conj :=
  _root_.ite_eq_right (mt (gaussChar_eq_one g).mp hg)

end IsKEquivariant

theorem GeoMap.isKEquivariant_iff (f : GeoMap A B) :
    A.IsKEquivariant B f.matrix ↔ ∀ g ∈ gaussSub, f.conj g = f.matrix := by
  constructor
  · intro h g hg
    have : f = h.geo := GeoMap.ext rfl
    rw [this]; exact h.geo_conj_mem hg
  · intro h ℓ g hg
    rw [f.spec, h g hg]

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
